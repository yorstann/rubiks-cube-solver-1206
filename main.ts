// Rubik's Cube solver — Kociemba two-phase algorithm, written from scratch.
// Entry for make.fun bounty rubiks-cube-solver-01-run-20261206.
// Written in plain JavaScript inside main.ts (Node 22 strips types natively;
// no TypeScript-only syntax is used anywhere in this file).
//
// Determinism: the search is budgeted by WORK (a fixed node count per cube),
// never by the wall clock. No Date, no Math.random, no environment reads
// except MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR. Two runs on the same set
// therefore produce byte-identical outputs.
//
// Method:
//   * Cubie representation (corner/edge permutation + orientation) with move
//     tables generated programmatically from the six quarter-turn definitions.
//   * Phase 1: IDA* to the subgroup G1 (corners/edges oriented, slice edges in
//     the middle layer) guided by two combined pruning tables
//     (flip x slice-combination, twist x slice-combination) built by BFS.
//   * Phase 2: IDA* inside G1 guided by two combined pruning tables
//     (corner-perm x slice-perm, edge-perm x slice-perm) built by BFS.
//   * First a solution is found at total depth 22, then it is shortened one
//     move at a time while the per-cube node budget lasts.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Cube basics
// ---------------------------------------------------------------------------
// Faces: 0 U, 1 R, 2 F, 3 D, 4 L, 5 B. Moves: index = face * 3 + power,
// power 0 = quarter turn clockwise, 1 = half turn, 2 = quarter turn
// counter-clockwise, all viewed from outside the face.
const MOVE_NAMES = ['U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];
const OPP = [3, 4, 5, 0, 1, 2];
// Moves that keep the cube inside G1 (U/D quarter turns, R/L/F/B half turns).
const G1_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];

// Corners: 0 URF, 1 UFL, 2 ULB, 3 UBR, 4 DFR, 5 DLF, 6 DBL, 7 DRB.
// Edges:   0 UR, 1 UF, 2 UL, 3 UB, 4 DR, 5 DF, 6 DL, 7 DB, 8 FR, 9 FL, 10 BL, 11 BR.
// Each table below is the quarter-turn move for one face, clockwise as seen
// from outside that face. newCp[i] = cp[cpM[i]],
// newCo[i] = (co[cpM[i]] + coM[i]) % 3 (same shape for edges, mod 2).
const MOVE_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7], // U
  [4, 1, 2, 0, 7, 5, 6, 3], // R
  [1, 5, 2, 3, 0, 4, 6, 7], // F
  [0, 1, 2, 3, 5, 6, 7, 4], // D
  [0, 2, 6, 3, 4, 1, 5, 7], // L
  [0, 1, 3, 7, 4, 5, 2, 6], // B
];
const MOVE_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const MOVE_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], // U
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], // R
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], // F
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], // D
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], // L
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], // B
];
const MOVE_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// Facelet positions (0-based into the 54-letter Kociemba-order string:
// U 0-8, R 9-17, F 18-26, D 27-35, L 36-44, B 45-53) of each cubie,
// and the cubie's face colours in slot order (slot 0 is the U/D colour
// for corners, the primary colour for edges).
// The kit's net reads each face row by row as seen from outside with U up
// for R, F, L and B, F at the bottom of U's picture and F at the top of D's,
// so the L corners take L3/L1/L9/L7 (not the mirrored L1/L3/L7/L9) and the
// D edges take DF = D2, DB = D8.
const CF = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const CC = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EF = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const EC = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// ---------------------------------------------------------------------------
// Combinatorics helpers
// ---------------------------------------------------------------------------
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push(new Array(5).fill(0));
  for (let k = 0; k <= 4; k++) {
    if (k === 0) CNK[n][k] = 1;
    else if (k > n) CNK[n][k] = 0;
    else CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
  }
}

function permToIndex(p) {
  let idx = 0;
  const n = p.length;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}

function indexToPerm(idx, n, out) {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (idx / f) | 0;
    idx -= q * f;
    out[i] = avail[q];
    for (let j = q; j < n - 1 - i; j++) avail[j] = avail[j + 1];
  }
}

// Combination of 4 positions out of 12, colex order: index 0..494.
function combToIndex(pos) {
  return CNK[pos[0]][1] + CNK[pos[1]][2] + CNK[pos[2]][3] + CNK[pos[3]][4];
}
function indexToComb(idx, out) {
  let rem = idx;
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (p + 1 <= 11 && CNK[p + 1][k] <= rem) p++;
    out[k - 1] = p;
    rem -= CNK[p][k];
  }
}

// ---------------------------------------------------------------------------
// Facelet string <-> cubie state
// ---------------------------------------------------------------------------
function parseFacelets(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const c = [s[CF[i][0]], s[CF[i][1]], s[CF[i][2]]];
    let j = -1;
    for (let k = 0; k < 8; k++) {
      const cc = CC[k];
      if (c.indexOf(cc[0]) >= 0 && c.indexOf(cc[1]) >= 0 && c.indexOf(cc[2]) >= 0) { j = k; break; }
    }
    if (j < 0) throw new Error('bad corner facelets at position ' + i);
    cp[i] = j;
    co[i] = c.indexOf(CC[j][0]);
  }
  for (let i = 0; i < 12; i++) {
    const c = [s[EF[i][0]], s[EF[i][1]]];
    let j = -1;
    for (let k = 0; k < 12; k++) {
      const ec = EC[k];
      if (c.indexOf(ec[0]) >= 0 && c.indexOf(ec[1]) >= 0) { j = k; break; }
    }
    if (j < 0) throw new Error('bad edge facelets at position ' + i);
    ep[i] = j;
    eo[i] = c.indexOf(EC[j][0]);
  }
  return { cp, co, ep, eo };
}

function applyQuarter(cp, co, ep, eo, f) {
  const cpM = MOVE_CP[f], coM = MOVE_CO[f], epM = MOVE_EP[f], eoM = MOVE_EO[f];
  const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
  for (let i = 0; i < 8; i++) { ncp[i] = cp[cpM[i]]; nco[i] = (co[cpM[i]] + coM[i]) % 3; }
  for (let i = 0; i < 12; i++) { nep[i] = ep[epM[i]]; neo[i] = (eo[epM[i]] + eoM[i]) % 2; }
  for (let i = 0; i < 8; i++) { cp[i] = ncp[i]; co[i] = nco[i]; }
  for (let i = 0; i < 12; i++) { ep[i] = nep[i]; eo[i] = neo[i]; }
}

function applyMove(cp, co, ep, eo, m) {
  const f = (m / 3) | 0;
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) applyQuarter(cp, co, ep, eo, f);
}

function isSolved(cube) {
  for (let i = 0; i < 8; i++) if (cube.cp[i] !== i || cube.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (cube.ep[i] !== i || cube.eo[i] !== 0) return false;
  return true;
}

function verifySolution(cube, moves) {
  const cp = cube.cp.slice(), co = cube.co.slice(), ep = cube.ep.slice(), eo = cube.eo.slice();
  for (const m of moves) applyMove(cp, co, ep, eo, m);
  return isSolved({ cp, co, ep, eo });
}

// ---------------------------------------------------------------------------
// Coordinates and their move tables
// ---------------------------------------------------------------------------
// twist 0..2186 (corner orientation, base 3 of the first 7 corners),
// flip 0..2047 (edge orientation, base 2 of the first 11 edges),
// slice4 0..494 (which 4 of the 12 edge positions hold slice edges),
// cp 0..40319 (corner permutation), ep8 0..40319 (permutation of the 8
// non-slice edges among positions 0..7, valid inside G1),
// sp 0..23 (permutation of the 4 slice edges).
let TW, FL, SL4, CP, EP8, SP;

function twistQuarter(t, f) {
  const co = [0, 0, 0, 0, 0, 0, 0, 0];
  let x = t, s = 0;
  for (let i = 0; i < 7; i++) { co[i] = x % 3; s += co[i]; x = (x / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
  const cpM = MOVE_CP[f], coM = MOVE_CO[f];
  let nt = 0, mult = 1;
  for (let i = 0; i < 7; i++) {
    nt += ((co[cpM[i]] + coM[i]) % 3) * mult;
    mult *= 3;
  }
  return nt;
}

function flipQuarter(fl, f) {
  const eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  let x = fl, s = 0;
  for (let i = 0; i < 11; i++) { eo[i] = x & 1; s += eo[i]; x >>= 1; }
  eo[11] = s % 2;
  const epM = MOVE_EP[f], eoM = MOVE_EO[f];
  let nf = 0;
  for (let i = 0; i < 11; i++) nf |= ((eo[epM[i]] + eoM[i]) & 1) << i;
  return nf;
}

function slice4Quarter(s4, f) {
  const pos = [0, 0, 0, 0];
  indexToComb(s4, pos);
  const epM = MOVE_EP[f];
  const inv = new Array(12);
  for (let j = 0; j < 12; j++) inv[epM[j]] = j;
  const npos = [inv[pos[0]], inv[pos[1]], inv[pos[2]], inv[pos[3]]].sort((a, b) => a - b);
  return combToIndex(npos);
}

function cpQuarter(c, f) {
  const p = [0, 0, 0, 0, 0, 0, 0, 0];
  indexToPerm(c, 8, p);
  const cpM = MOVE_CP[f];
  const np = [p[cpM[0]], p[cpM[1]], p[cpM[2]], p[cpM[3]], p[cpM[4]], p[cpM[5]], p[cpM[6]], p[cpM[7]]];
  return permToIndex(np);
}

// Apply move m (any of the 18) to a full 12-edge array and return it.
function edgesAfterMove(ep, m) {
  const f = (m / 3) | 0;
  const times = (m % 3) + 1;
  const epM = MOVE_EP[f];
  let cur = ep.slice();
  for (let k = 0; k < times; k++) {
    const nx = new Array(12);
    for (let i = 0; i < 12; i++) nx[i] = cur[epM[i]];
    cur = nx;
  }
  return cur;
}

function ep8Move(e8, m) {
  const ep = [0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 10, 11];
  indexToPerm(e8, 8, ep);
  const after = edgesAfterMove(ep, m);
  return permToIndex(after.slice(0, 8));
}

function spMove(s, m) {
  const p = [0, 0, 0, 0];
  indexToPerm(s, 4, p);
  const ep = [0, 1, 2, 3, 4, 5, 6, 7, 8 + p[0], 8 + p[1], 8 + p[2], 8 + p[3]];
  const after = edgesAfterMove(ep, m);
  return permToIndex([after[8] - 8, after[9] - 8, after[10] - 8, after[11] - 8]);
}

// Build the 18-move table for a coordinate of size n from its quarter-turn map.
function buildTable18(n, quarter) {
  const table = new Uint16Array(n * 18);
  for (let f = 0; f < 6; f++) {
    for (let c = 0; c < n; c++) table[c * 18 + f * 3] = quarter(c, f);
    for (let c = 0; c < n; c++) {
      const q = table[c * 18 + f * 3];
      table[c * 18 + f * 3 + 1] = table[q * 18 + f * 3];
    }
    for (let c = 0; c < n; c++) {
      const q2 = table[c * 18 + f * 3 + 1];
      table[c * 18 + f * 3 + 2] = table[q2 * 18 + f * 3];
    }
  }
  return table;
}

// Build an 18-move table where only the given moves are valid (others stay 0).
function buildTableMoves(n, moves, fn) {
  const table = new Uint16Array(n * 18);
  for (const m of moves) {
    for (let c = 0; c < n; c++) table[c * 18 + m] = fn(c, m);
  }
  return table;
}

// ---------------------------------------------------------------------------
// Pruning tables (BFS over a pair of coordinates)
// ---------------------------------------------------------------------------
// The solved slice combination (slice edges at positions 8,9,10,11) has
// combination index C(8,1)+C(9,2)+C(10,3)+C(11,4) = 494, not 0: the G1
// test and the phase-1 pruning tables must use this value.
const S4_SOLVED = 494;

function bfs2(nA, nB, tableA, tableB, moves, startA, startB) {
  const size = nA * nB;
  const table = new Uint8Array(size).fill(255);
  const qa = new Int32Array(size);
  const qb = new Int32Array(size);
  let head = 0, tail = 0;
  table[startA * nB + startB] = 0;
  qa[0] = startA; qb[0] = startB; tail = 1;
  while (head < tail) {
    const a = qa[head], b = qb[head];
    head++;
    const d = table[a * nB + b];
    for (let k = 0; k < moves.length; k++) {
      const m = moves[k];
      const na = tableA[a * 18 + m];
      const nb = tableB[b * 18 + m];
      const ni = na * nB + nb;
      if (table[ni] === 255) {
        table[ni] = d + 1;
        qa[tail] = na; qb[tail] = nb; tail++;
      }
    }
  }
  return table;
}

const ALL18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
let PT1A, PT1B, PT2A, PT2B; // flip x slice4, twist x slice4, cp x sp, ep8 x sp

function buildAllTables() {
  TW = buildTable18(2187, twistQuarter);
  FL = buildTable18(2048, flipQuarter);
  SL4 = buildTable18(495, slice4Quarter);
  CP = buildTable18(40320, cpQuarter);
  EP8 = buildTableMoves(40320, G1_MOVES, ep8Move);
  SP = buildTableMoves(24, G1_MOVES, spMove);
  PT1A = bfs2(2048, 495, FL, SL4, ALL18, 0, S4_SOLVED);
  PT1B = bfs2(2187, 495, TW, SL4, ALL18, 0, S4_SOLVED);
  PT2A = bfs2(40320, 24, CP, SP, G1_MOVES, 0, 0);
  PT2B = bfs2(40320, 24, EP8, SP, G1_MOVES, 0, 0);
}

// ---------------------------------------------------------------------------
// Two-phase IDA* search
// ---------------------------------------------------------------------------
let nodes = 0;
let nodeLimit = 0;
let aborted = false;
const p1path = new Int8Array(24);
const p2path = new Int8Array(24);
let p1Depth = -1;
let foundLen = -1;

function startCoords(cube) {
  let twist = 0, mult = 1;
  for (let i = 0; i < 7; i++) { twist += cube.co[i] * mult; mult *= 3; }
  let flip = 0;
  for (let i = 0; i < 11; i++) flip |= cube.eo[i] << i;
  const pos = [];
  for (let i = 0; i < 12; i++) if (cube.ep[i] >= 8) pos.push(i);
  return { twist, flip, s4: combToIndex(pos) };
}

// Phase-2 coordinates of the G1 cube reached by replaying the first `len`
// phase-1 moves on the starting cube.
function g1Coords(cube, len) {
  const cp = cube.cp.slice(), co = cube.co.slice(), ep = cube.ep.slice(), eo = cube.eo.slice();
  for (let i = 0; i < len; i++) applyMove(cp, co, ep, eo, p1path[i]);
  return {
    cp: permToIndex(cp),
    ep8: permToIndex(ep.slice(0, 8)),
    sp: permToIndex([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8]),
  };
}

function dfs2(cp, ep8, sp, depth, maxDepth, lastFace) {
  if (cp === 0 && ep8 === 0 && sp === 0) { foundLen = depth; return true; }
  nodes++;
  if (nodes > nodeLimit) { aborted = true; return false; }
  const h1 = PT2A[cp * 24 + sp];
  const h2 = PT2B[ep8 * 24 + sp];
  if (depth + (h1 > h2 ? h1 : h2) > maxDepth) return false;
  if (depth === maxDepth) return false;
  for (let k = 0; k < G1_MOVES.length; k++) {
    const m = G1_MOVES[k];
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (lastFace >= 0 && f === OPP[lastFace] && f < lastFace) continue;
    p2path[depth] = m;
    if (dfs2(CP[cp * 18 + m], EP8[ep8 * 18 + m], SP[sp * 18 + m], depth + 1, maxDepth, f)) return true;
    if (aborted) return false;
  }
  return false;
}

function dfs1(twist, flip, s4, depth, p1Max, totalMax, lastFace, cube) {
  if (twist === 0 && flip === 0 && s4 === S4_SOLVED) {
    const g = g1Coords(cube, depth);
    if (dfs2(g.cp, g.ep8, g.sp, 0, totalMax - depth, -1)) {
      p1Depth = depth;
      return true;
    }
    if (aborted) return false;
  }
  nodes++;
  if (nodes > nodeLimit) { aborted = true; return false; }
  const h1 = PT1A[flip * 495 + s4];
  const h2 = PT1B[twist * 495 + s4];
  if (depth + (h1 > h2 ? h1 : h2) > p1Max) return false;
  if (depth === p1Max) return false;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (lastFace >= 0 && f === OPP[lastFace] && f < lastFace) continue;
    p1path[depth] = m;
    if (dfs1(TW[twist * 18 + m], FL[flip * 18 + m], SL4[s4 * 18 + m], depth + 1, p1Max, totalMax, f, cube)) return true;
    if (aborted) return false;
  }
  return false;
}

// Search for a solution of total length <= maxDepth, spending at most
// `budget` search nodes. `p1Cap` caps the phase-1 depth (12 is the proven
// maximum distance to G1; a larger cap can reach G1 states whose phase-2
// distance is much shorter, at the cost of a bigger phase-1 tree).
// Returns { sol, used }.
function searchTotal(start, cube, maxDepth, budget, p1Cap) {
  nodes = 0;
  nodeLimit = budget;
  aborted = false;
  foundLen = -1;
  p1Depth = -1;
  const cap = p1Cap === undefined ? 12 : p1Cap;
  const p1Max = maxDepth < cap ? maxDepth : cap;
  const ok = dfs1(start.twist, start.flip, start.s4, 0, p1Max, maxDepth, -1, cube);
  if (!ok) return { sol: null, used: nodes };
  const sol = [];
  for (let i = 0; i < p1Depth; i++) sol.push(p1path[i]);
  for (let i = 0; i < foundLen; i++) sol.push(p2path[i]);
  return { sol, used: nodes };
}

// Node budgets per cube (fixed work, never the clock). The stages are tried
// in order, cheapest-first by expected value: a 19-move solution, then 20,
// then 20 with a deeper phase 1 (reaches G1 states with a much shorter
// phase 2), then 21, then 22 as a safety net. A stage that finds nothing
// falls through to the next; a stage that only proves there is no solution
// at its depth costs its exhaustion, which is bounded by its budget.
// GLOBAL_NODE_CAP bounds the whole run: once spent, remaining cubes skip
// straight to the cheap 21-move stage so the run always finishes in time.
const STAGE_A_BUDGET = 25000000; // maxDepth 19, phase-1 cap 12
const STAGE_B_BUDGET = 20000000; // maxDepth 20, phase-1 cap 12
const STAGE_C_BUDGET = 12000000; // maxDepth 20, phase-1 cap 13
const STAGE_D_BUDGET = 10000000; // maxDepth 21, phase-1 cap 12
const STAGE_E_BUDGET = 8000000;  // maxDepth 22, phase-1 cap 12
const GLOBAL_NODE_CAP = 280000000;
let nodesSpent = 0;

function solveCube(cube) {
  const start = startCoords(cube);
  const cheapOnly = nodesSpent > GLOBAL_NODE_CAP;
  const attempts = cheapOnly
    ? [[21, 12, STAGE_D_BUDGET], [22, 12, STAGE_E_BUDGET]]
    : [
        [19, 12, STAGE_A_BUDGET],
        [20, 12, STAGE_B_BUDGET],
        [20, 13, STAGE_C_BUDGET],
        [21, 12, STAGE_D_BUDGET],
        [22, 12, STAGE_E_BUDGET],
      ];
  for (const [maxDepth, p1Cap, budget] of attempts) {
    const r = searchTotal(start, cube, maxDepth, budget, p1Cap);
    nodesSpent += r.used;
    if (r.sol) return r.sol;
    if (nodesSpent > GLOBAL_NODE_CAP) {
      // Out of global budget: fall through to the cheap stages only.
      const d = searchTotal(start, cube, 21, STAGE_D_BUDGET, 12);
      nodesSpent += d.used;
      if (d.sol) return d.sol;
      const e = searchTotal(start, cube, 22, STAGE_E_BUDGET, 12);
      nodesSpent += e.used;
      return e.sol;
    }
  }
  return null;
}

// ---------------------------------------------------------------------------
// Entry point
// ---------------------------------------------------------------------------
function main() {
  buildAllTables();
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inputDir).sort().filter((n) => n[0] === 'i');
  for (const id of ids) {
    const text = readFileSync(join(inputDir, id, 'cube.txt'), 'utf8').trim();
    const cube = parseFacelets(text);
    const sol = solveCube(cube);
    const ok = sol !== null && verifySolution(cube, sol);
    mkdirSync(join(outputDir, id), { recursive: true });
    writeFileSync(
      join(outputDir, id, 'solution.txt'),
      ok ? sol.map((m) => MOVE_NAMES[m]).join(' ') + '\n' : '\n'
    );
    console.error(id + ': ' + (ok ? sol.length + ' moves' : 'NO SOLUTION'));
  }
}

// Run the entry only when this file is executed directly (importing it from
// a test script must not solve cubes).
if (process.argv[1] && (process.argv[1].endsWith('main.ts') || process.argv[1].endsWith('main.js'))) {
  main();
}

export { parseFacelets, startCoords, buildAllTables, searchTotal, solveCube, verifySolution, MOVE_NAMES, TW, FL, SL4, CP, EP8, SP, PT1A, PT1B, PT2A, PT2B, S4_SOLVED };
