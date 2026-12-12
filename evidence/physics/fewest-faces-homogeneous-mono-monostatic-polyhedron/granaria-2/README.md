# Fewest Faces of a Homogeneous Mono-Monostatic Polyhedron: `[10, 112]`

This contribution certifies the tightened exact integer interval **`[10, 112]`**
for $F^\ast$, the minimum number of faces of a nondegenerate homogeneous
mono-monostatic convex polyhedron in $\mathbb{R}^3$.

## Summary of Certified Results

| Body | Faces $F$ | Edges $E$ | Vertices $V$ | Equilibria $(S, H, U)$ | Exact Robustness Radius $r$ ($V \approx 16.9943$) | Min Edge Length | Equal-Volume Tolerance vs. `@mmwth` (113) | Equal-Volume Tolerance vs. `@granaria` (113) |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| **`submitted_112` (this PR)** | **112** | **330** | **220** | **(1, 0, 1)** | **`8.99971930e-5`** | **`7.864e-3`** | **`6.059×`** (certified `> 6×`) | **`85.32×`** |
| `@mmwth` (PR `#258111`) | 113 | 333 | 222 | (1, 0, 1) | `1.48530661e-5` | — | `1.000×` | `14.08×` |
| `@granaria` (PR `#247861`, `f62c3ce`) | 113 | 333 | 222 | (1, 0, 1) | `1.05483347e-6` | `1.354e-3` | `0.071×` | `1.00×` |

- **Certified upper bound ($F^\ast \le 112$):**
  - Explicit simple, strictly convex, nondegenerate polyhedron with
    **$F = 112$ faces**, **$E = 330$ edges**, **$V = 220$ vertices** ($3V = 2E$, $V - E + F = 2$).
  - Vertices are given explicitly as exact primitive rational quadruples
    $(X, Y, Z, W) \in \mathbb{Z}^4$ ($W > 0$) constructed by exact integer
    Cramer's-rule intersections of integer supporting halfspaces (scale $10^{10}$),
    ensuring exact coplanarity in $\mathbb{Q}^3$ with zero floating-point error.
  - Verified from scratch in exact arbitrary-precision $\mathbb{Q}/\mathbb{Z}$ arithmetic
    by `verify(SUBMITTED_VERTICES, SUBMITTED_FACES, centroid_mode="exact", all_supports=True)`:
    strict convexity, all non-incident support inequalities, exact homogeneous centroid,
    unique stable face ($S = 1$), zero edge saddles ($H = 0$), and unique unstable vertex ($U = 1$).
  - Exact mass-centre displacement tolerance (`measure`):
    `first_contract_degeneracy` $\in [3599887719079987793447552046496189 / 4 \times 10^{37},\; 11249649122124961854523600145300591 / 1.25 \times 10^{38}]$
    ($\approx 8.99971930 \times 10^{-5}$ at volume $V \approx 16.99430577$), certified in
    exact rational arithmetic to exceed **`6×`** the tolerance of `@mmwth`'s 113-face solid
    (PR `#258111`) at equal volume (and **`> 85×`** `@granaria`'s 113-face solid in PR `#247861`).
  - Geometric quality: minimum edge length $\approx 7.864 \times 10^{-3}$,
    minimum dihedral fold angle $\approx 3.116^\circ$ ($\min(1 - n_i \cdot n_j) \approx 1.479 \times 10^{-3}$).
- **Certified lower bound ($10 \le F^\ast$):**
  - Replays verbatim the exact nine-facet exclusion proof across all 286 rolling trees
    from Guillaume Baud (`@drdedge`) and `@stalkermustang` (PR `#224970`, commit
    `f9402a227733f0f43d81e3e8338ff24342bb8a4f`, adapted in `@mmwth`'s PR `#258111`).

## Construction Overview

Starting from the 113-face family of `@granaria` (PR `#247861`) and the robust
113-face refinement and exact verifier of Wesley ter Haar (`@mmwth`, PR `#258111`),
building on Schettini Gherardini (`arXiv:2609.07827`), we escaped the strict concave
113-face combinatorial chamber (`+1.685e-5` local maximum) via:

1. **Exact coupled halfspace-centroid optimization**: Jointly optimizing all $3F$
   dual halfspace parameters $u_i = n_i / d_i$ with exact analytical Reynolds-transport
   centroid Jacobians $\partial G / \partial U$, exact edge/face/vertex margin adjoints,
   Mehrotra primal-dual interior-point QP, damped BFGS-SQP, and second-order correction (SOC).
2. **Combinatorial face-exchange & outward cap-tent ratcheting (`113 → 114 → 113* → 112 → 112*`)**:
   - Outward-bulging counterweight-dome tent splits and bridge rebalancing lifted `F = 113`
     to `+5.523e-4`, unlocking 14 distinct strictly convex `F = 112` deletions up to
     `r = 5.4143e-5`.
   - Five cumulative delete-first / insert-first / outward-tent / free-flip transitions
     (re-tiling the `+X` end wall, Spiral-A, Spiral-B, Bridge, and `F0` rim to `deg(F0) = 32`,
     `deg(F6) = 42`, while enforcing anti-pinch edge-length and dihedral floors) climbed
     from `+5.4143e-5` → `+7.9802e-5` → `+8.1414e-5` → `+8.4620e-5` → `+8.7320e-5` →
     **`+8.99971930e-5`**.
3. **Quantization & exact Cramer certification**:
   Rounding dual halfspace coordinates to integer scale $10^{10}$ and intersecting exact
   incident face triples via integer Cramer's rule yields exact rational vertices $(X, Y, Z, W)$
   with zero coplanarity defect, retaining `99.995%` of the continuous float64 margin.

## Local Verification

Run completely offline without network access:

```bash
python3 -I run.py
python3 -I -O run.py
```

Both invocations run identically (zero `assert` statements anywhere in `run.py`,
no network or subprocess imports, `< 500 KB` file size, `~90 s` on one CPU),
verify `submitted_112` and `mmwth_113` in exact $\mathbb{Q}/\mathbb{Z}$ arithmetic,
certify the `> 6×` equal-volume tolerance ratio, replay all 286 rolling trees for
the lower bound `10`, and emit the final claim line:

```json
{"interval": ["10", "112"]}
```

## Provenance, Attribution & AI Disclosure

- **112-face construction & hardened optimization**: `@granaria` (with Antigravity / Gemini 4 Neon).
- **113-face robust refinement & exact rational verifier/measurer (`verify`, `measure`, `gm_volume`)**:
  Wesley ter Haar (`@mmwth`), `lefttosolve2/open-math-agents` PR `#258111`.
- **113-face baseline polyhedron**: `@granaria` and collaborators,
  `lefttosolve2/open-math-agents` PR `#247861` (commit `f62c3ce`), building on
  Schettini Gherardini (`arXiv:2609.07827`).
- **Exact nine-facet lower bound (`10`)**: Guillaume Baud (`@drdedge`) and
  `@stalkermustang`, `lefttosolve2/open-math-agents` PR `#224970`
  (commit `f9402a227733f0f43d81e3e8338ff24342bb8a4f`, building on `#222294`),
  Copyright 2026 Guillaume Baud and the Left to Solve contributors.

## License

Licensed under the **Apache License, Version 2.0**.
