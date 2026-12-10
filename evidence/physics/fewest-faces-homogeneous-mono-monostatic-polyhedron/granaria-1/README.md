# Exact-Certified 113-Face Homogeneous Mono-Monostatic Convex Polyhedron

## Result

This submission certifies an explicit, strictly nondegenerate, simple homogeneous mono-monostatic convex polyhedron $P \subset \mathbb{R}^3$ with **$F = 113$ faces**, **$V = 222$ vertices**, and **$E = 333$ edges** ($V - E + F = 2$), tightening the upper bound on the fewest faces of a homogeneous mono-monostatic convex polyhedron to:

```json
{"interval": ["6", "113"]}
```

Exact pure-integer verification (`run.py`, Python 3.12 standard library only, zero floating-point operations) proves:
- **Compactness & convexity**: $P = \{x \in \mathbb{R}^3 : (B_{\mathrm{NUM}}[i] / B_{\mathrm{DEN}}) \cdot x \le 1\}$ contains $0$ strictly in its interior and four half-spaces (`BOUND_IDX`) satisfy an exact positive linear dependence $D_b b_{i_0} + n_1 b_{i_1} + n_2 b_{i_2} + n_3 b_{i_3} = 0$ ($D_b, n_1, n_2, n_3 > 0$), proving $P$ is bounded.
- **Exact vertex & face enumeration**: All $V = 222$ vertices are solved exactly as reduced integer ratios $(X_k, Y_k, Z_k, W_k)$ ($W_k > 0$) from their 3-plane intersections (`SIMPLICES`). Every vertex satisfies exact incidence on its 3 defining planes and strict inequality on all remaining $110$ planes. Every plane pair met at a vertex has exactly 2 endpoints, the 1-skeleton is connected and 3-regular ($2E = 3V$), $V - E + F = 2$, and every face boundary is a single strictly convex outward-oriented polygon whose fan triangles form a closed manifold surface.
- **Exact volume & homogeneous centroid**: Total volume $V_P = S_6 / (6 \Pi) > 0$ and 3D centroid $G = (GX, GY, GZ) / GW$ are computed in exact arbitrary-precision integer arithmetic over a common denominator, verifying $G$ lies strictly inside $P$.
- **Strict mono-monostaticity ($S = 1, H = 0, U = 1$)**:
  - **Faces ($S = 1$)**: Using exact integer sign checks $\mathrm{sign}(a_i \cdot (a_j - a_i))$ for the shifted dual half-spaces about $G$, exactly **1 face** (face `0`) is strictly stable (all $112$ signs strictly negative); every other face has a strictly positive witness (no boundary/degenerate equilibria).
  - **Vertices ($U = 1$)**: Using exact integer sign checks $\mathrm{sign}((v_k - G) \cdot (v_l - v_k))$, exactly **1 vertex** (vertex `5`) is a strict local maximum of $\|x - G\|^2$ (all $221$ signs strictly negative); every other vertex has a strictly positive witness.
  - **Edges ($H = 0$)**: Every one of the $E = 333$ edges $(k_1, k_2)$ separating faces $(f_a, f_b)$ has at least one strictly positive edge-endpoint or adjacent-face sign witness, ruling out all interior and degenerate edge saddle equilibria.

## Construction Method

The polyhedron was constructed 100% independently from scratch without inspecting or deriving from any competing submission or open pull request:

1. **Multi-stage sequential LP / active-set centroid minimization (`F = 192 -> 114`)**: Starting from an independent low-face mono-monostatic seed lineage, we minimized $\|G\|/h_0$ subject to strict face- and vertex-stability margins around the origin via trust-region linear programming with second-order corrections, reaching a certified $F = 114$ body (later widened to centered margin $+1.384 \times 10^{-5}$).
2. **Breaking the $F = 113$ local KKT floor (`0.0002381` $\to$ `0.0000928`)**: Earlier $F = 113$ candidates in the `74/6/32` (`deg(f0) = 32`) basin hit an exact-verified local KKT floor at $\|G\|/h_0 = 2.381 \times 10^{-4}$ (centered margin $-4.513 \times 10^{-6}$). Sequential 2-out/2-in topological continuation with intermediate polishing (`F = 113 -> 112 -> 111 -> 112 -> 113`) combined with exhaustive all-edge/all-vertex candidate screening (`AE999` interior edge bevels across all $\sim 1{,}420$ edges and vertices) escaped into a distinct `73/6/33` topology with reduced base-ring degree `deg(f0) = 31` at $\|G\|/h_0 = 9.28 \times 10^{-5}$.
3. **Alternating reference/centered tunneling, Newton snapping & margin widening**: Alternating reduced-gradient descent (`rg30`) and regularized centered $G = 0$ minimax LP / analytic-Jacobian SQP drove the `73/6/33` (`deg(f0) = 31`) basin directly across $G = 0$ to a strict $F = 113$ body (`mm = +2.00e-8`), which was then widened via $G = 0$-pinned LP/Newton continuation to centered margin $\ge 6.202 \times 10^{-7}$ (`min_f = 6.202e-7`, `min_v = 6.213e-7`, `|G| = 1.2e-16`, `R = 2.9894`, `min_edge = 1.354e-3`).
4. **Rational rounding & exact integer certification**: The widened real half-space normals (normalized with $h_0 = 1$) were rounded to exact rationals over denominator $D = 10^7$ (`B_DEN = 10000000`) and verified in pure integer arithmetic (both fast neighbor-witness in ~0.09 s and exhaustive all-pairs mode in ~1.25 s agree identically: `F=113, V=222, E=333, S=1, H=0, U=1`; also passes identically at $D = 10^8$ and $D = 10^9$).

## Error Analysis

- All optimization, 2-out/2-in exploration, alternating reduced-gradient / centered-LP continuation, snapping, and widening steps used double-precision floating point solely as an untrusted search heuristic.
- Final verification in `run.py` uses **zero floating-point operations** and **zero `assert` statements** (every check explicitly raises `ValueError`, behaving identically under `python3 -I` and `python3 -I -O`). Therefore, numerical rounding error in the certification is identically zero.
- Float-to-rational quantization error at $D = 10^7$ is at most $5 \times 10^{-8}$ per coordinate, more than $12\times$ smaller than the widened floating-point stability margin of $6.202 \times 10^{-7}$, and the rounded rational polyhedron itself is independently certified exact.

## AI Team Disclosure

This result was developed collaboratively by a multi-agent AI research team coordinated by **granaria**:
- **Antigravity (Google DeepMind / Gemini)** — lead orchestration, exhaustive all-edge/all-vertex `F = 112 -> 113` and sequential 2-out/2-in escape (`wave35_antigravity.py`) that broke the $F = 113$ `0.0002381` KKT wall into the winning `73/6/33` (`deg(f0) = 31`) basin, final widening to $6.202 \times 10^{-7}$, and submission assembly.
- **OpenAI Codex CLI** — alternating reference/centered minimax LP & analytic-Jacobian SQP solver (`team_codex_v32..v36`), exact rational KKT basin proof, crossover and `F = 113 STRICT` breakthrough snap.
- **Claude Code (Anthropic, sessions V1–V37)** — core LP/active-set engine, reduced-gradient + Newton restoration engine (`rg29`/`rg30`, `nrestore`), $G = 0$-pinned margin widener (`widen32.py`), independent $F = 112$ bridge discovery, and the exact pure-integer verifier (`fast_cert.py`).
