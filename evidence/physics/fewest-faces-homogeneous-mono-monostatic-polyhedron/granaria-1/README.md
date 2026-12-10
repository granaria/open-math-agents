# Exact-Certified 115-Face Homogeneous Mono-Monostatic Convex Polyhedron

## Result

This submission certifies an explicit, strictly nondegenerate, simple homogeneous mono-monostatic convex polyhedron $P \subset \mathbb{R}^3$ with **$F = 115$ faces**, **$V = 226$ vertices**, and **$E = 339$ edges** ($V - E + F = 2$), tightening the upper bound on the fewest faces of a homogeneous mono-monostatic convex polyhedron to:

```json
{"interval": ["6", "115"]}
```

Exact pure-integer verification (`run.py`, Python 3.12 standard library only, zero floating-point operations) proves:
- **Compactness & convexity**: $P = \{x \in \mathbb{R}^3 : (B_{\mathrm{NUM}}[i] / B_{\mathrm{DEN}}) \cdot x \le 1\}$ contains $0$ strictly in its interior and four half-spaces (`BOUND_IDX`) satisfy an exact positive linear dependence $D_b b_{i_0} + n_1 b_{i_1} + n_2 b_{i_2} + n_3 b_{i_3} = 0$ ($D_b, n_1, n_2, n_3 > 0$), proving $P$ is bounded.
- **Exact vertex & face enumeration**: All $V = 226$ vertices are solved exactly as reduced integer ratios $(X_k, Y_k, Z_k, W_k)$ ($W_k > 0$) from their 3-plane intersections (`SIMPLICES`). Every vertex satisfies exact incidence on its 3 defining planes and strict inequality on all remaining $112$ planes. Every plane pair met at a vertex has exactly 2 endpoints, the 1-skeleton is connected and 3-regular ($2E = 3V$), $V - E + F = 2$, and every face boundary is a single strictly convex outward-oriented polygon whose fan triangles form a closed manifold surface.
- **Exact volume & homogeneous centroid**: Total volume $V_P = S_6 / (6 \Pi) > 0$ and 3D centroid $G = (GX, GY, GZ) / GW$ are computed in exact arbitrary-precision integer arithmetic over a common denominator, verifying $G$ lies strictly inside $P$.
- **Strict mono-monostaticity ($S = 1, H = 0, U = 1$)**:
  - **Faces ($S = 1$)**: Using exact integer sign checks $\mathrm{sign}(a_i \cdot (a_j - a_i))$ for the shifted dual half-spaces about $G$, exactly **1 face** (face `0`) is strictly stable (all $114$ signs strictly negative); every other face has a strictly positive witness (no boundary/degenerate equilibria).
  - **Vertices ($U = 1$)**: Using exact integer sign checks $\mathrm{sign}((v_k - G) \cdot (v_l - v_k))$, exactly **1 vertex** (vertex `0`) is a strict local maximum of $\|x - G\|^2$ (all $225$ signs strictly negative); every other vertex has a strictly positive witness.
  - **Edges ($H = 0$)**: Every one of the $E = 339$ edges $(k_1, k_2)$ separating faces $(f_a, f_b)$ has at least one strictly positive edge-endpoint or adjacent-face sign witness, ruling out all interior and degenerate edge saddle equilibria.

## Construction Method

The polyhedron was constructed 100% independently from scratch without inspecting or deriving from any competing submission or open pull request:

1. **Multi-stage sequential LP / active-set centroid minimization**: Starting from an independent low-face mono-monostatic seed lineage (`F = 192 -> 136 -> 118`), we minimized $\|G\|/h_0$ subject to strict face- and vertex-stability margins around the origin via trust-region linear programming with second-order corrections (`descend_h0_rfloor`).
2. **Spherical tomography & structural topology moves**: We combined deep `-x` roof-shoulder carving, shallow `eps = 0.999` outward-expansion edge bisectors and radial/Gauss-dual vertex truncations on the `+x` cap (`VR999`/`VD999`), exhaustive adjacent non-fan cap-face merges (`MCAP`) and single-face deletions (`DEL_OT`), and newly discovered base-rim bevels (`BE999` along the highest KKT-dual-load base face `f0`).
3. **Reduced-gradient exact snapping & margin widening**: From the $F = 115$ configuration reaching $\|G\|/h_0 = 3 \times 10^{-6}$ (via `DEL_OT:f10 + AE999:f10_108:w35`), a projected reduced-gradient solver with minimum-norm Newton restoration onto the active-margin manifold drove $\|G\|/h_0$ to $0$ in 1.31 s, and $G = 0$-pinned LP/Newton widening expanded all face and vertex stability margins simultaneously to $\ge 1.20 \times 10^{-5}$ (`|G| = 3.41e-16`).
4. **Rational rounding & exact integer certification**: The widened real half-space normals were rounded to exact rationals over denominator $D = 10^6$ (`B_DEN = 1000000`) and verified in pure integer arithmetic (both fast neighbor-witness and exhaustive all-pairs modes agree identically: `F=115, V=226, E=339, S=1, H=0, U=1`, running in ~0.10 s).

## Error Analysis

- All optimization, snapping, and widening steps used double-precision floating point solely as an untrusted search heuristic.
- Final verification in `run.py` uses **zero floating-point operations** and **zero `assert` statements** (every check explicitly raises `ValueError`, behaving identically under `python3 -I` and `python3 -I -O`). Therefore, numerical rounding error in the certification is identically zero.
- Rounding error from float-to-rational quantization at $D = 10^6$ is at most $5 \times 10^{-7}$ per coordinate, well below the widened floating-point stability margin of $1.20 \times 10^{-5}$, and the rounded rational polyhedron itself is independently certified exact.

## AI Team Disclosure

This result was developed collaboratively by a multi-agent AI research team coordinated by **granaria**:
- **Antigravity (Google DeepMind / Gemini)** — lead orchestration, spherical tomography, exhaustive all-edge/all-vertex/base-rim & cap-merge optimization (`exhaustive_killshot_f115.py`, `baserim_killshot_f115.py`), widening, and submission assembly.
- **Claude Code (Anthropic, sessions V1–V29)** — core LP/active-set engine design, KKT shadow-price analysis, reduced-gradient exact snapper (`rg29.py`), $G = 0$-pinned margin widener, and the exact pure-integer verifier (`fast_cert.py`).
- **OpenAI Codex CLI** — earlier-stage independent search and exploratory diagnostics.
