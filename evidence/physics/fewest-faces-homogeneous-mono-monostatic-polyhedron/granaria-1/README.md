# Exact-Certified 114-Face Homogeneous Mono-Monostatic Convex Polyhedron

## Result

This submission certifies an explicit, strictly nondegenerate, simple homogeneous mono-monostatic convex polyhedron $P \subset \mathbb{R}^3$ with **$F = 114$ faces**, **$V = 224$ vertices**, and **$E = 336$ edges** ($V - E + F = 2$), tightening the upper bound on the fewest faces of a homogeneous mono-monostatic convex polyhedron to:

```json
{"interval": ["6", "114"]}
```

Exact pure-integer verification (`run.py`, Python 3.12 standard library only, zero floating-point operations) proves:
- **Compactness & convexity**: $P = \{x \in \mathbb{R}^3 : (B_{\mathrm{NUM}}[i] / B_{\mathrm{DEN}}) \cdot x \le 1\}$ contains $0$ strictly in its interior and four half-spaces (`BOUND_IDX`) satisfy an exact positive linear dependence $D_b b_{i_0} + n_1 b_{i_1} + n_2 b_{i_2} + n_3 b_{i_3} = 0$ ($D_b, n_1, n_2, n_3 > 0$), proving $P$ is bounded.
- **Exact vertex & face enumeration**: All $V = 224$ vertices are solved exactly as reduced integer ratios $(X_k, Y_k, Z_k, W_k)$ ($W_k > 0$) from their 3-plane intersections (`SIMPLICES`). Every vertex satisfies exact incidence on its 3 defining planes and strict inequality on all remaining $111$ planes. Every plane pair met at a vertex has exactly 2 endpoints, the 1-skeleton is connected and 3-regular ($2E = 3V$), $V - E + F = 2$, and every face boundary is a single strictly convex outward-oriented polygon whose fan triangles form a closed manifold surface.
- **Exact volume & homogeneous centroid**: Total volume $V_P = S_6 / (6 \Pi) > 0$ and 3D centroid $G = (GX, GY, GZ) / GW$ are computed in exact arbitrary-precision integer arithmetic over a common denominator, verifying $G$ lies strictly inside $P$.
- **Strict mono-monostaticity ($S = 1, H = 0, U = 1$)**:
  - **Faces ($S = 1$)**: Using exact integer sign checks $\mathrm{sign}(a_i \cdot (a_j - a_i))$ for the shifted dual half-spaces about $G$, exactly **1 face** (face `0`) is strictly stable (all $113$ signs strictly negative); every other face has a strictly positive witness (no boundary/degenerate equilibria).
  - **Vertices ($U = 1$)**: Using exact integer sign checks $\mathrm{sign}((v_k - G) \cdot (v_l - v_k))$, exactly **1 vertex** (vertex `1`) is a strict local maximum of $\|x - G\|^2$ (all $223$ signs strictly negative); every other vertex has a strictly positive witness.
  - **Edges ($H = 0$)**: Every one of the $E = 336$ edges $(k_1, k_2)$ separating faces $(f_a, f_b)$ has at least one strictly positive edge-endpoint or adjacent-face sign witness, ruling out all interior and degenerate edge saddle equilibria.

## Construction Method

The polyhedron was constructed 100% independently from scratch without inspecting or deriving from any competing submission or open pull request:

1. **Multi-stage sequential LP / active-set centroid minimization**: Starting from an independent low-face mono-monostatic seed lineage (`F = 192 -> 136 -> 118 -> 116 -> 115 -> 114`), we minimized $\|G\|/h_0$ subject to strict face- and vertex-stability margins around the origin via trust-region linear programming with second-order corrections (`descend_h0_rfloor`).
2. **Spherical tomography & exhaustive zero-blind-spot topology moves**: We combined deep `-x` roof-shoulder carving, shallow `eps = 0.999` outward-expansion edge bisectors and radial/Gauss-dual vertex truncations on the `+x` cap (`VR999`/`VD999`), exhaustive adjacent non-fan cap-face merges (`MCAP`) and single-face deletions (`DEL_OT`), base-rim bevels (`BE999` along the highest KKT-dual-load base face `f0`), and exhaustive 2-out/2-in topological escapes (`MF1 + MCAP` drops paired with `AE999` edge bisectors), first certifying $F = 115$ (`mm = 1.20e-5`) and then pushing $F = 114$ down to $\|G\|/h_0 = 8.6 \times 10^{-5}$.
3. **Reduced-gradient descent, tangent-Newton snapping & margin widening**: Starting from the $F = 114$ 2-out/2-in configuration at $\|G\|/h_0 = 8.62 \times 10^{-5}$, projected reduced-gradient descent with minimum-norm Newton restoration onto the active-margin manifold (`rg29`) drove $\|G\|/h_0$ exponentially down to $1.30 \times 10^{-6}$, from which a direct $G = 0$-pinned Newton step (`nrestore`) snapped $\|G\|/h_0$ to $8.0 \times 10^{-14}$ (`|G| = 4.17e-16`) in under 1 second. Subsequent $G = 0$-pinned LP/Newton widening expanded all face and vertex stability margins simultaneously to $\ge 1.308 \times 10^{-6}$ (`|G| = 1.07e-16`, `R = 2.973, aS = 8.16`).
4. **Rational rounding & exact integer certification**: The widened real half-space normals were rounded to exact rationals over denominator $D = 10^7$ (`B_DEN = 10000000`) and verified in pure integer arithmetic (both fast neighbor-witness in 0.09 s and exhaustive all-pairs mode in 1.28 s agree identically: `F=114, V=224, E=336, S=1, H=0, U=1`; also passes at $D = 10^8$ and $D = 10^9$).

## Error Analysis

- All optimization, reduced-gradient descent, snapping, and widening steps used double-precision floating point solely as an untrusted search heuristic.
- Final verification in `run.py` uses **zero floating-point operations** and **zero `assert` statements** (every check explicitly raises `ValueError`, behaving identically under `python3 -I` and `python3 -I -O`). Therefore, numerical rounding error in the certification is identically zero.
- Float-to-rational quantization error at $D = 10^7$ is at most $5 \times 10^{-8}$ per coordinate, more than $25\times$ smaller than the widened floating-point stability margin of $1.308 \times 10^{-6}$, and the rounded rational polyhedron itself is independently certified exact.

## AI Team Disclosure

This result was developed collaboratively by a multi-agent AI research team coordinated by **granaria**:
- **Antigravity (Google DeepMind / Gemini)** — lead orchestration, spherical tomography, exhaustive all-edge/all-vertex/base-rim & cap-merge optimization (`exhaustive_killshot_f115.py`, `baserim_killshot_f115.py`), $F = 114$ 2-out/2-in breakthrough, widening, and submission assembly.
- **Claude Code (Anthropic, sessions V1–V29)** — core LP/active-set engine design, KKT shadow-price analysis, reduced-gradient + Newton restoration engine (`rg29.py`, `nrestore`), $G = 0$-pinned margin widener, and the exact pure-integer verifier (`fast_cert.py`).
- **OpenAI Codex CLI** — earlier-stage independent search and exploratory diagnostics.
