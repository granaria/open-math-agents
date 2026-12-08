# Certified Upper Bound on the Site Percolation Threshold of the Square Lattice

## 1. Certified Result

This contribution certifies the rigorous enclosure
$$p_c^{\mathrm{site}}(\mathbb{Z}^2) \in [0.556,\; 0.613]$$
with exact rational endpoints $139/250$ and $613/1000$:

- **Certified upper bound**: $p_c^{\mathrm{site}}(\mathbb{Z}^2) \le 0.613 = \frac{613}{1000}$, proved completely from scratch in exact arbitrary-precision integer arithmetic by `run.py`.
- **Lower endpoint**: $p_c^{\mathrm{site}}(\mathbb{Z}^2) > 0.556$, the refereed lower bound of van den Berg and Ermakov (1996), paired with our one-sided certified upper bound as permitted by the problem specification.

Comparison with prior rigorous upper bounds on $p_c^{\mathrm{site}}(\mathbb{Z}^2)$ (numerical value $p_c \approx 0.592746$):
- Wierman (1995, refereed): $0.679492$
- Oberly & Wierman (2024, refereed): $0.666894$
- D. Niedbala Giraudin (2026 preprint, Hexagon `2611.00065`): $0.6463$
- Su Xu (2026 preprint, Hexagon `2611.01212`): $0.63345$
- D. Seung (Dec 2026 preprint): $0.6275$
- **This work (exact integer certificate)**: **$0.613$** (improving on the best refereed upper bound by $0.053894$, on the progress threshold $0.63345$ by $0.02045$, and on the December 2026 preprint $0.6275$ by $0.0145$).

---

## 2. Method Overview: $D_{2,xy}$-Symmetric $(8, 8)$ Half-Tile Shifted Substitution

Substitution bounds on $p_c^{\mathrm{site}}(\mathbb{Z}^2)$ compare site percolation on the line graph $L(\mathbb{Z}^2)$ (whose exact site threshold is $p_c^{\mathrm{site}}(L(\mathbb{Z}^2)) = p_c^{\mathrm{bond}}(\mathbb{Z}^2) = 1/2$ by Kesten 1980) against $\mathbb{Z}^2$ via a sequence of local couplings on shifted $4 \times 4$ tilings. Recent shifted-substitution constructions on $4 \times 4$ tiles shift consecutive tilings diagonally by $(+1, +1) \pmod 4$, whose common refinement splits each $4 \times 4$ tile into four independent sub-blocks of sizes $(9, 3, 3, 1)$, severing $7$ internal nearest-neighbor edges per tile.

Here we introduce a **4-step $D_{2,xy}$-symmetric $(8, 8)$ half-tile shifted substitution chain with mid-chain corner removal**:

1. **Axis-aligned half-tile shifts**: Consecutive $4 \times 4$ tilings $\mathcal{T}_k$ and $\mathcal{T}_{k+1}$ shift strictly along a coordinate axis by $(+2, 0)$ or $(0, +2) \pmod 4$ (alternating `H -> V -> H`). The common refinement splits each $4 \times 4$ tile into **only two** $2 \times 4$ (or $4 \times 2$) half-tiles, severing only **$4$** internal edges per tile instead of $7$.
2. **Simultaneous $D_{2,xy}$-invariant product measures**: Each intermediate global measure $\mathbb{P}_{k+1}$ ($k = 0, 1, 2$) is an independent product over half-tiles using a single reflection-invariant probability law $\nu_k$ on $\{0,1\}^{2 \times 4}$ ($136$ orbits under vertical reflection $f_y$), placed as $\nu_k$ on one half and its reflection $f_x(\nu_k)$ on the complementary half. Consequently, $\mathbb{P}_{k+1}$ is **simultaneously** a $D_{2,xy}$-invariant product measure across both $\mathcal{T}_k$ and $\mathcal{T}_{k+1}$.
3. **Mid-chain corner removal (`[1, 1, 5, 1]`)**: Instead of removing the $4$ corner black faces at step $0$ against a frozen i.i.d. input, steps $0$ and $1$ each delete only a single strictly interior center face `(1, 1)`, building correlated half-tile fields $\nu_0, \nu_1$; step $2$ then deletes the $4$ corner faces together with its center face while **both** its input ($\nu_1$) and output ($\nu_2$) are free correlated half-tile distributions; and step $3$ deletes the final strictly interior center face `(1, 1)` into $\mathrm{Bernoulli}(0.613)^{\otimes \mathbb{Z}^2}$.
4. **Compact, zero-float, unquotiented verification**: The entire certificate consists of just $3 \times 136 = 408$ nonnegative integers embedded directly in `run.py` (~24 KB total). Running `run.py` uses **only the Python 3.12 standard library and exact arbitrary-precision integers**, computes exact big-integer Dinic max-flows from scratch, **explicitly lifts** every step's flow to the **full unquotiented 33,474-state boundary partition poset $\mathcal{C}_{12}$**, and checks exact integer conservation at all 33,474 states in under 10 seconds.

---

## 3. Complete Mathematical Proof

### 3.1. Starting Lattice $G_0 \cong L(\mathbb{Z}^2)$ and Supercriticality at $q_0$

Let $\mathbb{Z}^2$ carry its standard nearest-neighbor edge set. Partition the unit squares $[x, x+1] \times [y, y+1]$ ($x, y \in \mathbb{Z}$) in checkerboard fashion, calling a square **black** if $x + y \equiv 0 \pmod 2$. Define $G_0$ on vertex set $\mathbb{Z}^2$ by adding both diagonal edges $\{(x,y), (x+1,y+1)\}$ and $\{(x+1,y), (x,y+1)\}$ to every black square, so each black square induces a $K_4$ clique on its four vertices.

**Lemma 1.** *$G_0$ is isomorphic to the line graph $L(\mathbb{Z}^2)$, and therefore $p_c^{\mathrm{site}}(G_0) = p_c^{\mathrm{bond}}(\mathbb{Z}^2) = 1/2$.*

*Proof.* Let $B = \{(x,y) \in \mathbb{Z}^2 : x+y \equiv 0 \pmod 2\}$ index the black squares, and form a graph $H$ on $B$ by joining $(x,y)$ and $(x',y')$ whenever $|x-x'| = |y-y'| = 1$. The bijection $(u,v) \mapsto (u+v, u-v)$ gives $H \cong \mathbb{Z}^2$. Every vertex $v = (a,b) \in \mathbb{Z}^2$ belongs to exactly two black squares: $(a,b)$ and $(a-1,b-1)$ if $a+b$ is even, or $(a-1,b)$ and $(a,b-1)$ if $a+b$ is odd; these two black squares are adjacent in $H$ and share $v$ as their unique common corner. Conversely, every edge of $H$ connects two black squares sharing a unique vertex of $\mathbb{Z}^2$, and every nearest-neighbor edge of $\mathbb{Z}^2$ lies on the boundary of a unique black square. Thus two vertices of $\mathbb{Z}^2$ are adjacent in $G_0$ if and only if they lie in a common black square, i.e., if and only if their corresponding edges of $H$ share an endpoint. Hence $G_0 \cong L(H) \cong L(\mathbb{Z}^2)$. Site percolation on $L(\mathbb{Z}^2)$ is identical to bond percolation on $\mathbb{Z}^2$, whose threshold is $1/2$ by Kesten (1980). $\square$

We fix the exact rational starting density
$$q_0 = \frac{50001}{100000} > \frac{1}{2}.$$
Let $\mathbb{P}_0 = \mathrm{Bernoulli}(q_0)^{\otimes \mathbb{Z}^2}$, and for any spanning subgraph $G \subseteq G_0$ let $A_\infty(G)$ denote the event that the open subgraph of $G$ contains an infinite connected component. By Lemma 1 and $q_0 > 1/2$, $\theta_{G_0}(q_0) = \mathbb{P}_0(0 \leftrightarrow \infty \text{ in } G_0) > 0$, hence
$$\mathbb{P}_0(A_\infty(G_0)) \ge \theta_{G_0}(q_0) > 0.$$
Choosing a strict rational $q_0 > 1/2$ eliminates any need for a continuity argument at $q_0 = 1/2$.

### 3.2. Graph Sequence $G_0 \supset G_1 \supset G_2 \supset G_3 \supset G_4 = \mathbb{Z}^2$ and Shifted $4 \times 4$ Tilings

Modulo $4\mathbb{Z}^2$, there are exactly $8$ periodic classes of black squares:
$$\mathcal{B}_4 = \{(0,0), (0,2), (2,0), (2,2), (1,1), (1,3), (3,1), (3,3)\}.$$
For any shift $(s_x, s_y) \in \{0,1,2,3\}^2$, let $\mathcal{T}(s_x, s_y)$ partition $\mathbb{Z}^2$ into pairwise disjoint $4 \times 4$ vertex blocks
$$T_{a,b}(s_x, s_y) = \{4a + s_x + \ell_x,\; 4b + s_y + \ell_y : 0 \le \ell_x, \ell_y \le 3\}, \qquad (a,b) \in \mathbb{Z}^2.$$
A black square $[g_x, g_x+1] \times [g_y, g_y+1]$ lies **strictly inside** a tile of $\mathcal{T}(s_x, s_y)$ if and only if its local lower-left coordinates $\ell_x = (g_x - s_x) \bmod 4$ and $\ell_y = (g_y - s_y) \bmod 4$ satisfy $0 \le \ell_x, \ell_y \le 2$.

Our $M = 4$ chain uses shifts $\mathcal{T}_k = \mathcal{T}(s_x^{(k)}, s_y^{(k)})$ and face deletions as follows:

| Step $k$ | Tile shift $(s_x, s_y)$ | Transition to $k+1$ | Global black faces removed (mod 4) | Local tile coords $(\ell_x, \ell_y)$ | Internal faces before $\to$ after |
| :---: | :---: | :---: | :--- | :--- | :---: |
| $0$ | $(0, 0)$ | `H`: $(+2, 0)$ | $\{(1,1)\}$ | $\{(1,1)\}$ | $5 \to 4$ |
| $1$ | $(2, 0)$ | `V`: $(0, +2)$ | $\{(3,1)\}$ | $\{(1,1)\}$ | $5 \to 4$ |
| $2$ | $(2, 2)$ | `H`: $(+2, 0)$ | $\{(0,0),(0,2),(2,0),(2,2),(3,3)\}$ | $\{(0,0),(0,2),(2,0),(2,2),(1,1)\}$ | $5 \to 0$ |
| $3$ | $(0, 2)$ | final ($\mathbb{Z}^2$) | $\{(1,3)\}$ | $\{(1,1)\}$ | $1 \to 0$ |

At each step $k \in \{0, 1, 2, 3\}$, $G_{k+1}$ is obtained from $G_k$ by removing the diagonal edges of the listed periodic classes of black squares. Every removed face satisfies $0 \le \ell_x, \ell_y \le 2$ inside every tile $T \in \mathcal{T}_k$, and the union of removed classes across $k = 0, 1, 2, 3$ is all $8$ elements of $\mathcal{B}_4$. Consequently:
1. $G_k$ and $G_{k+1}$ have the **exact same inter-tile edges** (edges whose endpoints lie in two distinct tiles of $\mathcal{T}_k$).
2. Every edge of $G_0$ (and hence every $G_k \subseteq G_0$) has $\ell_\infty$-length $1$, so **no edge of $G_k$ connects an interior vertex $\{1,2\}^2$ of $T$ to $\mathbb{Z}^2 \setminus T$**; all inter-tile edges join $12$-vertex perimeters $\partial T$.
3. $G_4 = \mathbb{Z}^2$.

`run.py` explicitly verifies items (1)–(3) and asserts that the set of remaining black faces after step $3$ is empty.

### 3.3. Intermediate Half-Tile Product Measures $\mathbb{P}_1, \mathbb{P}_2, \mathbb{P}_3$

For each $j \in \{0, 1, 2\}$, let $\nu_j$ be a probability measure on $\{0,1\}^{2 \times 4}$ (coordinates $(h_x, h_y) \in \{0,1\} \times \{0,1,2,3\}$) invariant under vertical reflection $f_y : (h_x, h_y) \mapsto (h_x, 3 - h_y)$. Under $f_y$, $\{0,1\}^{2 \times 4}$ partitions into $136$ orbits. In `run.py`, $\nu_j$ is specified by exact nonnegative integers $w_j[0], \dots, w_j[135]$ and common denominator $S = 10{,}000{,}000$ such that every configuration $m$ in orbit $o$ has exact probability $w_j[o]/S$, explicitly checked to satisfy $\sum_{o=0}^{135} |O_o| w_j[o] = S$.

For each $k \in \{0, 1, 2\}$, define the global probability measure $\mathbb{P}_{k+1}$ on $\{0,1\}^{\mathbb{Z}^2}$ as an independent product over half-tiles:

- **Horizontal transition** (`H`, steps $k = 0, 2$, shift $(+2, 0) \pmod 4$): Partition each $T_{a,b}^{(k)} \in \mathcal{T}_k$ into its left $2 \times 4$ half $L_{a,b}$ (local $x \in \{0,1\}$) and right $2 \times 4$ half $R_{a,b}$ (local $x \in \{2,3\}$). Sample all $L_{a,b}, R_{a,b}$ independently, assigning $\nu_k$ to $L_{a,b}$ via $(h_x, h_y) \mapsto (x = h_x, y = h_y)$ and its horizontal mirror $f_x(\nu_k)$ to $R_{a,b}$ via $(h_x, h_y) \mapsto (x = 3 - h_x, y = h_y)$.
  - Restricted to each $T_{a,b}^{(k)} = L_{a,b} \sqcup R_{a,b} \in \mathcal{T}_k$, $\mathbb{P}_{k+1}$ is a product measure across $\mathcal{T}_k$ with exact tile marginal `H_out`($\nu_k$): each 16-bit tile configuration has probability $w_k[o_1] w_k[o_2] / S^2$.
  - Simultaneously, each shifted tile $T_{a,b}^{(k+1)} \in \mathcal{T}_{k+1}$ equals $R_{a,b} \sqcup L_{a+1, b}$, where $R_{a,b}$ occupies local $x' \in \{0,1\}$ via $(h_x, h_y) \mapsto (x' = 1 - h_x, y' = h_y)$ and $L_{a+1, b}$ occupies local $x' \in \{2,3\}$ via $(h_x, h_y) \mapsto (x' = 2 + h_x, y' = h_y)$. Thus the **exact same global measure $\mathbb{P}_{k+1}$** is also a product measure across $\mathcal{T}_{k+1}$ with tile marginal `H_in`($\nu_k$).
- **Vertical transition** (`V`, step $k = 1$, shift $(0, +2) \pmod 4$): The exact $90^\circ$-rotated construction on $4 \times 2$ bottom/top halves $B_{a,b}, U_{a,b}$, yielding simultaneous product structure across $\mathcal{T}_1$ (`V_out`) and $\mathcal{T}_2$ (`V_in`).

Finally, set $\mathbb{P}_4 = \mathrm{Bernoulli}(p)^{\otimes \mathbb{Z}^2}$ with $p = 613/1000 = 0.613$. Both $\mathbb{P}_0$ and $\mathbb{P}_4$ are i.i.d. across vertices, hence product measures across $\mathcal{T}_0$ and $\mathcal{T}_3$ respectively. Therefore, for **every** $k \in \{0, 1, 2, 3\}$, both $\mathbb{P}_k$ and $\mathbb{P}_{k+1}$ are product measures across the disjoint $4 \times 4$ tiles of $\mathcal{T}_k$.

### 3.4. Boundary Partition Poset $\mathcal{C}_{12}$ and Exact Unquotiented Flow Certification

Let $\partial T$ be the $12$-vertex perimeter of $\{0,1,2,3\}^2$ ordered cyclically. Given a configuration $\omega \in \{0,1\}^T$ and a tile graph $G[T]$ containing the $4 \times 4$ grid edges, let $\pi_{G[T]}(\omega)$ be the partial partition of $\partial T$ whose support is the set of open perimeter vertices and whose blocks are the equivalence classes of open perimeter vertices connected by an open path inside $G[T]$. Since adjacent perimeter vertices are joined by grid edges of $G[T]$, adjacent open perimeter vertices always lie in the same block. The set $\mathcal{C}_{12}$ of all such partial partitions of the $12$-cycle has $|\mathcal{C}_{12}| = 33{,}474$ elements.

Equip $\mathcal{C}_{12}$ with the natural partial order $\pi \le \pi'$:
1. every vertex open in $\pi$ is open in $\pi'$, and
2. every pair of perimeter vertices in the same block of $\pi$ lies in the same block of $\pi'$.

Let $\mu_k^{\mathrm{lo}}$ be the pushforward of $\mathbb{P}_k|_T$ under $\pi_{G_k[T]}$, and $\mu_k^{\mathrm{hi}}$ be the pushforward of $\mathbb{P}_{k+1}|_T$ under $\pi_{G_{k+1}[T]}$.

**Lemma 2 (Exact Rational Flow $\implies$ Monotone Coupling).** *Let $(\mathcal{P}, \le)$ be a finite poset and $\mu_{\mathrm{lo}}, \mu_{\mathrm{hi}}$ be probability distributions on $\mathcal{P}$. Suppose there exists a nonnegative function $F : \{(x,y) \in \mathcal{P}^2 : x < y\} \to \mathbb{Q}_{\ge 0}$ satisfying exact flow conservation at every $x \in \mathcal{P}$:*
$$\sum_{y : x < y} F(x, y) - \sum_{y : y < x} F(y, x) = \mu_{\mathrm{lo}}(x) - \mu_{\mathrm{hi}}(x).$$
*Then there exists a coupling $(X, Y)$ with marginals $\mu_{\mathrm{lo}}$ and $\mu_{\mathrm{hi}}$ such that $X \le Y$ almost surely.*

*Proof.* Initialize a nonnegative matrix $J(x,x) = \min(\mu_{\mathrm{lo}}(x), \mu_{\mathrm{hi}}(x))$ (and $J(x,y) = 0$ for $x \ne y$) together with residual supplies $r^+(x) = (\mu_{\mathrm{lo}}(x) - \mu_{\mathrm{hi}}(x))_+$ and demands $r^-(x) = (\mu_{\mathrm{hi}}(x) - \mu_{\mathrm{lo}}(x))_+$, so $\sum_{y > x} F(x,y) - \sum_{y < x} F(y,x) = r^+(x) - r^-(x)$ for all $x \in \mathcal{P}$. While $\sum_x r^+(x) > 0$, choose $x_0$ with $r^+(x_0) > 0$. Because $(\mathcal{P}, <)$ is a finite directed acyclic graph, following outgoing edges with $F(x_i, x_{i+1}) > 0$ cannot repeat a vertex and must reach a vertex $x_\ell$ with $r^-(x_\ell) > 0$ (since at any intermediate $x_i$ with $r^-(x_i) = 0$, positive inflow forces positive outflow). Set $\delta = \min(r^+(x_0), r^-(x_\ell), \min_{0 \le i < \ell} F(x_i, x_{i+1})) > 0$; add $\delta$ to $J(x_0, x_\ell)$ (valid since $x_0 < x_\ell$ by transitivity) and subtract $\delta$ from $r^+(x_0)$, $r^-(x_\ell)$, and each $F(x_i, x_{i+1})$. Conservation is preserved and at least one strictly positive quantity becomes zero, so the loop terminates in finitely many steps with $r^+ \equiv r^- \equiv 0$, yielding the required monotone coupling $J$. $\square$

**How `run.py` certifies Lemma 2 without trusting any symmetry quotient theorem:**
1. For each step $k \in \{0, 1, 2, 3\}$, `run.py` computes the exact integer numerators of $\mu_k^{\mathrm{lo}}$ and $\mu_k^{\mathrm{hi}}$ on **all $33{,}474$ unquotiented states** of $\mathcal{C}_{12}$ by summing exact integer configuration weights over all $2^{16} = 65{,}536$ tile masks.
2. It verifies exact $D_{2,xy}$-invariance on all $33{,}474$ states and runs exact pure-Python big-integer Dinic max-flow on the $8{,}555$-orbit Hasse DAG solely as an internal solver to obtain a sparse integer orbit flow $\{(u_{\mathrm{oid}}, v_{\mathrm{oid}}, f)\}$.
3. It **explicitly lifts** this orbit flow back to the **full unquotiented $33{,}474$-state poset $\mathcal{C}_{12}$** by applying all four symmetries $h \in D_{2,xy} = \{\mathrm{id}, f_x, f_y, r_{180}\}$ to a concrete witness edge $(u_0, v_0)$ for each active orbit edge. By the Orbit–Stabilizer theorem, each element $x$ in an orbit $O(u_0)$ appears $|D_{2,xy}| / |O(u_0)|$ times, cancelling the orbit size identically so that
   $$\sum_y F_{\mathrm{lift}}(x, y) - \sum_y F_{\mathrm{lift}}(y, x) = 4 \cdot D_k \cdot (\mu_k^{\mathrm{lo}}(x) - \mu_k^{\mathrm{hi}}(x)) \qquad \forall x \in \mathcal{C}_{12},$$
   where $D_k = \mathrm{lcm}(d_{\mathrm{lo}}, d_{\mathrm{hi}})$.
4. For **every single lifted edge** $(h(u_0), h(v_0))$, `run.py` directly checks `f > 0` and `dominates_direct(states[hu], states[hv])` (explicitly verifying $h(u_0) < h(v_0)$ element by element), and verifies exact big-integer conservation `net[x] == 4 * (num_lo[x] * mlo - num_hi[x] * mhi)` at **every single one of the $33{,}474$ states**. Dividing $F_{\mathrm{lift}}$ by $4 D_k$ directly exhibits the rational flow $F$ of Lemma 2 on $\mathcal{C}_{12}$.

### 3.5. Global Tile-Product Coupling and Conclusion

By Lemma 2, for each $k \in \{0, 1, 2, 3\}$ and each tile $T \in \mathcal{T}_k$, there exists a coupling $(X_T, Y_T)$ of $\mu_k^{\mathrm{lo}}$ and $\mu_k^{\mathrm{hi}}$ with $X_T \le Y_T$ almost surely. Conditionally on $(X_T, Y_T) = (x, y)$, independently sample $\omega_T \sim \mathbb{P}_k|_T(\,\cdot \mid \pi_{G_k[T]}(\omega_T) = x)$ and $\omega'_T \sim \mathbb{P}_{k+1}|_T(\,\cdot \mid \pi_{G_{k+1}[T]}(\omega'_T) = y)$. This gives a single-tile coupling $(\omega_T, \omega'_T)$ of $\mathbb{P}_k|_T$ and $\mathbb{P}_{k+1}|_T$ with $\pi_{G_k[T]}(\omega_T) \le \pi_{G_{k+1}[T]}(\omega'_T)$ almost surely.

Because both $\mathbb{P}_k$ and $\mathbb{P}_{k+1}$ are product measures across the disjoint tiles $T \in \mathcal{T}_k$, taking the independent product of these couplings over all $T \in \mathcal{T}_k$ yields a global coupling $(\omega^{(k)}, \omega^{(k+1)})$ of $\mathbb{P}_k$ and $\mathbb{P}_{k+1}$ on $\{0, 1\}^{\mathbb{Z}^2}$ such that
$$\pi_{G_k[T]}(\omega^{(k)}|_T) \le \pi_{G_{k+1}[T]}(\omega^{(k+1)}|_T) \qquad \text{simultaneously for all } T \in \mathcal{T}_k \text{ a.s.}$$

**Lemma 3.** *On this event, $\omega^{(k)} \in A_\infty(G_k) \implies \omega^{(k+1)} \in A_\infty(G_{k+1})$.*

*Proof.* Suppose $(G_k, \omega^{(k)})$ contains an infinite simple open path $\gamma$. Since each tile $T \in \mathcal{T}_k$ has only $16$ vertices, $\gamma$ visits infinitely many distinct tiles. Because no edge of $G_k$ connects an interior vertex of a tile to $\mathbb{Z}^2 \setminus T$, $\gamma$ decomposes into alternating intra-tile open excursions (entering $T$ at some $u \in \partial T$ and exiting at some $v \in \partial T$ in the same block of $\pi_{G_k[T]}(\omega^{(k)}|_T)$) and open inter-tile edges of $G_k$ joining perimeter vertices of distinct tiles. Since $\pi_{G_k[T]}(\omega^{(k)}|_T) \le \pi_{G_{k+1}[T]}(\omega^{(k+1)}|_T)$ for every $T \in \mathcal{T}_k$, every perimeter vertex on $\gamma$ remains open in $\omega^{(k+1)}$, every inter-tile edge of $G_k$ is also an inter-tile edge of $G_{k+1}$, and every excursion endpoint pair $(u, v)$ remains connected by an open path inside $(G_{k+1}[T], \omega^{(k+1)}|_T)$. Concatenating these open paths produces an infinite open walk visiting infinitely many distinct tiles in $(G_{k+1}, \omega^{(k+1)})$, hence an infinite open connected component. $\square$

Chaining Lemma 3 across $k = 0, 1, 2, 3$ yields
$$0 < \theta_{G_0}(q_0) \le \mathbb{P}_0(A_\infty(G_0)) \le \mathbb{P}_1(A_\infty(G_1)) \le \mathbb{P}_2(A_\infty(G_2)) \le \mathbb{P}_3(A_\infty(G_3)) \le \mathbb{P}_4(A_\infty(\mathbb{Z}^2)).$$
Finally, since $\mathbb{P}_4 = \mathrm{Bernoulli}(0.613)^{\otimes \mathbb{Z}^2}$ is translation-invariant and $\mathbb{Z}^2$ is countable,
$$0 < \mathbb{P}_4(A_\infty(\mathbb{Z}^2)) = \mathbb{P}_4\Big(\bigcup_{v \in \mathbb{Z}^2} \{v \leftrightarrow \infty \text{ in } \mathbb{Z}^2\}\Big) \le \sum_{v \in \mathbb{Z}^2} \theta_{\mathbb{Z}^2}(0.613),$$
forcing $\theta_{\mathbb{Z}^2}(0.613) > 0$. Since $\theta_{\mathbb{Z}^2}$ is nondecreasing, $p_c^{\mathrm{site}}(\mathbb{Z}^2) \le 0.613$. $\blacksquare$

---

## 4. Error Analysis and Verification Integrity

- **Zero floating-point arithmetic**: `run.py` imports only Python 3.12 standard library modules (`collections`, `fractions`, `json`, `math`, `sys`) and contains no float literals and no floating-point division anywhere. Every probability numerator, common denominator, max-flow capacity, and conservation identity is evaluated in exact arbitrary-precision Python integer arithmetic (`int` / `Fraction`).
- **Exhaustive state and mask coverage**: Every tile-to-boundary map is evaluated over all $2^{16} = 65{,}536$ tile masks, every distribution sum is asserted equal to its exact denominator ($100000^{16}$, $1000^{16}$, or $10000000^2$), every lifted edge is directly checked for $u < v$ and $f > 0$, and exact integer conservation is verified at all $33{,}474$ states of $\mathcal{C}_{12}$ across all $4$ steps (89,148 lifted edges in total).
- **Separation of search and certification**: The embedded integer weights $w_j$ were discovered offline using sequential linear programming (SciPy HiGHS + `csgraph.maximum_flow`), but the mathematical validity of the bound depends **solely** on the exact integer identities verified from scratch by `run.py`.
- **Resource footprint**: Runs deterministically on 1 CPU core in ~8.4 seconds with ~80 MB peak RSS (well within the 10-minute / 2 GB sandbox limit).

---

## 5. References

1. H. Kesten, *The critical probability of bond percolation on the square lattice equals $1/2$*, Communications in Mathematical Physics **74** (1980), 41–59.
2. J. van den Berg and A. Ermakov, *A new lower bound for the critical probability of site percolation on the square lattice*, Random Structures & Algorithms **8** (1996), 199–212.
3. J. C. Wierman, *Substitution method critical probability bounds for the square lattice site percolation model*, Combinatorics, Probability and Computing **4** (1995), 181–188.
4. S. Oberly and J. C. Wierman, *A new upper bound for the site percolation threshold of the square lattice*, Springer (2024).
5. D. Niedbala Giraudin, *Rigorous bounds for the square lattice site percolation threshold*, Hexagon preprint `2611.00065` (2026).
6. Su Xu, *Improved rigorous bounds on the square-lattice site percolation threshold*, Hexagon preprint `2611.01212` (2026).
7. D. Seung, *Formalized bounds on square-lattice site percolation*, Hexagon preprint (December 2026).
