#!/usr/bin/env python3
"""
Certified rigorous upper bound on the site percolation threshold of Z^2
via a D2_xy-symmetric (8, 8) half-tile shifted substitution chain from L(Z^2) to Z^2.

All probability distributions, max-flow computations, and unquotiented poset flow
conservation checks use ONLY exact Python arbitrary-precision integers (zero floats,
zero third-party libraries).

Outputs {"interval": ["0.556", "<upper>"]} on the last line of stdout, pairing our
certified upper bound with the refereed lower bound p_c > 0.556 of van den Berg
and Ermakov (Random Structures & Algorithms 8, 1996).
"""
from collections import deque
from fractions import Fraction
import json
import math
import sys

# =============================================================================
# 1. EMBEDDED EXACT RATIONAL CERTIFICATE
# =============================================================================

LOWER_BOUND_STR = "0.556"  # van den Berg & Ermakov (1996), refereed lower bound

# Starting site probability on L(Z^2) (exact p_c = 1/2 by Kesten 1980):
Q0_NUM = 50001
Q0_DEN = 100000

# Certified upper bound on p_c^site(Z^2):
P_NUM = 613
P_DEN = 1000
UPPER_BOUND_STR = "0.613"

# Sequence of 4x4 tile origins mod 4 and periodic black faces (mod 4) removed at each step.
# Consecutive shifts differ by (+2, 0) or (0, +2) mod 4, splitting each 4x4 tile
# into two 2x4 (or 4x2) half-tiles.
SHIFTS = [(0, 0), (2, 0), (2, 2), (0, 2)]
REMOVED_FACES = [[(1, 1)], [(3, 1)], [(0, 0), (0, 2), (2, 0), (2, 2), (3, 3)], [(1, 3)]]

# Exact integer denominator S for each intermediate 2x4 half-tile law nu_j, and
# per-configuration integer weights w_j[0..135] on the 136 f_y-orbits of {0,1}^(2x4).
HALF_DEN = 10000000
W_FIELDS = [
    [
        33665, 29603, 29822, 32014, 34008, 41771, 52600, 34167, 36406, 37538, 39082, 28907,
        24436, 47, 43549, 39855, 37698, 95749, 45822, 38879, 31531, 29945, 41164, 31769,
        19844, 16080, 31314, 0, 11416, 28207, 35870, 36400, 53384, 52932, 34834, 40902,
        40937, 31179, 13180, 26931, 42225, 45416, 0, 2278, 14139, 38864, 47750, 40756,
        99121, 44038, 44764, 44008, 60388, 63177, 35604, 44049, 53922, 50204, 33689, 23237,
        4712, 633, 35489, 30263, 36932, 29455, 38592, 37982, 16388, 10370, 28057, 30751,
        26277, 49318, 19700, 64230, 29614, 21852, 38704, 84848, 63441, 40337, 27123, 40385,
        69316, 77942, 34400, 46661, 35722, 43282, 57545, 68113, 38255, 48279, 41742, 44834,
        40730, 43444, 72741, 60896, 55869, 42060, 27610, 34938, 25784, 11024, 12459, 26181,
        28643, 17068, 40184, 39595, 57936, 56036, 27181, 26883, 37001, 42548, 39944, 41299,
        55943, 50185, 33621, 36835, 44834, 46544, 40945, 48213, 38943, 44834, 47163, 88725,
        71752, 49404, 47106, 110205,
    ],
    [
        8355, 24787, 22246, 20287, 43586, 40555, 33028, 57662, 47519, 17274, 20897, 14946,
        0, 19018, 53304, 57224, 32317, 42451, 73376, 57026, 17747, 63088, 56713, 32587,
        5, 29094, 18912, 0, 0, 377, 28275, 8519, 43366, 40615, 24227, 14194,
        40874, 33722, 7355, 3002, 24151, 42808, 0, 0, 19724, 19809, 49135, 39632,
        47790, 44793, 37938, 60903, 76448, 69664, 28120, 46325, 49835, 44303, 17349, 5494,
        0, 3939, 52359, 32315, 20856, 40154, 23458, 14791, 466, 3797, 51496, 29377,
        24484, 73594, 4640, 32296, 13011, 25923, 19581, 96288, 58917, 9478, 1789, 59565,
        67859, 92839, 38274, 41797, 33451, 50954, 86430, 111927, 24056, 36905, 27364, 33326,
        23398, 40061, 57732, 58502, 79773, 61355, 31672, 43586, 8917, 0, 0, 32918,
        42522, 66017, 47431, 61267, 80630, 98112, 13277, 51897, 27475, 42877, 47190, 58102,
        65626, 69448, 45679, 39042, 65317, 78125, 51007, 66529, 44734, 51145, 53623, 114186,
        109372, 114573, 60343, 124357,
    ],
    [
        148, 10244, 7714, 1671, 27322, 67808, 35992, 21464, 23429, 25378, 7319, 76,
        10187, 23625, 15342, 68489, 33508, 62158, 9838, 27689, 25238, 33592, 21846, 29805,
        25832, 43108, 1395, 12060, 13021, 22676, 15410, 27788, 27855, 38074, 7705, 24716,
        19597, 33054, 10993, 26412, 32777, 44116, 4973, 13025, 14474, 18787, 46182, 49072,
        44302, 59660, 2093, 33459, 40832, 45890, 34293, 56249, 49308, 66682, 19134, 401,
        10692, 5695, 1656, 30602, 44898, 43620, 22124, 37806, 32190, 48785, 12434, 54832,
        59427, 67576, 819, 22507, 0, 16186, 20601, 64315, 74845, 7000, 38405, 67975,
        27069, 61844, 32399, 15750, 22508, 38128, 61553, 86453, 38992, 60096, 36365, 65263,
        40811, 74803, 86385, 117985, 10164, 26625, 24852, 28791, 32663, 29986, 44033, 40228,
        54432, 67931, 13759, 33354, 33599, 40719, 33382, 58297, 52533, 73227, 41226, 65163,
        68052, 69364, 47839, 90972, 70303, 107803, 46274, 74949, 20694, 61683, 66633, 123324,
        117640, 129619, 100803, 167239,
    ],
]

# =============================================================================
# 2. GEOMETRY OF 4x4 TILES, BOUNDARY POSET C_12, AND D2_xy SYMMETRY
# =============================================================================

# Clockwise perimeter of the 4x4 tile {0,1,2,3}^2 (12 vertices).
PERIM = [
    (0, 0), (1, 0), (2, 0), (3, 0),
    (3, 1), (3, 2), (3, 3),
    (2, 3), (1, 3), (0, 3),
    (0, 2), (0, 1),
]
PERIM_IDX = {v: i for i, v in enumerate(PERIM)}
PERIM_SITES = [x * 4 + y for (x, y) in PERIM]
D2_OPS = ("id", "fx", "fy", "r180")


def canon_part(arr):
    """Canonical labelling of a partial partition (0 = closed, 1,2,... by first occurrence)."""
    cmap = {}
    nxt = 1
    out = []
    for c in arr:
        if c == 0:
            out.append(0)
        else:
            v = cmap.get(c)
            if v is None:
                v = nxt
                nxt += 1
                cmap[c] = v
            out.append(v)
    return tuple(out)


def build_C12():
    """Enumerate all 33,474 boundary connectivity partitions of the 12-cycle."""
    def set_partitions(n):
        if n == 0:
            return [()]
        if n == 1:
            return [(1,)]
        res = []
        for p in set_partitions(n - 1):
            m = max(p)
            for c in range(1, m + 2):
                res.append(p + (c,))
        return res

    part_cache = [set_partitions(k) for k in range(7)]
    states = set()
    for mask in range(1 << 12):
        if mask == 0:
            states.add((0,) * 12)
            continue
        if mask == (1 << 12) - 1:
            states.add((1,) * 12)
            continue
        start0 = 0
        while (mask >> start0) & 1:
            start0 += 1
        runs = []
        i = (start0 + 1) % 12
        while i != start0:
            if (mask >> i) & 1:
                run = [i]
                j = (i + 1) % 12
                while j != start0 and ((mask >> j) & 1):
                    run.append(j)
                    j = (j + 1) % 12
                runs.append(run)
                i = j
            else:
                i = (i + 1) % 12
        for sp in part_cache[len(runs)]:
            arr = [0] * 12
            for run, lbl in zip(runs, sp):
                for v in run:
                    arr[v] = lbl
            states.add(canon_part(arr))
    states = sorted(states)
    assert len(states) == 33474
    st_to_idx = {s: i for i, s in enumerate(states)}
    return states, st_to_idx


def d2_perim_perms():
    def tr(x, y, op):
        if op == "id":
            return (x, y)
        if op == "fx":
            return (3 - x, y)
        if op == "fy":
            return (x, 3 - y)
        if op == "r180":
            return (3 - x, 3 - y)
        raise ValueError(op)
    return [[PERIM_IDX[tr(x, y, op)] for (x, y) in PERIM] for op in D2_OPS]


def dominates_direct(p_lo, p_hi):
    """Directly verify p_lo < p_hi in the boundary partition poset C_12."""
    if p_lo == p_hi:
        return False
    for i in range(12):
        if p_lo[i] != 0 and p_hi[i] == 0:
            return False
    for i in range(12):
        ci = p_lo[i]
        if ci == 0:
            continue
        hi_i = p_hi[i]
        for j in range(i + 1, 12):
            if p_lo[j] == ci and p_hi[j] != hi_i:
                return False
    return True


def build_d2_orbits_and_hasse(states, st_to_idx):
    """Build D2_xy action on C_12, orbit quotient, orbit Hasse DAG, and explicit unquotiented witnesses."""
    perms = d2_perim_perms()
    n_st = len(states)
    sym_action = [[0] * n_st for _ in range(4)]
    for hi, pm in enumerate(perms):
        row = sym_action[hi]
        for i, st in enumerate(states):
            row[i] = st_to_idx[canon_part([st[pm[k]] for k in range(12)])]

    orb_id = [0] * n_st
    rep_to_orb = {}
    orb_reps = []
    for i in range(n_st):
        rep_idx = min(sym_action[hi][i] for hi in range(4))
        oid = rep_to_orb.get(rep_idx)
        if oid is None:
            oid = len(orb_reps)
            rep_to_orb[rep_idx] = oid
            orb_reps.append(rep_idx)
        orb_id[i] = oid

    witness = {}
    for u_oid, u_idx in enumerate(orb_reps):
        st = states[u_idx]
        # Covering move 1: open one closed perimeter site (merging adjacent blocks if any).
        for i in range(12):
            if st[i] == 0:
                arr = list(st)
                left = arr[(i - 1) % 12]
                right = arr[(i + 1) % 12]
                if left == 0 and right == 0:
                    arr[i] = 99
                elif left == 0:
                    arr[i] = right
                elif right == 0:
                    arr[i] = left
                else:
                    keep = left if left < right else right
                    drop = right if left < right else left
                    if keep != drop:
                        for j in range(12):
                            if arr[j] == drop:
                                arr[j] = keep
                    arr[i] = keep
                v_idx = st_to_idx[canon_part(arr)]
                v_oid = orb_id[v_idx]
                if u_oid != v_oid and (u_oid, v_oid) not in witness:
                    witness[(u_oid, v_oid)] = (u_idx, v_idx)
        # Covering move 2: merge two distinct blocks.
        mx = max(st)
        for a in range(1, mx + 1):
            for b in range(a + 1, mx + 1):
                arr = [a if c == b else c for c in st]
                v_idx = st_to_idx[canon_part(arr)]
                v_oid = orb_id[v_idx]
                if u_oid != v_oid and (u_oid, v_oid) not in witness:
                    witness[(u_oid, v_oid)] = (u_idx, v_idx)

    orb_edges = sorted(witness.keys())
    return orb_id, len(orb_reps), orb_edges, witness, sym_action


def build_half_tile_geometry():
    """Enumerate 136 f_y-orbits on {0,1}^(2x4) and the four (H/V)_(out/in) tile-to-half maps."""
    def fy8(m):
        out = 0
        for hx in range(2):
            for hy in range(4):
                if (m >> (hx * 4 + hy)) & 1:
                    out |= 1 << (hx * 4 + (3 - hy))
        return out

    h_orb_id = [0] * 256
    rep_map = {}
    h_orb_sizes = []
    for m in range(256):
        rep = m if m < fy8(m) else fy8(m)
        oid = rep_map.get(rep)
        if oid is None:
            oid = len(h_orb_sizes)
            rep_map[rep] = oid
            h_orb_sizes.append(0)
        h_orb_id[m] = oid
        h_orb_sizes[oid] += 1
    assert len(h_orb_sizes) == 136

    placements = {}
    for mode in ("H_out", "H_in", "V_out", "V_in"):
        idx1 = [0] * 65536
        idx2 = [0] * 65536
        bits1 = []
        bits2 = []
        for hx in range(2):
            for hy in range(4):
                if mode == "H_out":
                    b1, b2 = hx * 4 + hy, (3 - hx) * 4 + hy
                elif mode == "H_in":
                    b1, b2 = (1 - hx) * 4 + hy, (2 + hx) * 4 + hy
                elif mode == "V_out":
                    b1, b2 = hy * 4 + hx, hy * 4 + (3 - hx)
                else:  # V_in
                    b1, b2 = hy * 4 + (1 - hx), hy * 4 + (2 + hx)
                bits1.append(b1)
                bits2.append(b2)
        for m in range(65536):
            m1 = 0
            m2 = 0
            for k in range(8):
                if (m >> bits1[k]) & 1:
                    m1 |= 1 << k
                if (m >> bits2[k]) & 1:
                    m2 |= 1 << k
            idx1[m] = h_orb_id[m1]
            idx2[m] = h_orb_id[m2]
        placements[mode] = (idx1, idx2)
    return h_orb_sizes, placements


def tile_state_map(st_to_idx, faces):
    """Map every 16-bit tile configuration to its boundary partition index in C_12."""
    adj_bits = [0] * 16
    for x in range(4):
        for y in range(4):
            u = x * 4 + y
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                nx, ny = x + dx, y + dy
                if 0 <= nx < 4 and 0 <= ny < 4:
                    adj_bits[u] |= 1 << (nx * 4 + ny)
    for fx, fy in faces:
        a = fx * 4 + fy
        b = (fx + 1) * 4 + (fy + 1)
        c = (fx + 1) * 4 + fy
        d = fx * 4 + (fy + 1)
        adj_bits[a] |= 1 << b
        adj_bits[b] |= 1 << a
        adj_bits[c] |= 1 << d
        adj_bits[d] |= 1 << c

    perim_bits = [1 << s for s in PERIM_SITES]
    state_map = [0] * 65536
    for mask in range(65536):
        if mask == 0:
            state_map[0] = 0
            continue
        labels = [0] * 12
        visited = 0
        cid = 0
        for pi in range(12):
            pb = perim_bits[pi]
            if (mask & pb) and not (visited & pb):
                cid += 1
                comp = pb
                frontier = pb
                while frontier:
                    nxt = 0
                    f = frontier
                    while f:
                        lsb = f & -f
                        f ^= lsb
                        nxt |= adj_bits[lsb.bit_length() - 1]
                    nxt &= mask & ~comp
                    comp |= nxt
                    frontier = nxt
                visited |= comp
                for pj in range(pi, 12):
                    if comp & perim_bits[pj]:
                        labels[pj] = cid
        state_map[mask] = st_to_idx[tuple(labels)]
    return state_map


# =============================================================================
# 3. EXACT BIG-INTEGER DISTRIBUTIONS, DINIC MAX-FLOW, AND UNQUOTIENTED LIFT
# =============================================================================

def exact_iid_full(num, den, state_map, n_st):
    """Exact integer numerators over den^16 for i.i.d. Bernoulli(num/den) on 4x4 tile."""
    assert 0 <= num <= den and den > 0
    q_pow = [num ** k for k in range(17)]
    r_pow = [(den - num) ** k for k in range(17)]
    w_pc = [q_pow[k] * r_pow[16 - k] for k in range(17)]
    res = [0] * n_st
    for mask in range(65536):
        res[state_map[mask]] += w_pc[mask.bit_count()]
    total_den = den ** 16
    assert sum(res) == total_den
    return res, total_den


def exact_half_full(w, idx1, idx2, state_map, n_st, S):
    """Exact integer numerators over S^2 for independent half-tile product law."""
    res = [0] * n_st
    for mask in range(65536):
        res[state_map[mask]] += w[idx1[mask]] * w[idx2[mask]]
    total_den = S * S
    assert sum(res) == total_den
    return res, total_den


def assert_d2_invariant_and_collapse(num_full, sym_action, orb_id, n_orb):
    """Verify exact D2_xy-invariance on all 33,474 states and collapse to orbit totals."""
    n_st = len(num_full)
    for hi in range(1, 4):
        act = sym_action[hi]
        for x in range(n_st):
            assert num_full[act[x]] == num_full[x], f"Not D2_xy-invariant at state {x}"
    num_orb = [0] * n_orb
    for x in range(n_st):
        num_orb[orb_id[x]] += num_full[x]
    return num_orb


def exact_bigint_dinic(n_nodes, edges, num_lo, num_hi):
    """100% exact pure-Python big-integer Dinic max-flow on the orbit Hasse DAG."""
    S_node = n_nodes
    T_node = n_nodes + 1
    adj = [[] for _ in range(n_nodes + 2)]

    def add_edge(u, v, cap):
        adj[u].append([v, cap, len(adj[v])])
        adj[v].append([u, 0, len(adj[u]) - 1])

    tot_src = 0
    tot_snk = 0
    for x in range(n_nodes):
        d = num_lo[x] - num_hi[x]
        if d > 0:
            add_edge(S_node, x, d)
            tot_src += d
        elif d < 0:
            add_edge(x, T_node, -d)
            tot_snk += -d
    assert tot_src == tot_snk
    if tot_src == 0:
        return []

    inf_cap = tot_src
    orig_edges = []
    for u, v in edges:
        idx_e = len(adj[u])
        add_edge(u, v, inf_cap)
        orig_edges.append((u, v, idx_e))

    sys.setrecursionlimit(max(25000, n_nodes + 1000))
    flow = 0
    while True:
        level = [-1] * (n_nodes + 2)
        level[S_node] = 0
        q = deque([S_node])
        while q:
            u = q.popleft()
            lu = level[u] + 1
            for v, cap, _ in adj[u]:
                if cap > 0 and level[v] == -1:
                    level[v] = lu
                    q.append(v)
        if level[T_node] == -1:
            break
        it = [0] * (n_nodes + 2)

        def dfs(u, pushed):
            if u == T_node or pushed == 0:
                return pushed
            edges_u = adj[u]
            n_eu = len(edges_u)
            while it[u] < n_eu:
                e = edges_u[it[u]]
                v = e[0]
                if e[1] > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, pushed if pushed < e[1] else e[1])
                    if tr > 0:
                        e[1] -= tr
                        adj[v][e[2]][1] += tr
                        return tr
                it[u] += 1
            return 0

        while True:
            pushed = dfs(S_node, inf_cap)
            if pushed == 0:
                break
            flow += pushed

    assert flow == tot_src, f"Exact max-flow deficit: {tot_src - flow} / {tot_src}"
    sparse_flow = []
    for u, v, idx_e in orig_edges:
        used = inf_cap - adj[u][idx_e][1]
        if used > 0:
            sparse_flow.append((u, v, used))
    return sparse_flow


def verify_lifted_unquotiented(states, witness, sym_action, sparse_flow, num_lo_full, num_hi_full):
    """
    Lift orbit flow to the FULL UNQUOTIENTED 33,474-element poset C_12 (scaled by |D2_xy| = 4),
    checking u < v and f > 0 on every lifted edge and EXACT big-integer conservation at every state.
    """
    n_st = len(states)
    net = [0] * n_st
    lifted_edges = 0
    for u_oid, v_oid, f in sparse_flow:
        assert f > 0
        u0, v0 = witness[(u_oid, v_oid)]
        for hi in range(4):
            hu = sym_action[hi][u0]
            hv = sym_action[hi][v0]
            assert dominates_direct(states[hu], states[hv]), (
                f"Invalid poset order on lifted edge: {states[hu]} vs {states[hv]}"
            )
            net[hu] += f
            net[hv] -= f
            lifted_edges += 1
    for x in range(n_st):
        expected = 4 * (num_lo_full[x] - num_hi_full[x])
        assert net[x] == expected, f"Conservation mismatch at state {x}: {net[x]} != {expected}"
    return lifted_edges


# =============================================================================
# 4. MAIN END-TO-END VERIFICATION
# =============================================================================

def main():
    q0 = Fraction(Q0_NUM, Q0_DEN)
    p_upper = Fraction(P_NUM, P_DEN)
    assert q0 > Fraction(1, 2), "Starting probability q0 must strictly exceed p_c(L(Z^2)) = 1/2"
    assert Fraction(UPPER_BOUND_STR) == p_upper
    assert Fraction(LOWER_BOUND_STR) < p_upper

    M = len(SHIFTS)
    K = M - 1
    assert len(REMOVED_FACES) == M and len(W_FIELDS) == K

    # Step 1: Verify half-tile orbit weights are valid exact probability distributions.
    h_orb_sizes, placements = build_half_tile_geometry()
    for w in W_FIELDS:
        assert len(w) == 136
        assert all(isinstance(v, int) and v >= 0 for v in w)
        assert sum(h_orb_sizes[o] * w[o] for o in range(136)) == HALF_DEN

    # Step 2: Verify schedule removes strictly internal faces and empties all 8 black faces mod 4.
    rem = {(x, y) for x in range(4) for y in range(4) if (x + y) % 2 == 0}
    assert len(rem) == 8
    step_specs = []
    for k in range(M):
        sx, sy = SHIFTS[k]
        f_before = sorted(
            (lx, ly) for lx in range(3) for ly in range(3)
            if ((sx + lx) % 4, (sy + ly) % 4) in rem
        )
        for gx, gy in REMOVED_FACES[k]:
            lx, ly = (gx - sx) % 4, (gy - sy) % 4
            assert 0 <= lx <= 2 and 0 <= ly <= 2, f"Face {(gx, gy)} not strictly inside tile at {(sx, sy)}"
            assert (gx, gy) in rem, f"Face {(gx, gy)} not present before step {k}"
            rem.remove((gx, gy))
        f_after = sorted(
            (lx, ly) for lx in range(3) for ly in range(3)
            if ((sx + lx) % 4, (sy + ly) % 4) in rem
        )
        axis_out = None
        if k < M - 1:
            nx, ny = SHIFTS[k + 1]
            dx, dy = (nx - sx) % 4, (ny - sy) % 4
            if dx == 2 and dy == 0:
                axis_out = "H"
            elif dx == 0 and dy == 2:
                axis_out = "V"
            else:
                raise AssertionError(f"Non-half-tile shift {(sx, sy)} -> {(nx, ny)}")
        step_specs.append((tuple(f_before), tuple(f_after), axis_out))
    assert len(rem) == 0, f"Unremoved black faces remain: {rem}"

    # Step 3: Build full 33,474-state poset C_12, D2_xy orbits, Hasse DAG, and tile maps.
    states, st_to_idx = build_C12()
    n_st = len(states)
    orb_id, n_orb, orb_edges, witness, sym_action = build_d2_orbits_and_hasse(states, st_to_idx)
    print(
        f"Poset C_12 built: {n_st} states, {n_orb} D2_xy orbits, {len(orb_edges)} orbit Hasse edges.",
        file=sys.stderr,
    )

    map_cache = {}
    for fb, fa, _ in step_specs:
        for fkey in (fb, fa):
            if fkey not in map_cache:
                map_cache[fkey] = tile_state_map(st_to_idx, fkey)

    # Step 4: Compute exact big-integer distributions on all 33,474 states for every step.
    full_lo = [None] * M
    full_hi = [None] * M
    full_lo[0] = exact_iid_full(Q0_NUM, Q0_DEN, map_cache[step_specs[0][0]], n_st)
    full_hi[M - 1] = exact_iid_full(P_NUM, P_DEN, map_cache[step_specs[M - 1][1]], n_st)
    for j in range(K):
        ax = step_specs[j][2]
        i1_o, i2_o = placements[ax + "_out"]
        i1_i, i2_i = placements[ax + "_in"]
        full_hi[j] = exact_half_full(W_FIELDS[j], i1_o, i2_o, map_cache[step_specs[j][1]], n_st, HALF_DEN)
        full_lo[j + 1] = exact_half_full(W_FIELDS[j], i1_i, i2_i, map_cache[step_specs[j + 1][0]], n_st, HALF_DEN)

    # Step 5: Exact big-integer Dinic + explicit unquotiented 33,474-state lifting per step.
    for k in range(M):
        nlo_full, dlo = full_lo[k]
        nhi_full, dhi = full_hi[k]
        nlo_orb = assert_d2_invariant_and_collapse(nlo_full, sym_action, orb_id, n_orb)
        nhi_orb = assert_d2_invariant_and_collapse(nhi_full, sym_action, orb_id, n_orb)
        g = math.gcd(dlo, dhi)
        mlo = dhi // g
        mhi = dlo // g
        sparse_flow = exact_bigint_dinic(
            n_orb, orb_edges,
            [x * mlo for x in nlo_orb],
            [x * mhi for x in nhi_orb],
        )
        lifted_edges = verify_lifted_unquotiented(
            states, witness, sym_action, sparse_flow,
            [x * mlo for x in nlo_full],
            [x * mhi for x in nhi_full],
        )
        print(
            f"Step {k} (shift={SHIFTS[k]}, faces {len(step_specs[k][0])}->{len(step_specs[k][1])}): "
            f"EXACT big-integer flow verified on all {n_st} unquotiented states ({lifted_edges} lifted edges).",
            file=sys.stderr,
        )

    print(
        f"ALL {M} STEPS CERTIFIED IN EXACT ARITHMETIC: p_c^site(Z^2) <= {UPPER_BOUND_STR} ({p_upper}).",
        file=sys.stderr,
    )
    print(json.dumps({"interval": [LOWER_BOUND_STR, UPPER_BOUND_STR]}))


if __name__ == "__main__":
    main()
