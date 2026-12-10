"""Exact integer certification of a homogeneous mono-monostatic convex polyhedron with 113 faces.
P = {x : (B_NUM[i] / B_DEN) . x <= 1}.  Python standard library only, integer arithmetic only."""
from math import gcd
import json
import sys

B_DEN = 10000000
BOUND_IDX = (74, 98, 2, 12)
B_NUM = [
    (-2323411, -1058920, -9668529),
    (-4835366, 2624272, -6082524),
    (-5445547, 4232255, -3988867),
    (-2355470, 6288269, 3578721),
    (-2715716, 534242, 4725930),
    (389568, 5319713, 5291010),
    (6831091, 1661332, 898061),
    (-3919867, -1278559, 3105274),
    (-1810042, -3198998, 4349429),
    (-844999, -6151260, 2582368),
    (-2750399, -4450779, 2258237),
    (-3503835, -3431611, -782949),
    (-3765833, -2661363, 2206582),
    (-5274287, 3584976, -4909454),
    (-4427412, 6254249, 916267),
    (-4169804, 6325485, 1371054),
    (-2287381, -4328833, -798918),
    (-3897213, 6371104, 1799805),
    (6631809, 400114, 2935325),
    (-3612011, 6392972, 2203797),
    (-3316204, 6392728, 2584010),
    (138340, -6323561, 2493720),
    (-2686737, 6339174, 3271248),
    (-1637883, -5169948, 708451),
    (-5084408, 5857457, -620499),
    (4000815, -5443096, 1860300),
    (6468802, 616254, 3274158),
    (7052208, -409231, 1445390),
    (-3012469, 6371040, 2941977),
    (6890738, -13498, 2212148),
    (-1678880, 6135406, 4128413),
    (6984245, -212774, 1832632),
    (-298628, 5646738, 4980946),
    (7032216, 810091, 942964),
    (-2497212, -4055624, -1222610),
    (3442687, -5733296, 1989773),
    (4370158, -5198844, 1780657),
    (2836944, -5987250, 2084724),
    (-990612, 5919874, 4594585),
    (1064476, 4939519, 5530360),
    (-4210649, -2546937, 873984),
    (5597088, 1444918, 4502506),
    (6772742, 189863, 2580956),
    (-1335651, 6035157, 4371666),
    (6076347, 1045307, 3911974),
    (-1233152, -3946902, -2890807),
    (-644653, 5790212, 4797555),
    (6283590, 832662, 3599362),
    (-710945, -3968585, -3019308),
    (5847366, 1250553, 4212809),
    (46484, 5489839, 5145228),
    (5326784, 1631959, 4778506),
    (-5059677, 556253, 1470250),
    (5054516, -4637852, 1625822),
    (-557103, -3197101, -4777814),
    (4721863, -4930033, 1702333),
    (5366763, -4323575, 1551609),
    (6990880, -1201373, 1095255),
    (6575379, -2480216, 1231776),
    (6879988, -1639135, 1135207),
    (5655868, -3990292, 1480360),
    (-1361803, 787102, 5475364),
    (5922332, -3637855, 1412316),
    (6383078, -2881276, 1287597),
    (-4973609, -169500, 1654608),
    (1393349, 4728831, 5625995),
    (2722315, 3869170, 5738638),
    (3059426, 3658468, 5692869),
    (4585800, 2468403, 5218367),
    (2377307, 4071314, 5766018),
    (4013133, 2975427, 5451196),
    (4306697, 2727406, 5341130),
    (729367, 5136347, 5419068),
    (6165076, -3267684, 1347917),
    (3706384, 3212673, 5547532),
    (3387943, 3439955, 5628670),
    (4849247, 2198550, 5083769),
    (2280433, -6148339, 2210757),
    (5096072, 1918527, 4937827),
    (4822959, -202321, 5346937),
    (4407625, -1159601, 5478460),
    (2463546, -2676064, 5858390),
    (-4667809, 6154717, 434095),
    (1697581, -6269214, 2310981),
    (-4706173, -1645448, 1037287),
    (-5248039, 5654311, -1197434),
    (-4888113, 6023719, -77401),
    (-5461976, 5098012, -2473884),
    (1091955, -6346521, 2382607),
    (7073115, -753718, 1061418),
    (-5492418, 4716760, -3192346),
    (3653796, -2033156, 5651552),
    (-5159322, -779940, -661843),
    (-4444136, 1102586, 2726187),
    (-3338734, -153532, 4118368),
    (-3644622, -3380477, 256952),
    (-4157926, -1703712, 2323972),
    (2024215, 4262205, 5776817),
    (342048, -3235211, -4279907),
    (-4148939, -2683751, -2134441),
    (-2021707, -4668827, -229976),
    (-2019178, 6220029, 3864273),
    (7110828, 53213, 1006968),
    (5122625, 723911, 5111691),
    (-3761941, -630818, 3591196),
    (-4811750, -1105153, 1476353),
    (-1856459, -3722901, -3009174),
    (6741241, -2065798, 1180850),
    (-4502417, -2346098, -781581),
    (-4435352, -2334383, 170259),
    (1714047, 4503475, 5707495),
    (-5376584, 5404661, -1812939),
    (-3745765, -3212060, 1229844),
]
SIMPLICES = [
    (0, 1, 6),
    (1, 6, 13),
    (0, 33, 102),
    (0, 6, 33),
    (2, 6, 90),
    (2, 6, 13),
    (0, 1, 99),
    (0, 54, 88),
    (0, 37, 54),
    (0, 53, 56),
    (0, 25, 36),
    (0, 89, 102),
    (8, 94, 104),
    (4, 8, 94),
    (8, 9, 10),
    (0, 9, 106),
    (95, 99, 108),
    (10, 95, 108),
    (10, 95, 99),
    (54, 83, 88),
    (0, 36, 55),
    (0, 53, 55),
    (0, 25, 98),
    (25, 35, 98),
    (0, 37, 98),
    (35, 37, 98),
    (5, 6, 72),
    (6, 39, 72),
    (0, 57, 89),
    (0, 56, 60),
    (0, 63, 73),
    (6, 87, 90),
    (6, 87, 111),
    (6, 24, 85),
    (6, 85, 111),
    (6, 14, 82),
    (6, 24, 86),
    (6, 82, 86),
    (5, 6, 50),
    (6, 30, 43),
    (4, 30, 43),
    (6, 20, 22),
    (3, 6, 22),
    (3, 4, 22),
    (7, 8, 104),
    (7, 8, 10),
    (7, 64, 104),
    (7, 64, 105),
    (10, 11, 99),
    (9, 11, 99),
    (9, 10, 11),
    (37, 54, 77),
    (54, 77, 83),
    (36, 55, 91),
    (25, 36, 91),
    (25, 35, 91),
    (53, 55, 91),
    (53, 56, 91),
    (39, 61, 72),
    (5, 61, 72),
    (4, 8, 61),
    (5, 50, 61),
    (4, 43, 61),
    (31, 57, 59),
    (0, 59, 107),
    (0, 57, 59),
    (27, 31, 57),
    (27, 57, 89),
    (27, 31, 102),
    (27, 89, 102),
    (0, 58, 107),
    (0, 58, 63),
    (6, 15, 17),
    (6, 14, 15),
    (6, 32, 46),
    (6, 32, 50),
    (32, 46, 61),
    (32, 50, 61),
    (6, 38, 46),
    (6, 38, 43),
    (38, 46, 61),
    (38, 43, 61),
    (6, 17, 19),
    (6, 19, 20),
    (4, 22, 28),
    (20, 22, 28),
    (6, 30, 101),
    (3, 6, 101),
    (4, 30, 101),
    (3, 4, 101),
    (7, 10, 12),
    (10, 12, 84),
    (12, 84, 105),
    (10, 108, 112),
    (10, 84, 112),
    (87, 90, 92),
    (2, 90, 92),
    (84, 92, 108),
    (84, 92, 105),
    (64, 92, 105),
    (2, 13, 92),
    (1, 13, 92),
    (1, 92, 99),
    (92, 99, 108),
    (52, 85, 111),
    (52, 87, 111),
    (24, 52, 85),
    (52, 87, 92),
    (52, 64, 92),
    (24, 52, 86),
    (52, 82, 86),
    (0, 48, 88),
    (21, 48, 88),
    (0, 21, 48),
    (0, 9, 45),
    (0, 21, 45),
    (9, 21, 45),
    (9, 23, 106),
    (9, 23, 99),
    (0, 34, 99),
    (0, 16, 34),
    (16, 34, 99),
    (56, 60, 80),
    (56, 80, 91),
    (63, 73, 80),
    (35, 37, 81),
    (35, 81, 91),
    (37, 77, 81),
    (77, 81, 83),
    (81, 83, 88),
    (21, 81, 88),
    (9, 21, 81),
    (8, 9, 81),
    (8, 61, 81),
    (7, 96, 105),
    (12, 96, 105),
    (7, 12, 96),
    (84, 108, 109),
    (108, 109, 112),
    (14, 82, 93),
    (52, 82, 93),
    (14, 15, 93),
    (15, 17, 93),
    (17, 19, 93),
    (93, 94, 104),
    (19, 20, 93),
    (64, 93, 104),
    (52, 64, 93),
    (4, 93, 94),
    (4, 28, 93),
    (20, 28, 93),
    (23, 100, 106),
    (0, 100, 106),
    (0, 16, 100),
    (16, 99, 100),
    (23, 99, 100),
    (6, 49, 76),
    (62, 73, 80),
    (60, 62, 80),
    (0, 62, 73),
    (0, 60, 62),
    (18, 63, 80),
    (6, 18, 33),
    (40, 84, 112),
    (40, 84, 109),
    (40, 109, 112),
    (42, 58, 63),
    (18, 42, 63),
    (42, 58, 107),
    (18, 33, 42),
    (6, 44, 49),
    (44, 49, 103),
    (6, 39, 65),
    (39, 61, 65),
    (29, 42, 107),
    (29, 31, 59),
    (29, 59, 107),
    (29, 33, 42),
    (29, 31, 102),
    (29, 33, 102),
    (44, 79, 103),
    (18, 79, 80),
    (61, 81, 97),
    (76, 78, 103),
    (51, 78, 103),
    (41, 49, 103),
    (41, 51, 103),
    (41, 51, 78),
    (41, 49, 76),
    (41, 76, 78),
    (75, 80, 91),
    (75, 79, 80),
    (74, 75, 79),
    (6, 74, 75),
    (68, 76, 103),
    (6, 68, 76),
    (18, 26, 79),
    (6, 18, 26),
    (61, 65, 110),
    (61, 97, 110),
    (65, 66, 110),
    (67, 75, 91),
    (67, 81, 91),
    (66, 67, 81),
    (6, 67, 75),
    (6, 65, 67),
    (65, 66, 67),
    (70, 74, 79),
    (6, 70, 74),
    (44, 47, 79),
    (26, 47, 79),
    (6, 44, 47),
    (6, 26, 47),
    (66, 69, 110),
    (69, 97, 110),
    (66, 69, 81),
    (69, 81, 97),
    (70, 71, 79),
    (71, 79, 103),
    (68, 71, 103),
    (6, 68, 71),
    (6, 70, 71),
]


def _check(cond, msg):
    if not cond:
        raise ValueError(msg)


def _dot3(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def _cross3(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def _det3(a, b, c):
    return _dot3(a, _cross3(b, c))


def _solve3_int_rhs(b0, b1, b2, den):
    """Exact solution of b_r . x = den (r = 0, 1, 2) as reduced integers (X, Y, Z, W), W > 0."""
    D = _det3(b0, b1, b2)
    _check(D != 0, "Singular 3x3 vertex system")
    c01 = _cross3(b0, b1)
    c12 = _cross3(b1, b2)
    c20 = _cross3(b2, b0)
    X = den * (c12[0] + c20[0] + c01[0])
    Y = den * (c12[1] + c20[1] + c01[1])
    Z = den * (c12[2] + c20[2] + c01[2])
    W = D
    if W < 0:
        X, Y, Z, W = -X, -Y, -Z, -W
    g = gcd(gcd(abs(X), abs(Y)), gcd(abs(Z), W))
    return (X // g, Y // g, Z // g, W // g)


def verify_mono_monostatic_exact(B_NUM, B_DEN, BOUND_IDX, SIMPLICES, verbose=False, exhaustive=False):
    F = len(B_NUM)
    _check(F >= 4 and B_DEN > 0, "Invalid F or B_DEN")
    _check(len(BOUND_IDX) == 4 and len(set(BOUND_IDX)) == 4, "Invalid BOUND_IDX")
    for idx in BOUND_IDX:
        _check(0 <= idx < F, "BOUND_IDX out of range")
    for row in B_NUM:
        _check(len(row) == 3, "Plane row is not a triple")
        for x in row:
            _check(type(x) is int, "Non-integer plane coefficient")
    _check(type(B_DEN) is int, "Non-integer B_DEN")

    # 1. Compactness: 0 is interior (0 < 1 on every plane) and b0 + l1 b1 + l2 b2 + l3 b3 = 0 with
    #    l1, l2, l3 > 0 and b1, b2, b3 independent, so the four half-spaces alone are bounded.
    b0, b1, b2, b3 = [B_NUM[i] for i in BOUND_IDX]
    D_b = _det3(b1, b2, b3)
    _check(D_b != 0, "Boundedness certificate planes do not span R^3")
    neg_b0 = (-b0[0], -b0[1], -b0[2])
    n1 = _det3(neg_b0, b2, b3)
    n2 = _det3(b1, neg_b0, b3)
    n3 = _det3(b1, b2, neg_b0)
    if D_b < 0:
        D_b, n1, n2, n3 = -D_b, -n1, -n2, -n3
    _check(n1 > 0 and n2 > 0 and n3 > 0, "Positive linear dependence failed")
    for q in range(3):
        _check(D_b * b0[q] + n1 * b1[q] + n2 * b2[q] + n3 * b3[q] == 0, "Dependence identity failed")

    # 2. Every listed triple is a simple vertex of P: three planes tight, all others strict.
    V = len(SIMPLICES)
    _check(V >= 4, "Too few vertices")
    verts = []
    seen_triples = set()
    pair_to_verts = {}
    face_to_verts = [[] for _ in range(F)]
    for k, triple in enumerate(SIMPLICES):
        _check(len(triple) == 3, "Non-triple simplex entry")
        i0, i1, i2 = sorted(triple)
        _check(0 <= i0 < i1 < i2 < F, "Plane index out of range")
        key = (i0, i1, i2)
        _check(key not in seen_triples, "Duplicate vertex triple %r" % (key,))
        seen_triples.add(key)
        X, Y, Z, W = _solve3_int_rhs(B_NUM[i0], B_NUM[i1], B_NUM[i2], B_DEN)
        rhs = B_DEN * W
        for j in range(F):
            bj = B_NUM[j]
            lhs = bj[0] * X + bj[1] * Y + bj[2] * Z
            if j == i0 or j == i1 or j == i2:
                _check(lhs == rhs, "Vertex %d failed exact incidence on face %d" % (k, j))
            else:
                _check(lhs < rhs, "Vertex %d violated strict inequality on face %d" % (k, j))
        verts.append((X, Y, Z, W))
        for ia, ib in ((i0, i1), (i1, i2), (i0, i2)):
            pair_to_verts.setdefault((ia, ib), []).append(k)
        face_to_verts[i0].append(k)
        face_to_verts[i1].append(k)
        face_to_verts[i2].append(k)

    #    Each plane pair met at a vertex carries exactly two listed vertices: the two ends of that
    #    edge of P.  So every neighbour of a listed vertex is listed; the graph of P is connected,
    #    hence the list is the full vertex set (Balinski).
    edges = []
    v_adj = [[] for _ in range(V)]
    for (fa, fb), ks in pair_to_verts.items():
        _check(len(ks) == 2, "Plane pair %r does not have exactly 2 vertices" % ((fa, fb),))
        k1, k2 = ks[0], ks[1]
        _check(k1 != k2, "Self-loop edge")
        edges.append((k1, k2, fa, fb))
        v_adj[k1].append(k2)
        v_adj[k2].append(k1)
    E = len(edges)
    _check(2 * E == 3 * V, "1-skeleton not 3-regular")
    _check(V - E + F == 2, "Euler formula failed: V=%d, E=%d, F=%d" % (V, E, F))
    visited = [False] * V
    stack = [0]
    visited[0] = True
    cnt = 0
    while stack:
        cur = stack.pop()
        cnt += 1
        for nb in v_adj[cur]:
            if not visited[nb]:
                visited[nb] = True
                stack.append(nb)
    _check(cnt == V, "1-skeleton disconnected: %d != %d" % (cnt, V))
    for i in range(F):
        _check(len(face_to_verts[i]) >= 3, "Face %d has fewer than 3 vertices" % i)

    # 3. Outward convex face cycles, closed oriented surface, exact volume and centroid.
    #    v_k = X_k / W_k.  PI = product of all W_k.  With fan triangles (a, b, c) of each face:
    #      6 vol  = sum det(X_a, X_b, X_c) / (W_a W_b W_c)                          = S6 / PI
    #      24 M   = sum det(...) (X_a W_b W_c + X_b W_a W_c + X_c W_a W_b) / (W_a W_b W_c)^2 = T / PI^2
    #      G = M / vol = T / (4 S6 PI)
    face_adj = [{} for _ in range(F)]
    face_nb = [[] for _ in range(F)]
    for k1, k2, fa, fb in edges:
        face_adj[fa].setdefault(k1, []).append(k2)
        face_adj[fa].setdefault(k2, []).append(k1)
        face_adj[fb].setdefault(k1, []).append(k2)
        face_adj[fb].setdefault(k2, []).append(k1)
        face_nb[fa].append(fb)
        face_nb[fb].append(fa)
    PI = 1
    for X, Y, Z, W in verts:
        _check(W > 0, "Non-positive vertex denominator")
        PI *= W
    PI2 = PI * PI
    dir_edge_owner = {}
    S6 = 0
    T0 = 0
    T1 = 0
    T2 = 0
    for i in range(F):
        f_verts = face_to_verts[i]
        adj_i = face_adj[i]
        for k in f_verts:
            _check(len(adj_i[k]) == 2, "Face %d vertex %d degree != 2" % (i, k))
        cycle = [f_verts[0], adj_i[f_verts[0]][0]]
        while True:
            _check(len(cycle) <= len(f_verts), "Face %d boundary is not a single cycle" % i)
            prev_v, cur_v = cycle[-2], cycle[-1]
            nbs = adj_i[cur_v]
            nxt = nbs[0] if nbs[1] == prev_v else nbs[1]
            if nxt == cycle[0]:
                break
            cycle.append(nxt)
        _check(len(cycle) == len(f_verts), "Face %d cycle incomplete" % i)
        bi = B_NUM[i]
        Xa = verts[cycle[0]]
        Wa = Xa[3]

        def _turn(kb, kc):
            # sign of ((v_b - v_a) x (v_c - v_a)) . b_i ; all denominators are positive
            Xb = verts[kb]
            Xc = verts[kc]
            eb = (Wa * Xb[0] - Xb[3] * Xa[0], Wa * Xb[1] - Xb[3] * Xa[1], Wa * Xb[2] - Xb[3] * Xa[2])
            ec = (Wa * Xc[0] - Xc[3] * Xa[0], Wa * Xc[1] - Xc[3] * Xa[1], Wa * Xc[2] - Xc[3] * Xa[2])
            return _dot3(_cross3(eb, ec), bi)

        sgn = _turn(cycle[1], cycle[2])
        _check(sgn != 0, "Collinear vertices on face %d" % i)
        if sgn < 0:
            cycle.reverse()
            Xa = verts[cycle[0]]
            Wa = Xa[3]
        m = len(cycle)
        for t in range(m):
            de = (cycle[t], cycle[(t + 1) % m])
            _check(de not in dir_edge_owner, "Duplicate directed edge %r" % (de,))
            dir_edge_owner[de] = i
        for t in range(1, m - 1):
            Xb = verts[cycle[t]]
            Xc = verts[cycle[t + 1]]
            _check(_turn(cycle[t], cycle[t + 1]) > 0, "Non-convex turn on face %d" % i)
            d = _det3(Xa, Xb, Xc)
            _check(d > 0, "Non-positive tetrahedron volume on face %d" % i)
            Wb = Xb[3]
            Wc = Xc[3]
            wabc = Wa * Wb * Wc
            S6 += d * (PI // wabc)
            c2 = d * (PI2 // (wabc * wabc))
            wbc = Wb * Wc
            wac = Wa * Wc
            wab = Wa * Wb
            T0 += c2 * (Xa[0] * wbc + Xb[0] * wac + Xc[0] * wab)
            T1 += c2 * (Xa[1] * wbc + Xb[1] * wac + Xc[1] * wab)
            T2 += c2 * (Xa[2] * wbc + Xb[2] * wac + Xc[2] * wab)
    _check(len(dir_edge_owner) == 2 * E, "Directed edge count mismatch")
    for (u, w), fi in dir_edge_owner.items():
        _check((w, u) in dir_edge_owner and dir_edge_owner[(w, u)] != fi, "Open or non-manifold edge")
    _check(S6 > 0, "Non-positive total volume")
    GW = 4 * S6 * PI
    g = gcd(gcd(GW, abs(T0)), gcd(abs(T1), abs(T2)))
    GW //= g
    GX = T0 // g
    GY = T1 // g
    GZ = T2 // g
    GV = (GX, GY, GZ)

    # 4. Centred quantities.
    #    Face i about G: a_i = GW b_i / Dn_i,  Dn_i = B_DEN GW - b_i . GV > 0  (G strictly inside).
    #    Vertex k about G: u_k = P_k / (GW W_k),  P_k = GW X_k - W_k GV.
    Dn = []
    Bsq = []
    for i in range(F):
        bi = B_NUM[i]
        Di = B_DEN * GW - _dot3(bi, GV)
        _check(Di > 0, "Centroid G not strictly inside face %d" % i)
        Dn.append(Di)
        Bsq.append(_dot3(bi, bi))
        _check(Bsq[-1] > 0, "Zero face normal %d" % i)
    Pv = []
    for X, Y, Z, W in verts:
        p = (GW * X - W * GX, GW * Y - W * GY, GW * Z - W * GZ)
        _check(p[0] != 0 or p[1] != 0 or p[2] != 0, "Vertex coincides with centroid G")
        Pv.append(p)

    def face_sign(i, j):
        # sign of a_i . (a_j - a_i):  > 0 means the foot of G on plane i violates half-space j
        return Dn[i] * _dot3(B_NUM[i], B_NUM[j]) - Dn[j] * Bsq[i]

    def vert_sign(k, l):
        # sign of u_k . (u_l - u_k) = sign of (v_k - G) . (v_l - v_k)
        Xk = verts[k]
        Xl = verts[l]
        Wk = Xk[3]
        Wl = Xl[3]
        return _dot3(Pv[k], (Wk * Xl[0] - Wl * Xk[0], Wk * Xl[1] - Wl * Xk[1], Wk * Xl[2] - Wl * Xk[2]))

    # 5a. Faces.  Face i is a (possibly degenerate) equilibrium iff no j has sign > 0.
    stable_faces = []
    for i in range(F):
        has_pos = False
        if not exhaustive:
            for j in face_nb[i]:
                if face_sign(i, j) > 0:
                    has_pos = True
                    break
        if not has_pos:
            has_zero = False
            for j in range(F):
                if j == i:
                    continue
                s = face_sign(i, j)
                if s > 0:
                    has_pos = True
                    if not exhaustive:
                        break
                elif s == 0:
                    has_zero = True
            if not has_pos:
                _check(not has_zero, "Degenerate boundary equilibrium on face %d" % i)
                stable_faces.append(i)

    # 5b. Vertices.  Vertex k is a (possibly degenerate) equilibrium iff no l has sign > 0.
    unstable_verts = []
    for k in range(V):
        has_pos = False
        if not exhaustive:
            for l in v_adj[k]:
                if vert_sign(k, l) > 0:
                    has_pos = True
                    break
        if not has_pos:
            has_zero = False
            for l in range(V):
                if l == k:
                    continue
                s = vert_sign(k, l)
                if s > 0:
                    has_pos = True
                    if not exhaustive:
                        break
                elif s == 0:
                    has_zero = True
            if not has_pos:
                _check(not has_zero, "Degenerate boundary equilibrium on vertex %d" % k)
                unstable_verts.append(k)

    # 5c. Edges.  Edge (k1, k2) between faces (fa, fb) is no equilibrium, not even a degenerate
    #     one, iff at least one of the four signs is strictly positive.
    saddle_edges = 0
    for k1, k2, fa, fb in edges:
        if vert_sign(k1, k2) > 0 or vert_sign(k2, k1) > 0 or face_sign(fa, fb) > 0 or face_sign(fb, fa) > 0:
            continue
        saddle_edges += 1

    _check(len(stable_faces) == 1, "Expected S=1, got S=%d" % len(stable_faces))
    _check(saddle_edges == 0, "Expected H=0, got H=%d" % saddle_edges)
    _check(len(unstable_verts) == 1, "Expected U=1, got U=%d" % len(unstable_verts))
    if verbose:
        print(
            "[EXACT PURE-INT VERIFY] F=%d, V=%d, E=%d (V-E+F=%d) | S=1 (face %d), H=0, U=1 (vertex %d) | PASS"
            % (F, V, E, V - E + F, stable_faces[0], unstable_verts[0]),
            file=sys.stderr,
            flush=True,
        )
    return {
        "F": F, "V": V, "E": E,
        "S": 1, "H": 0, "U": 1,
        "stable_face": stable_faces[0],
        "unstable_vertex": unstable_verts[0],
    }


if __name__ == "__main__":
    info = verify_mono_monostatic_exact(B_NUM, B_DEN, BOUND_IDX, SIMPLICES, verbose=True)
    print(json.dumps({"interval": ["6", str(info["F"])]}))
