"""Exact integer certification of a homogeneous mono-monostatic convex polyhedron with 114 faces.
P = {x : (B_NUM[i] / B_DEN) . x <= 1}.  Python standard library only, integer arithmetic only."""
from math import gcd
import json
import sys

B_DEN = 10000000
BOUND_IDX = (76, 106, 2, 12)
B_NUM = [
    (-2194401, -932523, -9711593),
    (-4839241, 2603034, -6111376),
    (-5528942, 4158273, -3979235),
    (-2902833, 6159495, 3441765),
    (-2836781, 473585, 4677738),
    (-127201, 5369598, 5279266),
    (6780521, 1855722, 1001733),
    (-3962246, -1193723, 3138712),
    (-1697097, -3377147, 4274794),
    (-638153, -6247094, 2450639),
    (-2534664, -4666964, 2270412),
    (-3403656, -3526733, -858155),
    (-3591032, -2997730, 2151037),
    (-5319849, 3545395, -4910234),
    (-4882256, 5988470, 555523),
    (-4648944, 6081242, 1050778),
    (-2150498, -4379043, -926616),
    (-4396237, 6146808, 1517305),
    (6608173, 579920, 2987846),
    (-4126893, 6187581, 1956460),
    (-3843607, 6205314, 2369510),
    (344025, -6380126, 2367307),
    (-3230030, 6189897, 3111417),
    (-1536535, -5137432, 353549),
    (-5430603, 5511441, -1123623),
    (4147823, -5369400, 1792416),
    (6437592, 790647, 3324240),
    (7061259, -210903, 1504570),
    (-3550882, 6199502, 2759250),
    (6882972, 176430, 2268607),
    (-2228818, 6047888, 4032194),
    (6984773, -18319, 1890577),
    (-833054, 5647405, 4947286),
    (7006835, 1012748, 1031549),
    (-2366354, -4106585, -1335759),
    (-4222646, -1681740, 2217838),
    (3604537, -5675120, 1909331),
    (4506009, -5116245, 1721931),
    (3012074, -5947174, 1992891),
    (-1536024, 5875187, 4532680),
    (573147, 5044251, 5533128),
    (-4035235, -2797489, 979208),
    (5540306, 1595042, 4540462),
    (6756923, 374802, 2635642),
    (-1884176, 5968797, 4293380),
    (6031222, 1208029, 3956441),
    (-1061804, -3929176, -2990381),
    (-1185361, 5767821, 4750520),
    (6245190, 1001381, 3646737),
    (-542316, -3929955, -3111849),
    (5796090, 1407077, 4254121),
    (-480010, 5514518, 5123380),
    (5265029, 1775107, 4813117),
    (4846037, -4839969, 1653050),
    (-5195617, 174283, 1008751),
    (5466613, -4223069, 1521815),
    (-402124, -3118352, -4845484),
    (5166636, -4541812, 1586205),
    (5744859, -3885077, 1460285),
    (7026622, -1006402, 1142085),
    (-4491247, -2414903, -882262),
    (6800748, -1888007, 1207827),
    (6928078, -1452245, 1172097),
    (6016780, -3505470, 1400519),
    (-1565496, 772305, 5418466),
    (-4878320, -1296233, 1164316),
    (6252551, -3122746, 1345616),
    (1257832, 4670436, 5715931),
    (6645304, -2312490, 1248899),
    (-5089957, -450958, 1218663),
    (918179, 4863629, 5632830),
    (2642538, 3911941, 5757610),
    (2979909, 3712648, 5711122),
    (4512248, 2578257, 5243749),
    (1588924, 4461850, 5785847),
    (2297959, 4104018, 5785268),
    (3935713, 3063153, 5471954),
    (-1516178, -4003743, -2536210),
    (4230867, 2826171, 5363997),
    (224247, 5212834, 5415595),
    (6462348, -2724532, 1294949),
    (3627924, 3289342, 5566726),
    (3308841, 3505473, 5646980),
    (4778787, 2319573, 5111948),
    (2464996, -6127218, 2109198),
    (5029570, 2050709, 4969054),
    (4805854, 11520, 5394733),
    (4424397, -911814, 5547191),
    (2472893, -2610580, 5879672),
    (-5092973, 5865467, 29723),
    (1890115, -6268398, 2200782),
    (-4587437, -1955875, 923862),
    (-5542080, 5272648, -1756201),
    (-5277560, 5708035, -528979),
    (-5605859, 4979756, -2434331),
    (1290775, -6367082, 2264902),
    (7095638, -551728, 1118183),
    (-5608702, 4617696, -3168460),
    (3807849, -1835908, 5662178),
    (-4984583, -1182747, -1014213),
    (-4672469, 757969, 2490293),
    (-3387576, -272676, 4069278),
    (-3526160, -3522218, 213558),
    (-3941974, -2302207, 2183806),
    (1947022, 4288646, 5793703),
    (-4341519, -2509034, 255217),
    (488417, -3141364, -4337115),
    (-3871589, -3109945, 515194),
    (-4084280, -2764854, -2184756),
    (-1879103, -4716293, -379900),
    (-2568740, 6111771, 3748502),
    (7108620, 258230, 1081000),
    (5079237, 903806, 5149299),
    (-3766829, -780930, 3542408),
]
SIMPLICES = [
    (2, 6, 97),
    (2, 6, 13),
    (0, 1, 6),
    (1, 6, 13),
    (29, 33, 111),
    (0, 33, 111),
    (0, 6, 33),
    (1, 13, 99),
    (2, 13, 99),
    (2, 97, 99),
    (0, 21, 49),
    (21, 49, 95),
    (0, 49, 95),
    (0, 38, 56),
    (0, 56, 95),
    (0, 25, 37),
    (0, 38, 106),
    (0, 25, 106),
    (0, 21, 46),
    (9, 21, 46),
    (0, 9, 46),
    (0, 1, 108),
    (1, 99, 108),
    (54, 97, 99),
    (56, 90, 95),
    (0, 53, 57),
    (0, 37, 53),
    (36, 38, 106),
    (25, 36, 106),
    (25, 37, 98),
    (25, 36, 98),
    (37, 53, 98),
    (53, 57, 98),
    (0, 59, 62),
    (6, 94, 97),
    (6, 92, 94),
    (54, 94, 97),
    (54, 92, 94),
    (6, 24, 93),
    (6, 24, 92),
    (24, 54, 93),
    (24, 54, 92),
    (6, 14, 15),
    (6, 89, 93),
    (6, 14, 89),
    (54, 89, 93),
    (5, 6, 79),
    (6, 39, 44),
    (4, 39, 44),
    (6, 19, 20),
    (3, 6, 110),
    (3, 4, 110),
    (60, 99, 108),
    (60, 65, 99),
    (9, 10, 11),
    (9, 11, 108),
    (10, 11, 108),
    (38, 56, 84),
    (56, 84, 90),
    (6, 40, 79),
    (6, 40, 70),
    (36, 38, 88),
    (36, 88, 98),
    (38, 84, 88),
    (84, 88, 90),
    (88, 90, 95),
    (21, 88, 95),
    (9, 21, 88),
    (58, 63, 98),
    (0, 58, 63),
    (6, 18, 33),
    (63, 87, 98),
    (27, 96, 111),
    (27, 59, 96),
    (0, 96, 111),
    (0, 59, 96),
    (29, 61, 62),
    (0, 61, 68),
    (0, 61, 62),
    (29, 31, 62),
    (31, 59, 62),
    (27, 31, 59),
    (29, 31, 111),
    (27, 31, 111),
    (6, 17, 19),
    (6, 15, 17),
    (14, 89, 100),
    (54, 89, 100),
    (14, 15, 100),
    (15, 17, 100),
    (17, 19, 100),
    (100, 101, 113),
    (19, 20, 100),
    (4, 100, 101),
    (6, 32, 51),
    (5, 6, 51),
    (6, 32, 47),
    (6, 39, 47),
    (3, 6, 22),
    (6, 20, 22),
    (3, 4, 22),
    (6, 30, 44),
    (6, 30, 110),
    (4, 30, 44),
    (4, 30, 110),
    (7, 100, 113),
    (60, 91, 105),
    (60, 65, 91),
    (10, 105, 107),
    (60, 105, 107),
    (10, 60, 107),
    (10, 102, 108),
    (10, 60, 102),
    (60, 102, 108),
    (0, 9, 77),
    (0, 34, 108),
    (0, 16, 34),
    (16, 34, 108),
    (9, 23, 108),
    (9, 23, 77),
    (0, 23, 77),
    (64, 67, 70),
    (40, 64, 70),
    (40, 64, 79),
    (64, 67, 74),
    (64, 74, 88),
    (5, 64, 79),
    (5, 51, 64),
    (32, 51, 64),
    (32, 47, 64),
    (4, 39, 64),
    (39, 47, 64),
    (8, 9, 88),
    (8, 9, 10),
    (4, 8, 101),
    (8, 101, 113),
    (4, 8, 64),
    (8, 64, 88),
    (7, 8, 113),
    (7, 8, 10),
    (55, 57, 98),
    (55, 58, 98),
    (0, 55, 57),
    (0, 55, 58),
    (29, 43, 61),
    (43, 61, 68),
    (29, 33, 43),
    (18, 33, 43),
    (43, 68, 87),
    (18, 43, 87),
    (63, 66, 87),
    (0, 63, 66),
    (54, 69, 100),
    (54, 69, 99),
    (65, 69, 99),
    (7, 65, 69),
    (7, 69, 100),
    (4, 28, 100),
    (4, 22, 28),
    (20, 28, 100),
    (20, 22, 28),
    (7, 10, 12),
    (10, 12, 91),
    (12, 65, 91),
    (10, 41, 105),
    (41, 91, 105),
    (10, 41, 91),
    (16, 108, 109),
    (23, 108, 109),
    (0, 16, 109),
    (0, 23, 109),
    (6, 45, 50),
    (6, 45, 48),
    (68, 80, 87),
    (66, 80, 87),
    (0, 68, 80),
    (0, 66, 80),
    (45, 50, 112),
    (7, 35, 65),
    (6, 18, 26),
    (6, 26, 48),
    (52, 85, 112),
    (45, 48, 86),
    (45, 86, 112),
    (26, 48, 86),
    (18, 86, 87),
    (18, 26, 86),
    (82, 86, 87),
    (6, 70, 75),
    (6, 71, 75),
    (67, 70, 75),
    (71, 75, 88),
    (72, 82, 87),
    (72, 87, 98),
    (6, 72, 82),
    (6, 71, 72),
    (72, 88, 98),
    (71, 72, 88),
    (7, 12, 103),
    (7, 35, 103),
    (12, 65, 103),
    (35, 65, 103),
    (83, 85, 112),
    (73, 83, 112),
    (6, 73, 83),
    (6, 50, 83),
    (42, 50, 112),
    (42, 52, 112),
    (42, 52, 85),
    (42, 83, 85),
    (42, 50, 83),
    (81, 82, 86),
    (76, 81, 86),
    (6, 81, 82),
    (6, 76, 81),
    (76, 78, 86),
    (6, 73, 78),
    (6, 76, 78),
    (73, 78, 112),
    (78, 86, 112),
    (67, 74, 104),
    (67, 75, 104),
    (74, 88, 104),
    (75, 88, 104),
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
