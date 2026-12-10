"""Exact integer certification of a homogeneous mono-monostatic convex polyhedron with 115 faces.
P = {x : (B_NUM[i] / B_DEN) . x <= 1}.  Python standard library only, integer arithmetic only."""
from math import gcd
import json
import sys

B_DEN = 1000000
BOUND_IDX = (80, 112, 2, 13)
B_NUM = [
    (-202600, -108886, -973189),
    (-486511, 234061, -622131),
    (-564747, 392574, -406353),
    (-323644, 606434, 333594),
    (-298507, 20537, 459910),
    (-17404, 526462, 538557),
    (665473, 219060, 102564),
    (-383773, -117716, 336286),
    (-152097, -335956, 434632),
    (-44501, -626397, 250738),
    (-237675, -487831, 226128),
    (-359865, -311996, -243298),
    (-304434, -377185, -112359),
    (-351315, -306823, 223331),
    (-291321, 603288, 364607),
    (-540524, 330286, -500212),
    (-512430, 580261, 45291),
    (-490533, 590555, 94536),
    (-174855, -462372, -76701),
    (-466671, 598218, 140962),
    (652177, 39118, 320159),
    (-441080, 603499, 184764),
    (-414050, 606552, 226051),
    (52471, -636096, 243739),
    (-355205, 607888, 300353),
    (-139758, -505784, 4857),
    (-562416, 530419, -121215),
    (423557, -527330, 191034),
    (633549, 58385, 355771),
    (702534, -32800, 162897),
    (-386045, 607299, 265096),
    (-258312, 598555, 393459),
    (682500, 2467, 243897),
    (-224745, 592305, 420207),
    (693871, -15258, 203829),
    (-87061, 553494, 506850),
    (690488, 141467, 106047),
    (-200873, -430234, -132687),
    (-416153, -169564, 235747),
    (370499, -558506, 202117),
    (458052, -502061, 184334),
    (313023, -586404, 209865),
    (-156417, 575543, 467513),
    (51638, 494450, 563146),
    (-401737, -282351, 104227),
    (537007, 132021, 483100),
    (668544, 20508, 282793),
    (-190746, 584615, 444874),
    (589576, 96604, 422347),
    (-88561, -399044, -298129),
    (-121827, 565153, 488159),
    (612674, 77717, 389789),
    (-37460, -397536, -309324),
    (564312, 114623, 453507),
    (-52217, 540592, 523631),
    (515078, 160659, 499664),
    (490807, -474613, 177731),
    (-516469, 8667, 118637),
    (550588, -413673, 164980),
    (-24832, -317633, -483023),
    (521694, -445106, 171266),
    (577378, -380451, 158910),
    (699173, -109053, 125401),
    (-429642, -251244, -184190),
    (-454569, -236192, -74588),
    (676766, -192286, 133047),
    (689266, -151126, 129000),
    (601969, -345577, 153094),
    (-173420, 66274, 539064),
    (-485929, -129697, 131403),
    (624275, -309188, 147566),
    (118961, 457123, 581385),
    (661733, -232421, 137511),
    (-505818, -49860, 136681),
    (85590, 476484, 573003),
    (255552, 380518, 587171),
    (288810, 359978, 583369),
    (440050, 242455, 541375),
    (151529, 436231, 588475),
    (221533, 400092, 589303),
    (382974, 292416, 562556),
    (-134128, -411117, -244905),
    (412149, 267915, 552664),
    (17259, 511092, 551699),
    (644218, -271424, 142361),
    (352623, 315931, 571006),
    (321202, 338453, 577961),
    (466575, 216069, 528739),
    (259851, -605281, 220672),
    (491616, 188783, 514819),
    (502277, 31896, 522580),
    (453669, -69666, 549808),
    (245816, -248949, 591830),
    (704116, 71226, 111069),
    (-532040, 567033, -6940),
    (203946, -620550, 229056),
    (-457396, -196533, 104173),
    (-571947, 505961, -184081),
    (-548970, 550482, -62405),
    (-576607, 476142, -251600),
    (145661, -631857, 234763),
    (706431, -66163, 122280),
    (709723, 6392, 117156),
    (-575032, 439317, -324929),
    (377203, -169485, 570695),
    (-501606, -118946, -90044),
    (-469871, 70468, 245193),
    (-353429, -60939, 390800),
    (-345077, -362044, 4208),
    (-387145, -234623, 229926),
    (186858, 418726, 589699),
    (-435494, -249989, 34269),
    (62221, -317967, -430443),
    (-387689, -311717, 55126),
    (-310551, -403792, 75705),
]
SIMPLICES = [
    (2, 6, 15),
    (0, 6, 36),
    (6, 99, 103),
    (2, 6, 103),
    (57, 99, 103),
    (0, 23, 52),
    (23, 52, 100),
    (0, 52, 100),
    (0, 41, 59),
    (0, 59, 100),
    (0, 27, 40),
    (0, 41, 112),
    (0, 27, 112),
    (0, 93, 102),
    (0, 36, 93),
    (0, 23, 49),
    (9, 23, 49),
    (0, 9, 49),
    (0, 1, 63),
    (0, 1, 6),
    (1, 6, 15),
    (0, 11, 63),
    (2, 15, 105),
    (1, 15, 105),
    (1, 63, 105),
    (2, 103, 105),
    (57, 103, 105),
    (59, 95, 100),
    (0, 56, 60),
    (0, 40, 56),
    (39, 41, 112),
    (27, 39, 112),
    (27, 40, 104),
    (27, 39, 104),
    (40, 56, 104),
    (56, 60, 104),
    (0, 62, 66),
    (6, 97, 99),
    (6, 26, 97),
    (57, 97, 99),
    (26, 57, 97),
    (6, 16, 94),
    (6, 22, 24),
    (6, 21, 22),
    (6, 16, 17),
    (6, 43, 83),
    (43, 68, 83),
    (6, 35, 54),
    (35, 54, 68),
    (3, 6, 24),
    (6, 31, 33),
    (3, 4, 24),
    (4, 33, 68),
    (4, 31, 33),
    (7, 106, 107),
    (21, 22, 106),
    (16, 17, 106),
    (4, 106, 107),
    (16, 94, 106),
    (57, 94, 106),
    (10, 111, 113),
    (9, 10, 12),
    (9, 11, 12),
    (10, 11, 12),
    (11, 63, 108),
    (63, 64, 105),
    (64, 111, 113),
    (64, 69, 105),
    (63, 64, 108),
    (10, 64, 113),
    (7, 10, 13),
    (64, 96, 111),
    (64, 69, 96),
    (10, 13, 96),
    (13, 69, 96),
    (41, 59, 88),
    (59, 88, 95),
    (43, 68, 74),
    (6, 43, 74),
    (6, 74, 79),
    (39, 41, 92),
    (39, 92, 104),
    (41, 88, 92),
    (88, 92, 95),
    (92, 95, 100),
    (23, 92, 100),
    (9, 23, 92),
    (68, 78, 92),
    (58, 60, 104),
    (0, 58, 60),
    (29, 101, 102),
    (29, 62, 101),
    (0, 101, 102),
    (0, 62, 101),
    (32, 65, 66),
    (0, 65, 72),
    (0, 65, 66),
    (32, 34, 66),
    (29, 34, 102),
    (29, 34, 62),
    (34, 62, 66),
    (34, 93, 102),
    (32, 34, 93),
    (6, 26, 98),
    (6, 94, 98),
    (26, 57, 98),
    (57, 94, 98),
    (6, 19, 21),
    (6, 17, 19),
    (19, 21, 106),
    (17, 19, 106),
    (5, 6, 54),
    (5, 6, 83),
    (5, 54, 68),
    (5, 68, 83),
    (6, 42, 50),
    (6, 35, 50),
    (42, 50, 68),
    (35, 50, 68),
    (6, 14, 31),
    (3, 6, 14),
    (4, 14, 31),
    (3, 4, 14),
    (6, 42, 47),
    (6, 33, 47),
    (42, 47, 68),
    (33, 47, 68),
    (57, 73, 106),
    (57, 73, 105),
    (69, 73, 105),
    (7, 69, 73),
    (7, 73, 106),
    (4, 24, 30),
    (4, 30, 106),
    (22, 24, 30),
    (22, 30, 106),
    (0, 9, 81),
    (0, 11, 37),
    (0, 18, 37),
    (11, 18, 37),
    (9, 11, 25),
    (11, 18, 25),
    (9, 25, 81),
    (0, 18, 25),
    (0, 25, 81),
    (10, 11, 114),
    (11, 108, 114),
    (10, 64, 114),
    (64, 108, 114),
    (7, 38, 69),
    (10, 44, 111),
    (44, 96, 111),
    (10, 44, 96),
    (68, 71, 78),
    (68, 71, 74),
    (71, 74, 79),
    (8, 9, 92),
    (8, 9, 10),
    (4, 8, 107),
    (7, 8, 107),
    (7, 8, 10),
    (4, 8, 68),
    (8, 68, 92),
    (79, 92, 110),
    (78, 92, 110),
    (71, 79, 110),
    (71, 78, 110),
    (58, 61, 104),
    (61, 67, 91),
    (61, 91, 104),
    (0, 61, 67),
    (0, 58, 61),
    (6, 48, 51),
    (67, 70, 91),
    (0, 67, 70),
    (6, 20, 36),
    (13, 69, 109),
    (38, 69, 109),
    (7, 13, 109),
    (7, 38, 109),
    (48, 51, 90),
    (48, 53, 90),
    (32, 46, 65),
    (46, 65, 72),
    (20, 36, 46),
    (32, 46, 93),
    (36, 46, 93),
    (70, 84, 91),
    (20, 84, 91),
    (0, 72, 84),
    (0, 70, 84),
    (46, 72, 84),
    (20, 46, 84),
    (6, 28, 51),
    (6, 20, 28),
    (20, 28, 91),
    (28, 51, 90),
    (28, 90, 91),
    (76, 92, 104),
    (85, 91, 104),
    (80, 85, 91),
    (6, 80, 85),
    (45, 53, 55),
    (45, 55, 90),
    (45, 53, 90),
    (80, 82, 91),
    (6, 80, 82),
    (75, 79, 92),
    (75, 76, 92),
    (6, 75, 79),
    (6, 75, 76),
    (76, 86, 104),
    (85, 86, 104),
    (6, 76, 86),
    (6, 85, 86),
    (55, 89, 90),
    (87, 89, 90),
    (6, 87, 89),
    (53, 55, 89),
    (6, 48, 89),
    (48, 53, 89),
    (77, 90, 91),
    (77, 82, 91),
    (77, 87, 90),
    (6, 77, 87),
    (6, 77, 82),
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
