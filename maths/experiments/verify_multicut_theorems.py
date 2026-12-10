#!/usr/bin/env python3
"""
Exact verification of Multi-Cut Theorems 1, 2, 3 and SubCommRank benchmarks.
All algebraic identities and Hankel/automaton decompositions are checked over Q (exact).
"""

import itertools
import numpy as np
from fractions import Fraction


def compute_crossings_and_b(w, A_set):
    """
    For word w (tuple of ints) and cut (A, B) with A = A_set:
      cross(w) = # of adjacent transitions between A and B
      b(w)     = # of B -> A transitions
    """
    cross = 0
    b = 0
    for i in range(len(w) - 1):
        inA1 = w[i] in A_set
        inA2 = w[i + 1] in A_set
        if inA1 != inA2:
            cross += 1
            if (not inA1) and inA2:
                b += 1
    return cross, b


def build_transition_graph(word_coeffs, n):
    """Build adjacency set of G(f_tilde): edge {u, v} iff u,v adjacent in some word in supp."""
    edges = set()
    for w, c in word_coeffs.items():
        if c == 0:
            continue
        for i in range(len(w) - 1):
            u, v = w[i], w[i + 1]
            if u != v:
                edges.add((min(u, v), max(u, v)))
    return edges


def exact_hankel_rank(word_coeffs):
    """Exact rank of H_red(f_tilde) over Q."""
    prefixes, suffixes = set(), set()
    for w, c in word_coeffs.items():
        if c == 0:
            continue
        for i in range(len(w) + 1):
            prefixes.add(w[:i])
            suffixes.add(w[i:])
    prefixes = sorted(prefixes)
    suffixes = sorted(suffixes)
    p_idx = {p: i for i, p in enumerate(prefixes)}
    s_idx = {s: i for i, s in enumerate(suffixes)}
    R_rows, C_cols = len(prefixes), len(suffixes)
    mat = [[Fraction(0) for _ in range(C_cols)] for _ in range(R_rows)]
    for w, c in word_coeffs.items():
        if c == 0:
            continue
        for i in range(len(w) + 1):
            mat[p_idx[w[:i]]][s_idx[w[i:]]] += c
    rank = 0
    for col in range(C_cols):
        pivot = None
        for row in range(rank, R_rows):
            if mat[row][col] != 0:
                pivot = row
                break
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        piv = mat[rank][col]
        for row in range(rank + 1, R_rows):
            if mat[row][col] != 0:
                fac = mat[row][col] / piv
                for c2 in range(col, C_cols):
                    mat[row][c2] -= fac * mat[rank][c2]
        rank += 1
    return rank


def exact_comm_rank_from_lift(word_coeffs, n, A_set):
    """Exact rank over Q of Fourier matrix M_{A,B}(pi_ab(f_tilde)) (= rank(Comm_{A,B}(f)))."""
    A_list = sorted(A_set)
    B_list = [i for i in range(n) if i not in A_set]
    a_pos = {v: i for i, v in enumerate(A_list)}
    b_pos = {v: i for i, v in enumerate(B_list)}
    mat = [[Fraction(0) for _ in range(1 << len(B_list))] for _ in range(1 << len(A_list))]
    for w, c in word_coeffs.items():
        if c == 0:
            continue
        sA, sB = 0, 0
        for v in w:
            if v in a_pos:
                sA ^= (1 << a_pos[v])
            else:
                sB ^= (1 << b_pos[v])
        mat[sA][sB] += c
    # Exact rank over Q
    rows, cols = len(mat), len(mat[0])
    rank = 0
    for col in range(cols):
        pivot = None
        for row in range(rank, rows):
            if mat[row][col] != 0:
                pivot = row
                break
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        piv = mat[rank][col]
        for row in range(rank + 1, rows):
            if mat[row][col] != 0:
                fac = mat[row][col] / piv
                for c2 in range(col, cols):
                    mat[row][c2] -= fac * mat[rank][c2]
        rank += 1
    return rank


def verify_theorem_1_separator():
    """
    Construct a multilinear lift on n=6 whose transition graph G(f_tilde) has a
    1-vertex separator S = {2} separating A_0 = {0, 1} and B_0 = {3, 4, 5},
    while having high alternation on the standard cut L_3 = {0, 1, 2}.
    Verify:
      - cross_{A_0 U S, B_0}(w) <= 2k = 2 for all w in supp
      - equality cross = 2 occurs ONLY for words starting & ending in B_0^+
      - exact rank(Comm_{A_0 U S, B_0}(f)) <= R^{2k} + 2 * sum_{j=1}^{2k-1} R^j
    """
    print("=== VERIFYING THEOREM 1 (SEPARATOR / TREEWIDTH STABILITY) ===")
    n = 6
    A0 = {0, 1}
    S = {2}
    B0 = {3, 4, 5}
    A = A0 | S

    # Build a rich lift whose words never transition directly between A0 and B0
    # (every crossing goes through S = {2}), with read-multiplicity 1 (k = 1).
    # Include B0^+ -> 2 -> B0^+ (2 crossings!), A0^+ -> 2 -> B0^+, B0^+ -> 2 -> A0^+, etc.
    words = {
        (3, 2, 4): Fraction(3),
        (4, 2, 5): Fraction(-2),
        (3, 5, 2, 4): Fraction(5),
        (5, 2, 3, 4): Fraction(7),
        (0, 1, 2, 3, 4): Fraction(2),
        (1, 0, 2, 5): Fraction(-3),
        (3, 4, 2, 0, 1): Fraction(4),
        (5, 3, 2, 1): Fraction(1),
        (0, 2, 1): Fraction(6),
        (3, 4, 5): Fraction(-1),
    }
    edges = build_transition_graph(words, n)
    # Check separator property: no edge between A0 and B0
    bad_edges = [(u, v) for (u, v) in edges if (u in A0 and v in B0) or (u in B0 and v in A0)]
    assert len(bad_edges) == 0, f"Separator violated: {bad_edges}"

    k = max(sum(1 for v in w if v in S) for w in words)
    assert k == 1
    max_cross = 0
    for w in words:
        cr, _ = compute_crossings_and_b(w, A)
        max_cross = max(max_cross, cr)
        assert cr <= 2 * k, f"cross={cr} > 2k={2*k} on {w}"
        if cr == 2 * k:
            assert (w[0] in B0) and (w[-1] in B0), f"2k crossing word {w} does not start/end in B0!"

    R = exact_hankel_rank(words)
    comm_rk = exact_comm_rank_from_lift(words, n, A)
    bound = (R ** (2 * k)) + 2 * sum(R ** j for j in range(1, 2 * k))
    print(f"  n={n}, |S|={len(S)}, k=r_S={k}, max_cross={max_cross} (<= 2k={2*k})")
    print(f"  EXACT R(f_tilde) = {R}, EXACT rank(Comm_{{A,B}}(f)) = {comm_rk}, Thm1 bound = {bound}")
    assert comm_rk <= bound
    print("  [PASS] Theorem 1 separator bound & 2k-crossing endpoint condition verified over Q!")


def dfa_U_i_accepts(w, cuts, i, b):
    """
    Membership in U_i = W_i \\ union_{q < i} W_q,
    where W_q = {w : b_{A_q, B_q}(w) <= b}.
    """
    _, bi = compute_crossings_and_b(w, cuts[i])
    if bi > b:
        return False
    for q in range(i):
        _, bq = compute_crossings_and_b(w, cuts[q])
        if bq <= b:
            return False
    return True


def verify_theorem_3_multicut_dfa():
    """
    Verify Theorem 3 (M-Cut Hadamard-Automaton Decomposition) over Q:
      - Take M=3 cuts on n=6 and a lift f_tilde = f_1 + f_2 + f_3 where each f_i has
        b_{A_i, B_i} <= b (b=0 and b=1), while on ANY single cut f_tilde has high b!
      - Decompose f_tilde = sum_{i=1}^M f_tilde|_{U_i}.
      - Verify:
        (1) exact word-by-word sum == f_tilde
        (2) R_i <= R * (2b+2) * (2b+3)^{i-1}
        (3) rank(Comm_{A_i, B_i}(pi_ab(f_tilde|_{U_i}))) <= sum_{j=0}^b R_i^{2j+1}
    """
    print("\n=== VERIFYING THEOREM 3 (M-CUT HADAMARD-AUTOMATON DECOMPOSITION) ===")
    n = 6
    cuts = [{0, 1, 2}, {0, 3, 4}, {1, 3, 5}]
    for b in [0, 1]:
        # Build a lift supported in union_{i=0..2} W_i(b) with words that exceed b on other cuts
        if b == 0:
            words = {
                (0, 1, 2, 3, 4, 5): Fraction(2),   # in W_0 (b_0=0), fails W_1 (3->4? no 2->3->4->5: 3 in A1, 2 in B1 -> b_1=1), fails W_2
                (0, 2, 4, 5): Fraction(-3),        # in W_0
                (0, 3, 4, 1, 2, 5): Fraction(5),   # in W_1 (b_1=0), fails W_0 (4->1 is B0->A0, b_0=1)
                (3, 4, 2, 5): Fraction(7),         # in W_1
                (1, 3, 5, 0, 2, 4): Fraction(-4),  # in W_2 (b_2=0), fails W_0 and W_1
                (1, 5, 0, 4): Fraction(11),        # in W_2
            }
        else:
            words = {
                (0, 3, 1, 4, 5): Fraction(2),      # b_0 = 1
                (0, 1, 2, 3, 4, 5): Fraction(-3),  # b_0 = 0
                (0, 1, 3, 4, 2, 5): Fraction(5),   # b_1 = 1
                (1, 0, 3, 5, 2, 4): Fraction(-7),  # b_2 = 1
                (3, 0, 1, 4, 2, 5): Fraction(4),   # b_1 = 1
                (5, 2, 1, 3, 0, 4): Fraction(9),   # b_2 = 1
            }

        # Verify every word is in union W_i
        for w in words:
            assert any(compute_crossings_and_b(w, c)[1] <= b for c in cuts), f"Word {w} not in union!"

        R = exact_hankel_rank(words)
        parts = []
        reconstructed = {}
        for i in range(len(cuts)):
            part_i = {w: c for w, c in words.items() if dfa_U_i_accepts(w, cuts, i, b)}
            parts.append(part_i)
            for w, c in part_i.items():
                reconstructed[w] = reconstructed.get(w, Fraction(0)) + c
            R_i = exact_hankel_rank(part_i) if part_i else 0
            dfa_bound = R * (2 * b + 2) * ((2 * b + 3) ** i)
            comm_i = exact_comm_rank_from_lift(part_i, n, cuts[i]) if part_i else 0
            thm1_bound = sum(R_i ** (2 * j + 1) for j in range(b + 1)) if R_i > 0 else 0
            assert R_i <= dfa_bound, f"R_i={R_i} > dfa_bound={dfa_bound}"
            assert comm_i <= thm1_bound, f"comm_i={comm_i} > thm1_bound={thm1_bound}"
            print(f"  b={b}, cut i={i}: |U_i|={len(part_i)}, R={R}, R_i={R_i} (<= {dfa_bound}), "
                  f"rank(Comm_i(g_i))={comm_i} (<= {thm1_bound})")
        assert reconstructed == words, "Disjoint decomposition did not reconstruct f_tilde!"
        print(f"  [PASS] b={b}: Exact word-by-word decomposition and DFA/Hankel/Comm bounds verified over Q!")


def verify_venn_M2():
    """Verify M=2 complementary Venn-atom lemma exhaustively on n=6, 8."""
    print("\n=== VERIFYING M=2 COMPLEMENTARY VENN-ATOM LEMMA ===")
    for n in [6, 8]:
        k = n // 2
        cuts = [set(c) for c in itertools.combinations(range(n), k)]
        min_pair = n
        for A1 in cuts:
            B1 = set(range(n)) - A1
            for A2 in cuts:
                B2 = set(range(n)) - A2
                v00 = len(A1 & A2)
                v01 = len(A1 & B2)
                v10 = len(B1 & A2)
                v11 = len(B1 & B2)
                best = max(min(v00, v11), min(v01, v10))
                min_pair = min(min_pair, best)
        expected = n // 4  # alpha/2 * n with alpha = 1/2
        print(f"  n={n}: exhaustive min over all {len(cuts)**2} cut pairs of max(min(|V00|,|V11|), min(|V01|,|V10|)) = {min_pair} (>= floor(n/4)={expected})")
        assert min_pair >= expected


def sub_comm_rank(truth_table, n, s):
    """
    Compute SubCommRank_{s/n}(f) = min over disjoint X, Y of size s of
    max over z in {0,1}^{[n]\\(X U Y)} of rank(Comm_{X,Y}(f|_z)).
    """
    best_min = 1 << s
    all_vars = set(range(n))
    for X in itertools.combinations(range(n), s):
        X_set = set(X)
        rem = sorted(all_vars - X_set)
        for Y in itertools.combinations(rem, s):
            if X > Y:
                continue  # symmetry
            Y_set = set(Y)
            Z = sorted(all_vars - X_set - Y_set)
            # Maximize over z in {0,1}^{|Z|}
            max_rk_over_z = 0
            for z_bits in range(1 << len(Z)):
                # Build 2^s x 2^s matrix
                M = np.zeros((1 << s, 1 << s), dtype=np.float64)
                z_mask = 0
                for idx, v in enumerate(Z):
                    if (z_bits >> idx) & 1:
                        z_mask |= (1 << v)
                for ix in range(1 << s):
                    x_mask = z_mask
                    for idx, v in enumerate(X):
                        if (ix >> idx) & 1:
                            x_mask |= (1 << v)
                    for iy in range(1 << s):
                        full_mask = x_mask
                        for idx, v in enumerate(Y):
                            if (iy >> idx) & 1:
                                full_mask |= (1 << v)
                        M[ix, iy] = truth_table[full_mask]
                rk = int(np.linalg.matrix_rank(M, tol=1e-9))
                if rk > max_rk_over_z:
                    max_rk_over_z = rk
                    if max_rk_over_z == (1 << s):
                        break
            if max_rk_over_z < best_min:
                best_min = max_rk_over_z
    return best_min


def verify_subcomm_table():
    """Compare SubCommRank_{1/4}(f) across PAL, f_3M, IP_G, TRI4, 3SAT for n=6, 8."""
    print("\n=== SUB-CUT COMMUNICATION RANK SubCommRank_{s/n}(f) (s = n//4 or 2) ===")
    from multicut_algebra_exp import make_pal, make_matching_pal, make_graph_ip, make_tri4, make_3sat_gadget

    # n = 6, s = 2 (max possible rank = 4)
    M1_6 = [(0, 3), (1, 4), (2, 5)]
    M2_6 = [(0, 4), (1, 5), (2, 3)]
    M3_6 = [(0, 5), (1, 3), (2, 4)]
    f3m_6 = np.maximum.reduce([make_matching_pal(6, M) for M in (M1_6, M2_6, M3_6)])
    ip6_edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 3), (1, 4), (0, 2), (2, 5)]
    sat6 = make_3sat_gadget(6, [
        [(0, True), (1, True), (2, True)],
        [(1, False), (2, True), (3, True)],
        [(2, False), (3, False), (4, True)],
        [(3, True), (4, False), (5, True)],
        [(4, True), (5, False), (0, True)],
        [(5, True), (0, False), (1, False)],
        [(0, True), (3, False), (5, False)],
    ])
    for name, tt in [
        ("PAL_6", make_pal(6)),
        ("f_3M_6", f3m_6),
        ("IP_G6", make_graph_ip(6, ip6_edges)),
        ("TRI4_6", make_tri4()),
        ("3SAT_6", sat6),
    ]:
        sr = sub_comm_rank(tt, 6, 2)
        print(f"  n=6, s=2 (max=4): {name:10s} SubCommRank = {sr}")

    # n = 8, s = 2 (max possible rank = 4)
    M1_8 = [(0, 1), (2, 3), (4, 5), (6, 7)]
    M2_8 = [(1, 2), (3, 4), (5, 6), (7, 0)]
    M3_8 = [(0, 4), (1, 5), (2, 6), (3, 7)]
    f3m_8 = np.maximum.reduce([make_matching_pal(8, M) for M in (M1_8, M2_8, M3_8)])
    rng = np.random.default_rng(42)
    ip8_edges = [(i, j) for i in range(8) for j in range(i + 1, 8) if rng.random() < 0.5]
    sat8_clauses = []
    for _ in range(18):
        vs = rng.choice(8, size=3, replace=False)
        sat8_clauses.append([(int(v), bool(rng.integers(0, 2))) for v in vs])
    sat8 = make_3sat_gadget(8, sat8_clauses)
    for name, tt in [
        ("PAL_8", make_pal(8)),
        ("f_3M_8", f3m_8),
        ("IP_G8", make_graph_ip(8, ip8_edges)),
        ("3SAT_8", sat8),
    ]:
        sr = sub_comm_rank(tt, 8, 2)
        print(f"  n=8, s=2 (max=4): {name:10s} SubCommRank = {sr}")


if __name__ == "__main__":
    import os, sys
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    verify_theorem_1_separator()
    verify_theorem_3_multicut_dfa()
    verify_venn_M2()
    verify_subcomm_table()
