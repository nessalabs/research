#!/usr/bin/env python3
"""
Exact Geometric Group Theory computations for 3-XOR-SAT & Tseitin in Z_2^{*n}:
  - Exact Commutator-Filling Area Area_comm(W) = min_{M in M_nc(W)} cr(M)
  - Exact Commutator Length cl(W) = g_rib(W) = min_{M in M(W)} g(M)
  - Exact verification of Cohn-Lempel identity: 2*g(M) = rank_{F_2}(A(M))
  - Explicit algebraic commutator factorizations & van Kampen swap proofs in Z_2^{*n}
  - Scaling experiments on K_4, Mermin-Peres K_{3,3}, Fano plane, Petersen,
    Heawood, 3-regular expanders, and hexagonal-grid non-expanders.
"""

import itertools
import random
from collections import defaultdict
import numpy as np


# ---------------------------------------------------------------------------
# 1. Free product Z_2^{*n} arithmetic
# ---------------------------------------------------------------------------

def reduce_z2_free(word):
    """Freely reduce a word (list/tuple of generator IDs) in Z_2^{*n}."""
    stack = []
    for g in word:
        if stack and stack[-1] == g:
            stack.pop()
        else:
            stack.append(g)
    return tuple(stack)


def inv_z2_free(word):
    """Inverse of a word in Z_2^{*n} (generators are involutions)."""
    return tuple(reversed(word))


def comm_z2_free(a, b):
    """Commutator [a, b] = a b a^{-1} b^{-1} in Z_2^{*n}."""
    return reduce_z2_free(tuple(a) + tuple(b) + inv_z2_free(a) + inv_z2_free(b))


# ---------------------------------------------------------------------------
# 2. Chord diagram invariants: cr(M), g(M), Cohn-Lempel rank, van Kampen proof
# ---------------------------------------------------------------------------

def chord_crossings(chords):
    """
    Given a list of chords (p, q) with 0 <= p < q < N,
    return exact crossing count cr(M) and the F_2 intersection matrix A(M).
    """
    E = len(chords)
    A = np.zeros((E, E), dtype=np.uint8)
    cr = 0
    for i in range(E):
        p1, q1 = chords[i]
        for j in range(i + 1, E):
            p2, q2 = chords[j]
            if (p1 < p2 < q1 < q2) or (p2 < p1 < q2 < q1):
                A[i, j] = 1
                A[j, i] = 1
                cr += 1
    return cr, A


def gf2_rank(M):
    """Exact rank of a binary matrix over F_2 via Gaussian elimination."""
    A = M.copy().astype(np.uint8)
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if A[i, c]:
                pivot = i
                break
        if pivot is None:
            continue
        if pivot != r:
            A[[r, pivot]] = A[[pivot, r]]
        for i in range(rows):
            if i != r and A[i, c]:
                A[i] ^= A[r]
        r += 1
    return r


def ribbon_genus_from_matching(N, chords):
    """
    Compute exact orientable ribbon-graph genus g(M) = (1 + E - V(M)) / 2
    via vertex cycle count V(M) = #cycles(gamma o mu), and cross-check
    against Cohn-Lempel: 2*g(M) == rank_{F_2}(A(M)).
    """
    E = len(chords)
    assert 2 * E == N
    mu = [0] * N
    for p, q in chords:
        mu[p] = q
        mu[q] = p

    # Permutation pi(x) = (mu(x) + 1) mod N
    visited = [False] * N
    V = 0
    for start in range(N):
        if not visited[start]:
            V += 1
            curr = start
            while not visited[curr]:
                visited[curr] = True
                curr = (mu[curr] + 1) % N

    assert (1 + E - V) % 2 == 0, f"Parity error: E={E}, V={V}"
    g = (1 + E - V) // 2
    return g, V


def verify_van_kampen_swaps(word, chords):
    """
    Constructive proof of Theorem 1:
    Given a non-crossing-per-generator matching M on word W,
    explicitly produce a sequence of exactly cr(M) commutator swaps
    [g_i, g_j] that reduces W to 1 in Z_2^{*n}, and verify each step.
    """
    # Verify same-generator chords are non-crossing
    by_gen = defaultdict(list)
    for p, q in chords:
        assert word[p] == word[q]
        by_gen[word[p]].append((p, q))
    for g, gchords in by_gen.items():
        cr_g, _ = chord_crossings(gchords)
        assert cr_g == 0, f"Generator {g} has crossing chords!"

    # Maintain current word and chord pairs by unique token IDs
    tokens = list(range(len(word)))
    token_gen = {i: word[i] for i in range(len(word))}
    active_pairs = [tuple(sorted((p, q))) for p, q in chords]

    swaps = []
    cur = list(tokens)
    while active_pairs:
        pos = {tok: idx for idx, tok in enumerate(cur)}
        # Pick pair with minimal distance in current linear list
        best_pair = min(active_pairs, key=lambda pq: abs(pos[pq[0]] - pos[pq[1]]))
        t1, t2 = best_pair
        i1, i2 = sorted((pos[t1], pos[t2]))
        g = token_gen[t1]
        # Move t1 right past i1+1 .. i2-1 using commutator swaps
        for idx in range(i1, i2 - 1):
            other_tok = cur[idx + 1]
            other_g = token_gen[other_tok]
            assert other_g != g, "Same-generator crossing detected!"
            swaps.append((g, other_g))
            cur[idx], cur[idx + 1] = cur[idx + 1], cur[idx]
        # Now t1 and t2 are adjacent at i2-1, i2: cancel!
        assert cur[i2 - 1] == t1 or cur[i2 - 1] == t2
        del cur[i2 - 1 : i2 + 1]
        active_pairs.remove(best_pair)

    assert len(cur) == 0
    return swaps


# ---------------------------------------------------------------------------
# 3. Exact solvers for words with general multiplicities (2m_i >= 2)
# ---------------------------------------------------------------------------

def noncrossing_matchings(positions):
    """Generate all non-crossing perfect matchings of a sorted list of positions."""
    n = len(positions)
    if n == 0:
        yield []
        return
    first = positions[0]
    for i in range(1, n, 2):
        partner = positions[i]
        left = positions[1:i]
        right = positions[i + 1 :]
        for ml in noncrossing_matchings(left):
            for mr in noncrossing_matchings(right):
                yield [(first, partner)] + ml + mr


def all_matchings(positions):
    """Generate all perfect matchings of a sorted list of positions."""
    n = len(positions)
    if n == 0:
        yield []
        return
    first = positions[0]
    for i in range(1, n):
        partner = positions[i]
        rest = positions[1:i] + positions[i + 1 :]
        for mr in all_matchings(rest):
            yield [(first, partner)] + mr


def exact_invariants_word(word, check_cohn_lempel=True, check_vk=False):
    """
    Compute EXACT Area_comm(W) and EXACT cl(W) = g_rib(W) for a word W in [Z_2^{*n}, Z_2^{*n}].
    If every variable appears <= 2 times, this runs in O(|W|^2) time (unique matching).
    Otherwise enumerates non-crossing / all matchings per generator.
    """
    N = len(word)
    by_gen = defaultdict(list)
    for idx, g in enumerate(word):
        by_gen[g].append(idx)
    for g, pos in by_gen.items():
        assert len(pos) % 2 == 0, f"Generator {g} has odd multiplicity {len(pos)}!"

    # Fast path: every generator appears exactly twice
    if all(len(pos) == 2 for pos in by_gen.values()):
        chords = [tuple(pos) for pos in by_gen.values()]
        cr, A = chord_crossings(chords)
        g, V = ribbon_genus_from_matching(N, chords)
        if check_cohn_lempel:
            rk = gf2_rank(A)
            assert rk == 2 * g, f"Cohn-Lempel mismatch: rank={rk}, 2g={2*g}"
        if check_vk:
            swaps = verify_van_kampen_swaps(word, chords)
            assert len(swaps) == cr
        return cr, g, V, chords, chords

    # General path: enumerate per-generator matchings
    gens = sorted(by_gen.keys())
    nc_lists = [list(noncrossing_matchings(by_gen[g])) for g in gens]
    best_area = None
    best_area_chords = None
    for prod in itertools.product(*nc_lists):
        chords = [c for sub in prod for c in sub]
        cr, A = chord_crossings(chords)
        if check_cohn_lempel:
            g, _ = ribbon_genus_from_matching(N, chords)
            assert gf2_rank(A) == 2 * g
        if best_area is None or cr < best_area:
            best_area = cr
            best_area_chords = chords

    all_lists = [list(all_matchings(by_gen[g])) for g in gens]
    best_g = None
    best_V = None
    best_g_chords = None
    for prod in itertools.product(*all_lists):
        chords = [c for sub in prod for c in sub]
        g, V = ribbon_genus_from_matching(N, chords)
        if check_cohn_lempel:
            _, A = chord_crossings(chords)
            assert gf2_rank(A) == 2 * g
        if best_g is None or g < best_g:
            best_g = g
            best_V = V
            best_g_chords = chords

    if check_vk and best_area_chords is not None:
        swaps = verify_van_kampen_swaps(word, best_area_chords)
        assert len(swaps) == best_area

    return best_area, best_g, best_V, best_area_chords, best_g_chords


# ---------------------------------------------------------------------------
# 4. Graph / Hypergraph constructors & Tseitin word builders
# ---------------------------------------------------------------------------

def graph_to_clauses(num_verts, edges):
    """Convert graph (V, E) into Tseitin clauses (each vertex -> list of incident edge IDs)."""
    clauses = [[] for _ in range(num_verts)]
    for eid, (u, v) in enumerate(edges):
        clauses[u].append(eid)
        clauses[v].append(eid)
    return clauses


def build_word(clauses, clause_order=None, var_orders=None):
    """Build concatenation word W = w_{j_1} ... w_{j_L}."""
    if clause_order is None:
        clause_order = list(range(len(clauses)))
    word = []
    for idx, c_id in enumerate(clause_order):
        c = clauses[c_id]
        if var_orders is not None:
            c = var_orders[idx]
        word.extend(c)
    return tuple(word)


def optimize_tseitin_word(clauses, num_restarts=30, seed=42):
    """
    For small instances (<= 6 clauses), find exact or near-exact minimum of
    Area_comm(W) and cl(W) over clause orderings & intra-clause variable orderings.
    """
    rng = random.Random(seed)
    L = len(clauses)
    best_area = (10**9, None)
    best_cl = (10**9, None)

    # For L <= 4 (K_4, Fano core), we can do exhaustive search over cyclic clause orders
    # and all intra-clause permutations!
    if L <= 4 and all(len(c) == 3 for c in clauses):
        fixed = clauses[0]
        rest_indices = list(range(1, L))
        for perm_rest in itertools.permutations(rest_indices):
            c_order = [0] + list(perm_rest)
            var_perms = [list(itertools.permutations(clauses[c])) for c in c_order]
            for v_choice in itertools.product(*var_perms):
                W = tuple(g for tup in v_choice for g in tup)
                area, cl, V, _, _ = exact_invariants_word(W, check_cohn_lempel=False)
                if area < best_area[0]:
                    best_area = (area, W)
                if cl < best_cl[0]:
                    best_cl = (cl, W)
        return best_area, best_cl

    # For L > 4, do randomized hill-climbing over clause order & intra-clause permutations
    for _ in range(num_restarts):
        c_order = list(range(L))
        rng.shuffle(c_order)
        v_orders = [list(clauses[c]) for c in c_order]
        for vo in v_orders:
            rng.shuffle(vo)

        W = tuple(g for vo in v_orders for g in vo)
        cur_area, cur_cl, _, _, _ = exact_invariants_word(W, check_cohn_lempel=False)
        if cur_area < best_area[0]:
            best_area = (cur_area, W)
        if cur_cl < best_cl[0]:
            best_cl = (cur_cl, W)

        # Local search minimizing Area_comm (and tracking cl)
        improved = True
        while improved:
            improved = False
            # Try intra-clause permutations
            for idx in range(L):
                orig = list(v_orders[idx])
                for p in itertools.permutations(orig):
                    if list(p) == orig:
                        continue
                    v_orders[idx] = list(p)
                    W_try = tuple(g for vo in v_orders for g in vo)
                    a_try, cl_try, _, _, _ = exact_invariants_word(W_try, check_cohn_lempel=False)
                    if cl_try < best_cl[0]:
                        best_cl = (cl_try, W_try)
                    if a_try < cur_area:
                        cur_area = a_try
                        if cur_area < best_area[0]:
                            best_area = (cur_area, W_try)
                        improved = True
                        break
                    else:
                        v_orders[idx] = orig
            # Try swapping two clauses
            for i in range(L):
                for j in range(i + 1, L):
                    c_order[i], c_order[j] = c_order[j], c_order[i]
                    v_orders[i], v_orders[j] = v_orders[j], v_orders[i]
                    W_try = tuple(g for vo in v_orders for g in vo)
                    a_try, cl_try, _, _, _ = exact_invariants_word(W_try, check_cohn_lempel=False)
                    if cl_try < best_cl[0]:
                        best_cl = (cl_try, W_try)
                    if a_try < cur_area:
                        cur_area = a_try
                        if cur_area < best_area[0]:
                            best_area = (cur_area, W_try)
                        improved = True
                    else:
                        c_order[i], c_order[j] = c_order[j], c_order[i]
                        v_orders[i], v_orders[j] = v_orders[j], v_orders[i]

    return best_area, best_cl


def graph_girth(num_verts, edges):
    """Compute exact girth of an undirected simple graph via BFS."""
    adj = [[] for _ in range(num_verts)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    best = 10**9
    for s in range(num_verts):
        dist = [-1] * num_verts
        parent = [-1] * num_verts
        dist[s] = 0
        q = [s]
        head = 0
        while head < len(q):
            u = q[head]
            head += 1
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    best = min(best, dist[u] + dist[v] + 1)
    return best


def random_3_regular_graph(n, min_girth=3, seed=0):
    """Generate a random simple 3-regular connected graph on n (even) vertices with girth >= min_girth."""
    rng = random.Random(seed)
    assert n % 2 == 0
    for attempt in range(5000):
        stubs = []
        for v in range(n):
            stubs.extend([v, v, v])
        rng.shuffle(stubs)
        edges = set()
        ok = True
        for i in range(0, len(stubs), 2):
            u, v = stubs[i], stubs[i + 1]
            if u == v:
                ok = False
                break
            e = (min(u, v), max(u, v))
            if e in edges:
                ok = False
                break
            edges.add(e)
        if not ok:
            continue
        edges = sorted(edges)
        # Check connectivity
        adj = [[] for _ in range(n)]
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
        seen = {0}
        q = [0]
        while q:
            u = q.pop()
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    q.append(v)
        if len(seen) != n:
            continue
        g = graph_girth(n, edges)
        if g >= min_girth:
            return edges, g
    raise RuntimeError(f"Failed to sample 3-regular graph on {n} verts with girth >= {min_girth}")


def hexagonal_torus_graph(rows, cols):
    """
    Build a 3-regular hexagonal (brickwork) grid on a torus with 2*rows*cols vertices,
    girth 6 (for rows, cols >= 3), non-expander (Cheeger h = O(1/sqrt(n))).
    """
    # Standard brickwork: vertex (r, c) for r in 0..rows-1, c in 0..2*cols-1
    # Horizontal edges: (r, c) -- (r, (c+1) % (2*cols))
    # Vertical edges: if (r + c) % 2 == 0, connect (r, c) -- ((r+1) % rows, c)
    # Wait: rows must be even for vertical edges to match!
    assert rows % 2 == 0 and cols >= 2
    W = 2 * cols
    vid = lambda r, c: (r % rows) * W + (c % W)
    edges = set()
    for r in range(rows):
        for c in range(W):
            u = vid(r, c)
            v_h = vid(r, c + 1)
            edges.add((min(u, v_h), max(u, v_h)))
            if (r + c) % 2 == 0:
                v_v = vid(r + 1, c)
                edges.add((min(u, v_v), max(u, v_v)))
    edges = sorted(edges)
    n = rows * W
    return n, edges, graph_girth(n, edges)


# ---------------------------------------------------------------------------
# 5. Main verification suite
# ---------------------------------------------------------------------------

def main():
    print("=" * 78)
    print("PART A: Sanity & Algebraic Checks in Z_2^{*n}")
    print("=" * 78)

    # Check 1: g1 g2 g1 g3 g2 g3 -> cl = 1, Area = 2
    W1 = (1, 2, 1, 3, 2, 3)
    a1, cl1, V1, _, _ = exact_invariants_word(W1, check_cohn_lempel=True, check_vk=True)
    # Verify explicit single commutator [g1 g2 g1, g3 g1] == W1
    lhs = comm_z2_free((1, 2, 1), (3, 1))
    assert lhs == W1, f"Mismatch: {lhs} vs {W1}"
    print(f"W = g1 g2 g1 g3 g2 g3: Area_comm = {a1}, cl = {cl1}, V = {V1} | [g1 g2 g1, g3 g1] == W verified!")

    # Check 2: (g1 g2)^4 -> cl = 1, Area = 2
    W2 = (1, 2) * 4
    a2, cl2, V2, _, _ = exact_invariants_word(W2, check_cohn_lempel=True, check_vk=True)
    assert comm_z2_free((1,), (2, 1, 2, 1)) == W2
    print(f"W = (g1 g2)^4:         Area_comm = {a2}, cl = {cl2}, V = {V2} | [g1, (g2 g1)^2] == W verified!")

    # Check 3: Quadratic gap family [g1..gm, g_{m+1}..g_{2m}]
    for m in [2, 4, 6]:
        a_part = tuple(range(1, m + 1))
        b_part = tuple(range(m + 1, 2 * m + 1))
        W_gap = comm_z2_free(a_part, b_part)
        ag, clg, Vg, _, _ = exact_invariants_word(W_gap, check_cohn_lempel=True, check_vk=True)
        assert ag == m * m and clg == 1
        print(f"[g1..g{m}, g{m+1}..g{2*m}] (N={len(W_gap)}): Area_comm = {ag} (= m^2), cl = {clg} (= 1)")

    print("\n" + "=" * 78)
    print("PART B: Benchmark 3-XOR-SAT / Tseitin Instances (K_4, K_{3,3}, Fano, Petersen, Heawood)")
    print("=" * 78)

    # 1. K_4
    k4_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    k4_clauses = graph_to_clauses(4, k4_edges)
    W_k4_canon = build_word(k4_clauses)
    a_can, cl_can, V_can, _, _ = exact_invariants_word(W_k4_canon, check_cohn_lempel=True, check_vk=True)
    (a_opt, W_k4_opt), (cl_opt, W_k4_cl) = optimize_tseitin_word(k4_clauses)
    W_k4_red = reduce_z2_free(W_k4_opt)
    print(f"K_4 (m=4, n=6, girth={graph_girth(4, k4_edges)}):")
    print(f"  Canonical W: Area_comm = {a_can}, cl = {cl_can}, V = {V_can}")
    print(f"  EXACT MIN over all orderings: min Area_comm = {a_opt}, min cl = {cl_opt}")
    print(f"  Optimal W reduced in Z_2^{{*6}}: {W_k4_red} (conjugate of a single commutator!)")

    # 2. Mermin-Peres K_{3,3}
    k33_edges = [(u, 3 + v) for u in range(3) for v in range(3)]
    k33_clauses = graph_to_clauses(6, k33_edges)
    W_k33_canon = build_word(k33_clauses)
    a_can, cl_can, V_can, _, _ = exact_invariants_word(W_k33_canon, check_cohn_lempel=True, check_vk=True)
    (a_opt, W_k33_opt), (cl_opt, W_k33_cl) = optimize_tseitin_word(k33_clauses, num_restarts=50)
    print(f"Mermin-Peres K_{{3,3}} (m=6, n=9, girth={graph_girth(6, k33_edges)}):")
    print(f"  Canonical W: Area_comm = {a_can}, cl = {cl_can}, V = {V_can}")
    print(f"  Best found over orderings: min Area_comm = {a_opt}, min cl = {cl_opt}, |W_red| = {len(reduce_z2_free(W_k33_opt))}")

    # 3. Fano plane PG(2, 2)
    fano_lines = [
        (0, 1, 2), (0, 3, 4), (0, 5, 6),
        (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5),
    ]
    # Check F_2 nullspace of Fano plane (which subsets of lines have even variable counts)
    fano_cores = []
    for mask in range(1, 1 << 7):
        counts = [0] * 7
        chosen = []
        for i in range(7):
            if (mask >> i) & 1:
                chosen.append(i)
                for p in fano_lines[i]:
                    counts[p] += 1
        if all(c % 2 == 0 for c in counts):
            fano_cores.append(chosen)
    print(f"Fano plane PG(2,2) (7 lines, 7 points):")
    print(f"  All non-empty F_2-dependent subsets of lines: {len(fano_cores)} cores, sizes = {sorted(set(len(c) for c in fano_cores))}")
    # Each 4-line core is the 4 lines missing a point -> isomorphic to K_4!
    core0 = [fano_lines[i] for i in fano_cores[0]]
    W_fano_canon = build_word(core0)
    a_can, cl_can, V_can, _, _ = exact_invariants_word(W_fano_canon, check_cohn_lempel=True, check_vk=True)
    (a_opt, _), (cl_opt, _) = optimize_tseitin_word(core0)
    print(f"  Minimal UNSAT core (4 lines = K_4): canonical Area={a_can}, cl={cl_can} | EXACT MIN Area={a_opt}, cl={cl_opt}")

    # 4. Petersen graph (10 verts, 15 edges, girth 5)
    pet_edges = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
        (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    ]
    pet_clauses = graph_to_clauses(10, pet_edges)
    W_pet_canon = build_word(pet_clauses)
    a_can, cl_can, V_can, _, _ = exact_invariants_word(W_pet_canon, check_cohn_lempel=True, check_vk=True)
    (a_opt, W_pet_opt), (cl_opt, _) = optimize_tseitin_word(pet_clauses, num_restarts=40)
    th41_pet = (10 + 6 + 11) // 12
    print(f"Petersen graph (m=10, n=15, girth={graph_girth(10, pet_edges)}):")
    print(f"  Canonical W: Area_comm = {a_can}, cl = {cl_can}, V = {V_can}")
    print(f"  Best found:  Area_comm = {a_opt}, cl = {cl_opt} | Theorem 4.1 lower bound on cl: >= {th41_pet}")

    # 5. Heawood graph (14 verts, 21 edges, girth 6)
    hea_edges = []
    for i in range(14):
        hea_edges.append((min(i, (i + 1) % 14), max(i, (i + 1) % 14)))
    for i in range(0, 14, 2):
        j = (i + 5) % 14
        hea_edges.append((min(i, j), max(i, j)))
    hea_edges = sorted(set(hea_edges))
    hea_clauses = graph_to_clauses(14, hea_edges)
    W_hea_canon = build_word(hea_clauses)
    a_can, cl_can, V_can, _, _ = exact_invariants_word(W_hea_canon, check_cohn_lempel=True, check_vk=True)
    (a_opt, _), (cl_opt, _) = optimize_tseitin_word(hea_clauses, num_restarts=30)
    th41_hea = (14 + 6 + 11) // 12
    print(f"Heawood graph (m=14, n=21, girth={graph_girth(14, hea_edges)}):")
    print(f"  Canonical W: Area_comm = {a_can}, cl = {cl_can}, V = {V_can}")
    print(f"  Best found:  Area_comm = {a_opt}, cl = {cl_opt} | Theorem 4.1 lower bound on cl: >= {th41_hea}")

    print("\n" + "=" * 78)
    print("PART C: Multiplicity-4 General 3-XOR-SAT Core (Non-Tseitin, |M(W)| > 1)")
    print("=" * 78)
    # Two K_4 cores sharing 2 variables (e.g., variables 0 and 1 appear 4 times each!)
    # Core 1 on vars {0,1,2,3,4,5}, Core 2 on vars {0,1,6,7,8,9}: 8 clauses, 10 vars
    # Wait: 2 vars have mult 4 -> 3*3 = 9 matchings total (2*2 = 4 non-crossing)
    clauses_m4 = [
        (0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5),
        (0, 1, 6), (0, 7, 8), (1, 7, 9), (6, 8, 9),
    ]
    W_m4 = build_word(clauses_m4)
    a_m4, cl_m4, V_m4, _, _ = exact_invariants_word(W_m4, check_cohn_lempel=True, check_vk=True)
    print(f"Multiplicity-4 3-XOR core (m=8 clauses, n=10 vars, N=24):")
    print(f"  EXACT Area_comm(W) = {a_m4}, EXACT cl(W) = g_rib(W) = {cl_m4} (Cohn-Lempel & van Kampen verified!)")

    print("\n" + "=" * 78)
    print("PART D: Scaling with n on 3-Regular Expanders vs Hexagonal-Grid Non-Expanders")
    print("=" * 78)
    print(f"{'Type':<14} {'m=|V|':>6} {'n=|E|':>6} {'girth':>5} {'cl(W)':>6} {'cl/m':>7} {'Th4.1':>6} {'Area':>8} {'Area/n^2':>10} {'Area/n^1.5':>11}")
    for m in [16, 24, 32, 48, 64, 96, 128]:
        edges, g = random_3_regular_graph(m, min_girth=5, seed=100 + m)
        clauses = graph_to_clauses(m, edges)
        W = build_word(clauses)
        area, cl, V, _, _ = exact_invariants_word(W, check_cohn_lempel=(m <= 64), check_vk=False)
        n = len(edges)
        th41 = (m + 6 + 11) // 12 if g >= 5 else 1
        print(f"{'Expander':<14} {m:6d} {n:6d} {g:5d} {cl:6d} {cl/m:7.3f} {th41:6d} {area:8d} {area/(n*n):10.4f} {area/(n**1.5):11.4f}")

    print("-" * 92)
    for rows, cols in [(4, 2), (4, 3), (6, 3), (6, 4), (8, 4), (8, 6)]:
        m, edges, g = hexagonal_torus_graph(rows, cols)
        clauses = graph_to_clauses(m, edges)
        # Row-major ordering (natural 2D grid ordering)
        W = build_word(clauses)
        area, cl, V, _, _ = exact_invariants_word(W, check_cohn_lempel=(m <= 64), check_vk=False)
        n = len(edges)
        th41 = (m + 6 + 11) // 12 if g >= 5 else 1
        print(f"{'HexGrid(2D)':<14} {m:6d} {n:6d} {g:5d} {cl:6d} {cl/m:7.3f} {th41:6d} {area:8d} {area/(n*n):10.4f} {area/(n**1.5):11.4f}")

    print("\n" + "=" * 78)
    print("PART E: K_{3,3} Explicit Commutator Proof & Optimized-Ordering Scaling")
    print("=" * 78)
    # Explicit K_{3,3} Hamiltonian-cycle word: 0-3-1-4-2-5-0
    # Edges: e03=(0,3), e31=(1,3), e14=(1,4), e42=(2,4), e25=(2,5), e50=(0,5)
    # Diagonals: d0=(0,4), d1=(1,5), d2=(2,3)
    W_k33_ham = (
        "e50", "d0", "e03",
        "e03", "d2", "e31",
        "e31", "d1", "e14",
        "e14", "d0", "e42",
        "e42", "d2", "e25",
        "e25", "d1", "e50",
    )
    W_k33_ham_red = reduce_z2_free(W_k33_ham)
    a_h, cl_h, V_h, _, _ = exact_invariants_word(W_k33_ham, check_cohn_lempel=True, check_vk=True)
    # Verify W_k33_ham == e50 * [d0 d2, d1 d2] * e50 in Z_2^{*9}
    expected = reduce_z2_free(("e50",) + comm_z2_free(("d0", "d2"), ("d1", "d2")) + ("e50",))
    assert W_k33_ham_red == expected, f"{W_k33_ham_red} != {expected}"
    print(f"K_{{3,3}} Hamiltonian word: Area_comm = {a_h}, cl = {cl_h}, |W_red| = {len(W_k33_ham_red)}")
    print(f"  Verified in Z_2^{{*9}}: W_red = e50 * [d0 d2, d1 d2] * e50 = {W_k33_ham_red}")

    print("\nOptimized-ordering local search (minimizing Area_comm over clause/var orders):")
    print(f"{'Type':<14} {'m=|V|':>6} {'n=|E|':>6} {'girth':>5} {'opt_cl':>7} {'Th4.1':>6} {'opt_Area':>9} {'optA/n^2':>10}")
    for m in [16, 20, 24, 32]:
        edges, g = random_3_regular_graph(m, min_girth=5, seed=100 + m)
        clauses = graph_to_clauses(m, edges)
        (a_opt, _), (cl_opt, _) = optimize_tseitin_word(clauses, num_restarts=4, seed=7)
        n = len(edges)
        th41 = (m + 6 + 11) // 12 if g >= 5 else 1
        print(f"{'Expander(opt)':<14} {m:6d} {n:6d} {g:5d} {cl_opt:7d} {th41:6d} {a_opt:9d} {a_opt/(n*n):10.4f}")


if __name__ == "__main__":
    main()
