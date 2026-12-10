"""Exact Weingarten rational functions E[(1/d) Tr(W)] for Haar-random d x d
traceless involutions g_i = U_i D U_i^* (U_i ~ Haar(U(d)), d even).

Pure Python (no sympy required) using exact integer polynomial arithmetic
and fractions.Fraction!

Verifies:
1. Exact rational functions of d for genus-1 and genus-2 words:
   - [g1, g2] = g1 g2 g1 g2 (K4 minimal witness, g=1)
   - (g1 g2 g3)^2 (Mermin-Peres K3,3 minimal witness, g=1)
   - Prism P_k genus-1 witness a_k R a_k b_k R^{-1} b_k (k=4,6)
   - K3,3 # K3,3 genus-2 witness (g=2)
   - Double commutator [g1,g2][g3,g4] (g=2)
   - Petersen 10-var reduced witness (g=2)
2. Exact 1/d^{2g} Laurent expansion confirming leading order is d^{-2 g_min(W)}
   and checking non-cancellation of leading coefficients.
3. Full moment difference E[(1/d) Tr(H_{K4}(SAT)^4 - H_{K4}(UNSAT)^4)] for:
   - Palindromic W_j = (w_j + w_j^{-1})/2
   - All-6-perms W_j = (1/6) sum_{pi in S_3} w_{j,pi} (and 3-SAT encoding!)
"""

from fractions import Fraction
from itertools import permutations, product
import math


def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return poly_trim(res)


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            res[i + j] += ai * bj
    return poly_trim(res)


def poly_pow(a, e):
    res = [1]
    base = list(a)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def poly_divmod_exact(num, den):
    """Exact polynomial division over Q (or Z) when den divides num."""
    rem = [Fraction(x) for x in poly_trim(num)]
    den = [Fraction(x) for x in poly_trim(den)]
    deg_d = len(den) - 1
    if len(rem) - 1 < deg_d:
        return [Fraction(0)], rem
    q = [Fraction(0)] * (len(rem) - deg_d)
    for i in range(len(rem) - 1, deg_d - 1, -1):
        c = rem[i] / den[-1]
        q[i - deg_d] = c
        for j in range(deg_d + 1):
            rem[i - deg_d + j] -= c * den[j]
    return poly_trim(q), poly_trim(rem)


def poly_eval(p, dval):
    res = Fraction(0)
    for c in reversed(p):
        res = res * dval + c
    return res


def poly_str(p):
    terms = []
    for deg in range(len(p) - 1, -1, -1):
        c = p[deg]
        if c == 0:
            continue
        if deg == 0:
            terms.append(f"{c}")
        elif deg == 1:
            terms.append(f"{c}*d" if c not in (1, -1) else ("d" if c == 1 else "-d"))
        else:
            terms.append(f"{c}*d^{deg}" if c not in (1, -1) else (f"d^{deg}" if c == 1 else f"-d^{deg}"))
    if not terms:
        return "0"
    s = terms[0]
    for t in terms[1:]:
        if t.startswith("-"):
            s += " - " + t[1:]
        else:
            s += " + " + t
    return s


def reduce_z2_free(word):
    """Cyclically reduce a word in Z_2^{*n} (g_x^2 = 1)."""
    w = list(word)
    changed = True
    while changed and len(w) >= 2:
        changed = False
        out = []
        for ch in w:
            if out and out[-1] == ch:
                out.pop()
                changed = True
            else:
                out.append(ch)
        w = out
        while len(w) >= 2 and w[0] == w[-1]:
            w.pop()
            w.pop(0)
            changed = True
    return w


def word_genus_double(word):
    """Exact ribbon-graph pairing genus for a word where each variable appears twice."""
    L = len(word)
    if L == 0:
        return 0
    pos = {}
    pi = [0] * L
    for i, ch in enumerate(word):
        if ch in pos:
            j = pos[ch]
            pi[i] = j
            pi[j] = i
        else:
            pos[ch] = i
    assert len(pos) * 2 == L, "Each variable must appear exactly twice"
    vis = [False] * L
    cycles = 0
    for i in range(L):
        if not vis[i]:
            cycles += 1
            cur = i
            while not vis[cur]:
                vis[cur] = True
                cur = (pi[cur] + 1) % L
    two_g = L // 2 + 1 - cycles
    assert two_g % 2 == 0 and two_g >= 0
    return two_g // 2


def exact_weingarten_double(word):
    """Return (num_poly, E_reduced) such that E[(1/d) Tr(W)] = num_poly(d) / (d^2 - 1)^E_reduced.
    Works when every variable in the cyclically reduced word appears exactly twice.
    """
    w = reduce_z2_free(word)
    L = len(w)
    if L == 0:
        return [1], 0
    pairs = {}
    for i, ch in enumerate(w):
        pairs.setdefault(ch, []).append(i)
    for ch, idxs in pairs.items():
        if len(idxs) % 2 == 1:
            return [0], 0
        assert len(idxs) == 2, f"Variable {ch} appears {len(idxs)} times; expected 2"
    pair_list = list(pairs.values())
    E = len(pair_list)

    # num(d) = sum_{A subset [E]} (-1)^{E - |A|} d^{cyc(gamma o sigma_A) - 1 + |A|}
    num = [0] * (2 * E + 2)
    for mask in range(1 << E):
        sigma = list(range(L))
        k = 0
        for e in range(E):
            if (mask >> e) & 1:
                i, j = pair_list[e]
                sigma[i], sigma[j] = j, i
                k += 1
        vis = [False] * L
        cyc = 0
        for t in range(L):
            if not vis[t]:
                cyc += 1
                cur = t
                while not vis[cur]:
                    vis[cur] = True
                    cur = (sigma[cur] + 1) % L
        sign = -1 if ((E - k) % 2 == 1) else 1
        pdeg = cyc - 1 + k
        num[pdeg] += sign
    num = poly_trim(num)
    # Factor out powers of (d^2 - 1)
    d2m1 = [-1, 0, 1]
    while E > 0 and num != [0]:
        q, r = poly_divmod_exact(num, d2m1)
        if r == [0]:
            num = [int(x) for x in q]
            E -= 1
        else:
            break
    return num, E


def leading_asymptotics(num, E):
    """For num(d) / (d^2 - 1)^E, return (exponent_of_1_over_d, leading_coeff)."""
    num = poly_trim(num)
    if num == [0]:
        return None, Fraction(0)
    deg_num = len(num) - 1
    deg_den = 2 * E
    return deg_den - deg_num, Fraction(num[-1])


def main():
    print("=== 1. Exact Weingarten Rational Functions E[(1/d) Tr(W)] ===\n")
    tests = [
        ("Commutator [g1,g2] (K4 min witness)", [1, 2, 1, 2]),
        ("Mermin-Peres K3,3 min witness (g1 g2 g3)^2", [1, 2, 3, 1, 2, 3]),
        ("4-var cycle square (g1 g2 g3 g4)^2", [1, 2, 3, 4, 1, 2, 3, 4]),
        ("Prism P_4 min witness (g=1)", ["a", "r1", "r2", "r3", "a", "b", "r3", "r2", "r1", "b"]),
        ("Prism P_6 min witness (g=1)", ["a", "r1", "r2", "r3", "r4", "r5", "a", "b", "r5", "r4", "r3", "r2", "r1", "b"]),
        ("K3,3 # K3,3 min witness (g=2)", ["x", "a", "b", "y", "a", "b", "y", "c", "d", "x", "c", "d"]),
        ("Double commutator [g1,g2][g3,g4] (g=2)", [1, 2, 1, 2, 3, 4, 3, 4]),
        ("Petersen 12-letter reduced witness (6 vars, g=2)", [1, 2, 3, 4, 5, 1, 3, 6, 2, 5, 6, 4]),
    ]
    for name, w in tests:
        w_red = reduce_z2_free(w)
        g = word_genus_double(w_red)
        num, E = exact_weingarten_double(w_red)
        exp, coeff = leading_asymptotics(num, E)
        print(f"{name}:")
        print(f"  L_red = {len(w_red)}, g_min(W) = {g}")
        print(f"  Exact E[(1/d) Tr(W)] = ({poly_str(num)}) / (d^2 - 1)^{E}")
        print(f"  Leading asymptotics  = ({coeff}) * d^(-{exp})   [2*g_min = {2*g}]")
        assert exp >= 2 * g, "Violation of topological genus bound!"
        if exp == 2 * g:
            print(f"  -> TIGHT (non-zero at exact genus g={g})!")
        else:
            print(f"  -> EXTRA CANCELLATION! Leading order is d^(-{exp}) > 2*g_min={2*g}!")
        print()

    print("=== 2. Full Moment Difference for K4 at k=4 (Exact in d) ===\n")
    clauses = [
        (1, 2, 3),
        (1, 4, 5),
        (2, 4, 6),
        (3, 5, 6),
    ]
    cache = {}
    def eval_word_cached(w):
        wr = tuple(reduce_z2_free(w))
        if wr not in cache:
            cache[wr] = exact_weingarten_double(wr)
        return cache[wr]

    def add_rat(acc, item):
        (n1, e1), (n2, e2) = acc, item
        d2m1 = [-1, 0, 1]
        if e1 == e2:
            return poly_add(n1, n2), e1
        elif e1 < e2:
            return poly_add(poly_mul(n1, poly_pow(d2m1, e2 - e1)), n2), e2
        else:
            return poly_add(n1, poly_mul(n2, poly_pow(d2m1, e1 - e2))), e1

    def simplify_rat(num, E):
        d2m1 = [-1, 0, 1]
        while E > 0 and num != [0]:
            q, r = poly_divmod_exact(num, d2m1)
            if r == [0]:
                num = [int(x) for x in q]
                E -= 1
            else:
                break
        return num, E

    # Case A: palindromic W_j = (w_j + w_j^{-1})/2
    acc_pal = ([0], 0)
    for perm in permutations(range(4)):
        for dirs in product([0, 1], repeat=4):
            w = []
            for idx, rev in zip(perm, dirs):
                c = clauses[idx]
                w.extend(reversed(c) if rev else c)
            acc_pal = add_rat(acc_pal, eval_word_cached(w))
    num_pal, E_pal = simplify_rat(*acc_pal)
    # Multiply by (1/8) * (1/16) = 1/128
    exp_pal, coeff_pal = leading_asymptotics(num_pal, E_pal)
    coeff_pal = coeff_pal / 128
    print("K4 palindromic W_j = (w_j + w_j^{-1})/2:")
    print(f"  Exact SAT - UNSAT at k=4: ({poly_str(num_pal)}) / (128 * (d^2 - 1)^{E_pal})")
    print(f"  Leading term: ({coeff_pal}) * d^(-{exp_pal})")
    for dval in [2, 4, 6, 8]:
        val = poly_eval(num_pal, dval) / (128 * (dval**2 - 1)**E_pal)
        print(f"    d={dval}: {float(val):.8f} (exact {val})")
    print()

    # Case B: all-6-perms W_j = (1/6) sum_{S_3}
    clause_perms = [list(permutations(c)) for c in clauses]
    order_results = []
    for perm in [(0, 1, 2, 3), (0, 2, 1, 3)]:
        acc = ([0], 0)
        for p0, p1, p2, p3 in product(clause_perms[perm[0]], clause_perms[perm[1]],
                                      clause_perms[perm[2]], clause_perms[perm[3]]):
            w = list(p0) + list(p1) + list(p2) + list(p3)
            acc = add_rat(acc, eval_word_cached(w))
        order_results.append(simplify_rat(*acc))
    assert order_results[0] == order_results[1], "K4 symmetry check failed"
    num_all6, E_all6 = order_results[0]
    # Multiply by (1/8) * 24 / 6^4 = 3 / 1296 = 1 / 432
    exp_all6, coeff_all6 = leading_asymptotics(num_all6, E_all6)
    coeff_all6 = coeff_all6 / 432
    print("K4 all-6-perms W_j = (1/6) sum_{S_3}:")
    print(f"  Exact SAT - UNSAT at k=4: ({poly_str(num_all6)}) / (432 * (d^2 - 1)^{E_all6})")
    print(f"  Leading term: ({coeff_all6}) * d^(-{exp_all6})")
    for dval in [2, 4, 6, 8]:
        val = poly_eval(num_all6, dval) / (432 * (dval**2 - 1)**E_all6)
        print(f"    d={dval}: {float(val):.8f} (exact {val})")
    print()

    # Case C: 3-SAT 4-clause palindromic encoding:
    # H_j^{3SAT}(s_j) = 1/2 - (s_j / 8) * (g_a g_b g_c + g_a g_c g_b + g_b g_c g_a + g_c g_b g_a)
    # Note: the 4 words are all 4 cyclic/palindromic perms excluding (b,a,c) and (c,a,b)
    def four_perms(c):
        a, b, cc = c
        return [(a, b, cc), (a, cc, b), (b, cc, a), (cc, b, a)]
    clause_4perms = [four_perms(c) for c in clauses]
    acc_3sat = ([0], 0)
    for perm in permutations(range(4)):
        for p0, p1, p2, p3 in product(clause_4perms[perm[0]], clause_4perms[perm[1]],
                                      clause_4perms[perm[2]], clause_4perms[perm[3]]):
            w = list(p0) + list(p1) + list(p2) + list(p3)
            acc_3sat = add_rat(acc_3sat, eval_word_cached(w))
    num_3sat, E_3sat = simplify_rat(*acc_3sat)
    # Factor: 2 * (1/8)^4 = 2 / 4096 = 1 / 2048
    exp_3sat, coeff_3sat = leading_asymptotics(num_3sat, E_3sat)
    coeff_3sat = coeff_3sat / 2048
    print("K4 3-SAT 4-clause palindromic encoding:")
    print(f"  Exact SAT - UNSAT at k=4: ({poly_str(num_3sat)}) / (2048 * (d^2 - 1)^{E_3sat})")
    print(f"  Leading term: ({coeff_3sat}) * d^(-{exp_3sat})")
    for dval in [2, 4, 6, 8]:
        val = poly_eval(num_3sat, dval) / (2048 * (dval**2 - 1)**E_3sat)
        print(f"    d={dval}: {float(val):.8f} (exact {val})")


if __name__ == "__main__":
    main()
