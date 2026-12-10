"""
Exact computation of stutter-free Hankel rank rank(H_red(f_0 + c))
under the stutter-free inversion filtration F_k^inv(c_n) of the commutator ideal c_n
in the free projection algebra I_n = C[Z_2^{*n}].
Pure Python (fractions.Fraction for exact Q-ranks, zero external deps).
"""
from fractions import Fraction
from itertools import product, combinations

MOD = 10**9 + 7

def exact_rank_Q(mat):
    """Exact rank over Q via Gaussian elimination."""
    if not mat or not mat[0]:
        return 0
    rows = [[Fraction(x) for x in r] for r in mat]
    m, n = len(rows), len(rows[0])
    r = 0
    for c in range(n):
        pivot = None
        for i in range(r, m):
            if rows[i][c] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        pv = rows[r][c]
        row_r = rows[r]
        for j in range(c, n):
            row_r[j] /= pv
        for i in range(m):
            if i != r and rows[i][c] != 0:
                factor = rows[i][c]
                row_i = rows[i]
                for j in range(c, n):
                    row_i[j] -= factor * row_r[j]
        r += 1
        if r == m:
            break
    return r

def exact_rank_mod(mat, mod=MOD):
    """Fast exact rank over F_p (for large prime p)."""
    if not mat or not mat[0]:
        return 0
    rows = [[int(x) % mod for x in r] for r in mat]
    m, n = len(rows), len(rows[0])
    r = 0
    for c in range(n):
        pivot = None
        for i in range(r, m):
            if rows[i][c] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        inv_pv = pow(rows[r][c], mod - 2, mod)
        row_r = rows[r]
        for j in range(c, n):
            row_r[j] = (row_r[j] * inv_pv) % mod
        for i in range(r + 1, m):
            if rows[i][c] != 0:
                factor = rows[i][c]
                row_i = rows[i]
                for j in range(c, n):
                    row_i[j] = (row_i[j] - factor * row_r[j]) % mod
        r += 1
        if r == m:
            break
    return r

def inv_count(w):
    """Number of strict inversions (p < q, w[p] > w[q]) in word w."""
    cnt = 0
    L = len(w)
    for i in range(L):
        wi = w[i]
        for j in range(i + 1, L):
            if wi > w[j]:
                cnt += 1
    return cnt

def support_parity(w):
    """Odd-multiplicity support S(w) as a sorted tuple."""
    s = set()
    for ch in w:
        if ch in s:
            s.remove(ch)
        else:
            s.add(ch)
    return tuple(sorted(s))

def fourier_coeffs(n, func):
    """
    Compute exact Fourier coefficients f_hat(S) of f: {0,1}^n -> Q
    in the g_i = 1 - 2x_i basis: f(x) = sum_S f_hat(S) * prod_{i in S} (1 - 2x_i).
    Returns dict {sorted_tuple_S: Fraction}.
    """
    # Fast Walsh-Hadamard Transform over Q
    vals = [Fraction(func(tuple((mask >> i) & 1 for i in range(n)))) for mask in range(1 << n)]
    for i in range(n):
        step = 1 << i
        for base in range(0, 1 << n, step << 1):
            for j in range(step):
                u = vals[base + j]
                v = vals[base + j + step]
                vals[base + j] = (u + v) / 2
                vals[base + j + step] = (u - v) / 2
    coeffs = {}
    for mask, val in enumerate(vals):
        if val != 0:
            S = tuple(i for i in range(n) if (mask >> i) & 1)
            coeffs[S] = val
    return coeffs

def hankel_red_rank(poly_dict, use_Q=True):
    """
    Compute exact rank of H_red(f_tilde) for a stutter-free polynomial
    poly_dict: {word_tuple: Fraction}.
    Only rows u that are prefixes of some word in supp(poly_dict) and
    cols v that are suffixes of some word in supp(poly_dict) can be nonzero!
    """
    prefixes = set()
    suffixes = set()
    for w, val in poly_dict.items():
        if val == 0:
            continue
        L = len(w)
        for i in range(L + 1):
            prefixes.add(w[:i])
            suffixes.add(w[i:])
    row_list = sorted(prefixes)
    col_list = sorted(suffixes)
    row_idx = {u: i for i, u in enumerate(row_list)}
    col_idx = {v: j for j, v in enumerate(col_list)}
    mat = [[Fraction(0)] * len(col_list) for _ in range(len(row_list))]
    for w, val in poly_dict.items():
        if val == 0:
            continue
        # w is already stutter-free, so every split w = u + v has u[-1] != v[0]
        L = len(w)
        for i in range(L + 1):
            u, v = w[:i], w[i:]
            mat[row_idx[u]][col_idx[v]] = val
    if use_Q:
        return exact_rank_Q(mat)
    else:
        # Scale by common denominator for mod rank
        denom = 1
        for row in mat:
            for val in row:
                if val.denominator > denom:
                    denom = denom * val.denominator // __import__('math').gcd(denom, val.denominator)
        mat_int = [[int(val * denom) for val in row] for row in mat]
        return exact_rank_mod(mat_int)

def comm_rank_at_cut(n, func, t):
    """Exact rank of communication matrix Comm_t(f) across cut L_t={0..t-1}, R_t={t..n-1}."""
    mat = []
    for xL in product((0, 1), repeat=t):
        row = []
        for xR in product((0, 1), repeat=n - t):
            row.append(Fraction(func(xL + xR)))
        mat.append(row)
    return exact_rank_Q(mat)

# Concrete Boolean functions
def f_AND(x): return 1 if all(x) else 0
def f_XOR(x): return sum(x) % 2
def f_MAJ(x): return 1 if sum(x) > len(x) // 2 else 0
def f_PAL(x):
    n = len(x)
    return 1 if all(x[i] == x[n - 1 - i] for i in range(n // 2)) else 0
def f_IP(x):
    m = len(x) // 2
    return sum(x[i] * x[m + i] for i in range(m)) % 2
def f_EQ(x):
    m = len(x) // 2
    return 1 if all(x[i] == x[m + i] for i in range(m)) else 0
def f_TRI4(x):
    # n=6: edges of K_4 ordered (01, 02, 03, 12, 13, 23). Output 1 iff triangle exists.
    e01, e02, e03, e12, e13, e23 = x
    return 1 if ((e01 and e02 and e12) or (e01 and e03 and e13) or
                 (e02 and e03 and e23) or (e12 and e13 and e23)) else 0
def f_3SAT_gadget(x):
    # 3-SAT gadget on n variables: (x0 v x1 v x2) ^ (~x0 v x2 v x3) ^ ...
    n = len(x)
    if n == 3:
        return 1 if (x[0] or x[1] or x[2]) else 0
    if n == 4:
        return 1 if ((x[0] or x[1] or x[2]) and ((1 - x[0]) or x[2] or x[3]) and (x[1] or (1 - x[2]) or (1 - x[3]))) else 0
    if n == 5:
        return 1 if ((x[0] or x[1] or x[4]) and ((1 - x[0]) or x[2] or (1 - x[4])) and (x[1] or (1 - x[2]) or x[3]) and ((1 - x[1]) or x[3] or (1 - x[4]))) else 0
    if n == 6:
        return 1 if ((x[0] or x[3] or x[4]) and ((1 - x[0]) or x[1] or x[5]) and (x[1] or (1 - x[3]) or x[2]) and ((1 - x[2]) or x[4] or (1 - x[5]))) else 0
    return 0

if __name__ == "__main__":
    print("=== Exact k=0 H_red ranks and max cut communication ranks ===")
    for n in [3, 4, 5, 6]:
        print(f"\n--- n = {n} ---")
        funcs = [
            ("AND", f_AND),
            ("XOR", f_XOR),
            ("MAJ", f_MAJ),
            ("PAL", f_PAL),
            ("3SAT", f_3SAT_gadget),
        ]
        if n % 2 == 0:
            funcs.append(("IP", f_IP))
            funcs.append(("EQ", f_EQ))
        if n == 6:
            funcs.append(("TRI4", f_TRI4))
        for name, fn in funcs:
            f0 = fourier_coeffs(n, fn)
            rk0 = hankel_red_rank(f0, use_Q=(n <= 5))
            cuts = [comm_rank_at_cut(n, fn, t) for t in range(1, n)]
            print(f"  {name:5s}: rk0(H_red(f_0)) = {rk0:3d} | comm_ranks(cuts 1..{n-1}) = {cuts} | max_comm = {max(cuts)}")
