"""Finite-d (d = 2, 4, 6, 8) Haar-random traceless involution Monte Carlo
verification of our exact 1/d^{2g} Weingarten genus expansion.

Tests BOTH:
1. Unitary ensemble U(d): g_i = U_i D U_i^* (U_i ~ Haar(U(d))), comparing Monte Carlo
   estimates with exact Weingarten rational functions for:
   - K4 minimal witness [g1, g2] = -1/(d^2 - 1) (g = 1)
   - Mermin-Peres K3,3 minimal witness (g1 g2 g3)^2 = (d^2+1)/(d^2-1)^2 (g = 1)
   - Petersen 12-letter reduced witness (6 vars, g = 2):
     (2 d^4 - 5 d^2 - 1)/(d^2 - 1)^5 = 2 d^{-6} + O(d^{-8})
   - K4 full moment diff E[(1/d) Tr(H_K4(SAT)^4 - H_K4(UNSAT)^4)] (palindromic)
2. Orthogonal ensemble O(d): g_i = O_i D O_i^T (O_i ~ Haar(O(d))), measuring
   non-orientable 1/d^{2 - chi} scaling empirically.
"""

import numpy as np


def sample_haar_involution_unitary(d, n_vars, rng):
    """Sample n_vars independent d x d Haar-random U(d)-conjugated traceless involutions."""
    assert d % 2 == 0
    diag = np.array([1.0] * (d // 2) + [-1.0] * (d // 2), dtype=np.complex128)
    out = []
    for _ in range(n_vars):
        Z = rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))
        Q, R = np.linalg.qr(Z)
        ph = np.diag(R)
        ph = ph / np.abs(ph)
        U = Q * ph[None, :]
        # g = U @ diag(D) @ U^*
        g = (U * diag[None, :]) @ U.conj().T
        out.append(g)
    return out


def sample_haar_involution_orthogonal(d, n_vars, rng):
    """Sample n_vars independent d x d Haar-random O(d)-conjugated traceless involutions."""
    assert d % 2 == 0
    diag = np.array([1.0] * (d // 2) + [-1.0] * (d // 2), dtype=np.float64)
    out = []
    for _ in range(n_vars):
        Z = rng.standard_normal((d, d))
        Q, R = np.linalg.qr(Z)
        sgn = np.sign(np.diag(R))
        sgn[sgn == 0] = 1.0
        O = Q * sgn[None, :]
        g = (O * diag[None, :]) @ O.T
        out.append(g)
    return out


def eval_word_trace(gs, word):
    M = gs[word[0]]
    for idx in word[1:]:
        M = M @ gs[idx]
    return np.trace(M).real / M.shape[0]


def k4_hamiltonian_pal(gs, signs):
    # K4 clauses: (0,1,2), (0,3,4), (1,3,5), (2,4,5)
    clauses = [(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)]
    d = gs[0].shape[0]
    I = np.eye(d, dtype=gs[0].dtype)
    H = np.zeros((d, d), dtype=gs[0].dtype)
    for (a, b, c), s in zip(clauses, signs):
        w = gs[a] @ gs[b] @ gs[c]
        W = 0.5 * (w + w.conj().T)
        H += 0.5 * (I - s * W)
    return H


def main():
    rng = np.random.default_rng(2026)

    print("=== 1. Unitary Ensemble U(d): Exact Weingarten vs Monte Carlo ===\n")
    # Words to test (0-indexed variables):
    # 1. [g0, g1] (K4 min witness, g=1): exact = -1 / (d^2 - 1)
    # 2. (g0 g1 g2)^2 (K3,3 min witness, g=1): exact = (d^2 + 1) / (d^2 - 1)^2
    # 3. Petersen 12-letter reduced witness (6 vars, g=2): [0,1,2,3,4,0,2,5,1,4,5,3],
    #    exact = (2 d^4 - 5 d^2 - 1) / (d^2 - 1)^5 = 2 d^{-6} + O(d^{-8})
    # 4. K4 full H_SAT^4 - H_UNSAT^4 (palindromic): exact = (48 d^8 - 120 d^6 + 528 d^4 - 768 d^2 - 384) / (128 (d^2-1)^5)
    words = [
        ("K4 min [g0,g1] (g=1)", [0, 1, 0, 1], lambda d: -1.0 / (d**2 - 1)),
        ("K3,3 min (g0g1g2)^2 (g=1)", [0, 1, 2, 0, 1, 2], lambda d: (d**2 + 1) / (d**2 - 1)**2),
        ("Petersen 12-let (g=2)", [0, 1, 2, 3, 4, 0, 2, 5, 1, 4, 5, 3], lambda d: (2*d**4 - 5*d**2 - 1) / (d**2 - 1)**5),
    ]
    exact_k4_pal = lambda d: (48*d**8 - 120*d**6 + 528*d**4 - 768*d**2 - 384) / (128 * (d**2 - 1)**5)

    for d in [2, 4, 6, 8]:
        n_trials = 12000 if d <= 4 else 4000
        vals = {name: np.empty(n_trials) for name, _, _ in words}
        k4_diffs = np.empty(n_trials)
        for t in range(n_trials):
            gs = sample_haar_involution_unitary(d, 6, rng)
            for name, w, _ in words:
                vals[name][t] = eval_word_trace(gs, w)
            # Paired SAT vs UNSAT on the SAME random involutions
            H_sat = k4_hamiltonian_pal(gs, [1, 1, 1, 1])
            H_uns = k4_hamiltonian_pal(gs, [-1, 1, 1, 1])
            H2_sat = H_sat @ H_sat
            H2_uns = H_uns @ H_uns
            t4_sat = np.sum(H2_sat * H2_sat.T).real / d
            t4_uns = np.sum(H2_uns * H2_uns.T).real / d
            k4_diffs[t] = t4_sat - t4_uns

        print(f"--- d = {d} ({n_trials} Haar U({d}) samples) ---")
        for name, _, exact_fn in words:
            mean = vals[name].mean()
            se = vals[name].std(ddof=1) / np.sqrt(n_trials)
            ex = exact_fn(d)
            z = (mean - ex) / se if se > 0 else 0.0
            print(f"  {name:<28}: MC = {mean:+.6f} +/- {se:.6f} | Exact = {ex:+.6f} (z = {z:+.2f})")
        mean_k4 = k4_diffs.mean()
        se_k4 = k4_diffs.std(ddof=1) / np.sqrt(n_trials)
        ex_k4 = exact_k4_pal(d)
        z_k4 = (mean_k4 - ex_k4) / se_k4 if se_k4 > 0 else 0.0
        print(f"  {'K4 pal SAT-UNSAT (k=4)':<28}: MC = {mean_k4:+.6f} +/- {se_k4:.6f} | Exact = {ex_k4:+.6f} (z = {z_k4:+.2f})")
        print()

    print("=== 2. Orthogonal Ensemble O(d) Comparison (Non-Orientable Surfaces) ===\n")
    for d in [2, 4, 6, 8]:
        n_trials = 4000
        v_comm = np.empty(n_trials)
        v_mp = np.empty(n_trials)
        for t in range(n_trials):
            gs = sample_haar_involution_orthogonal(d, 3, rng)
            v_comm[t] = eval_word_trace(gs, [0, 1, 0, 1])
            v_mp[t] = eval_word_trace(gs, [0, 1, 2, 0, 1, 2])
        print(f"  O({d}): [g0,g1] = {v_comm.mean():+.5f} +/- {v_comm.std()/np.sqrt(n_trials):.5f} | "
              f"(g0g1g2)^2 = {v_mp.mean():+.5f} +/- {v_mp.std()/np.sqrt(n_trials):.5f} "
              f"(scaled by d: {d*v_mp.mean():+.4f})")


if __name__ == "__main__":
    main()
