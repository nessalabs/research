# Topological and Algebraic Barriers for Sparse CSPs in $\mathbb{C}[\mathbb{Z}_2^{*n}]$

This directory contains two companion research manuscripts, their pure-Lean 4.36.0 machine-verified helper lemmas (zero Mathlib, zero `sorry`s, zero custom axioms), and reproducible Python verification scripts.

---

## Papers

### Paper 1 — *The Topological Genus Barrier for Higher-Order Free Probability on 3-XOR-SAT and Its 4-Clause 3-SAT Encoding*
- **LaTeX Source (arXiv-ready):** [`papers/01-genus-barrier/genus-barrier.tex`](papers/01-genus-barrier/genus-barrier.tex)
- **Readable Markdown:** [`papers/01-genus-barrier/genus-barrier.md`](papers/01-genus-barrier/genus-barrier.md)
- **Summary:** Combines surface-genus commutator-length identities (Culler 1981; Cohn–Lempel 1972) and unitary Weingarten expansions (Collins–Śniady 2006; Magee–Puder 2019) with a new **Girth-10 Stallings Parallel-Path Collapse Theorem** to prove:
  1. **Universal Multi-Use Genus Barrier:** For every linear 3-uniform hypergraph $\Phi$ with bipartite Tanner girth $\ge 10$, every parity-contradiction word $W \in K_{\mathrm{all}}(\Phi) \cap [\mathbb{Z}_2^{*n}, \mathbb{Z}_2^{*n}]$ ($S(W) \neq \emptyset$) satisfies $g_{\min}(W) = \operatorname{cl}_{\mathbb{Z}_2^{*n}}(W) \ge \lceil (d_{\mathrm{dual}}(\Phi) + 6) / 12 \rceil$.
  2. **Sharp Girth-8 vs. Girth-10 Phase Transition:** The cubic Prism family $P_k = C_k \square K_2$ ($k \ge 4$) has Tanner girth $8$ and $d_{\mathrm{dual}}(P_k) = 2k = \frac{2}{3}n$, yet admits an explicit genus-$1$ commutator witness.
  3. **Linear-Order Topological Blindness:** Formal $1/d^{2g}$ Laurent coefficients of every moment of $H_\Phi(s)$ (both 3-XOR-SAT and its 4-clause palindromic 3-SAT encoding) agree identically between SAT and UNSAT through genus $g < \lceil (d_{\mathrm{dual}}(\Phi)+6)/12 \rceil = \Omega(n)$ (fixed-$n,k$, $d \to \infty$).
  4. **Quadratic Commutator-Filling Area:** On $d$-regular Tseitin expanders ($d = O(1)$, $h(G) = \omega(n^{-1/2})$), every single-use contradiction word requires van Kampen area $\operatorname{Area}_{\mathrm{comm}}(W) = \Omega(h(G)^2 n^2)$, separating expansion-driven area from girth-driven genus (2D hexagonal torus: $\operatorname{cl} = \Theta(n)$ vs. minimum $\operatorname{Area} = O(n \log n)$ via convex drawings).

### Paper 2 — *Multi-Cut Hankel-Rank Lower Bounds in the Free Projection Algebra via Ramanujan Hypergraphs and Partition Rank*
- **LaTeX Source (arXiv-ready):** [`papers/02-multicut-hankel-rank/multicut-hankel-rank.tex`](papers/02-multicut-hankel-rank/multicut-hankel-rank.tex)
- **Readable Markdown:** [`papers/02-multicut-hankel-rank/multicut-hankel-rank.md`](papers/02-multicut-hankel-rank/multicut-hankel-rank.md)
- **Summary:** Studies stutter-free free-monoid Hankel rank $R(\tilde{f}) = \operatorname{rank}(H_{\mathrm{nc}}(\tilde{f}))$ over the commutator coset $\tilde{f}_0 + \mathfrak{c}_n \subset \mathbb{C}[\mathbb{Z}_2^{*n}]$:
  1. **Tight Single-Cut Alternation-Depth Stability:** $\operatorname{rank}(\operatorname{Comm}_{A,B}(f)) \le \sum_{j=0}^b R^{2j+1}$, sharp via $(2b+1)$-Chained Equality, forcing super-polynomial rank up to inversion filtration $k = o(n^2/\log^2 n)$.
  2. **Sharp Expander Counterexample ($f_{\mathrm{3M}}$):** Simultaneous $2^{\Omega(n)}$ communication rank across *every* balanced cut does not force super-polynomial Hankel rank: $f_{\mathrm{3M}}$ has $2^{\Omega(n)}$ rank on every balanced cut yet admits a multilinear lift of rank $R \le 11n - 5 = O(n)$ covered by $M = 7$ cuts.
  3. **Unconditional Multi-Cut Lower Bounds up to $M = \Theta(\sqrt{\log n})$:** Combining an $M$-cut Hadamard-automaton decomposition, a minimal split-atom lemma, unimodular $\mathrm{SL}_2(\mathbb{Z})$ diagonalization over $\mathbb{C}$ with Naslund's partition-rank theorem (2020), and explicit $k$-walk non-bipartite LPS Ramanujan hypergraphs $H_k(G)$ gives $2^{\Omega(n/(2b+1))}$ bounds for every constant $M \ge 2$ (including explicit 3-SAT at $M = 3$) and $2^{n^{\Omega(1)}}$ bounds up to $M = c\sqrt{\log_2 n}$ ($c < 1/\sqrt{3}$).

---

## Lean 4.36.0 Machine Verification (`lean/`)

Built in **pure Lean 4.36.0** (zero Mathlib dependencies, zero `sorry`s, zero custom axioms). All **21 audited theorems/lemmas** across 5 modules depend strictly on standard Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Module | Audited Theorems / Lemmas | Paper |
| :--- | :--- | :--- |
| [`MathFormalization/StallingsCollapse.lean`](lean/MathFormalization/StallingsCollapse.lean) | `typeT_two_step_impossible`, `typeT_step1_no_shared_clause`, `typeS_no_escape_step` | Paper 1 (Thm 4.1) |
| [`MathFormalization/MinimalSplitAtom.lean`](lean/MathFormalization/MinimalSplitAtom.lean) | `minimal_split_atom_subset`, `basisSet_allSplit`, `basisSet_tight` | Paper 2 (Lem 4.2) |
| [`MathFormalization/SL2Diagonalization.lean`](lean/MathFormalization/SL2Diagonalization.lean) | `det_matL`, `matL_mul_matLInv`, `matLInv_mul_matL`, `sl2_single_diagonalization`, `sl2_kronecker_diagonalization`, `int_T_kron_two_eq_parity`, `int_diag_entry_ne_zero`, `sl2_Z_parity_and_dcnf_diagonalization` | Paper 2 (Lem 4.3) |
| [`MathFormalization/EulerAndAlternation.lean`](lean/MathFormalization/EulerAndAlternation.lean) | `oddPowSum_exact`, `alternation_depth_sum_bound`, `vertex_separator_sum_bound`, `anti_naturality_xor_subadditivity_nogo` | Paper 2 (Thm 2.1) |
| [`MathFormalization/StutterFreeInversion.lean`](lean/MathFormalization/StutterFreeInversion.lean) | `altCount_mul_succ_le_two_mul_cutInvCount`, `altCount_mul_succ_le_two_mul_invCount`, `stutterFree_invCount_zero_iff` | Paper 2 (Thm 2.1) |

### Reproduce Lean 4 Build & Axiom Audit
```bash
cd maths/lean
lake clean && lake build && lake env lean AxiomAudit.lean
```

---

## Reproducible Python Verification (`experiments/`)

Requires Python 3.10+ with `numpy` and `scipy`. Run the entire suite with one command:

```bash
python3 maths/experiments/run_all.py
```

Or run individual scripts:
- **Paper 1:**
  - `genus_exact_weingarten.py` — Exact rational $U(d)$ Weingarten functions (including $K_4$ 3-XOR/3-SAT moment difference and the 12-letter reduced Petersen witness).
  - `genus_ribbon_and_expanders.py` — Exhaustive BFS verification of Girth-10 Stallings parallel-path collapse + Table 1 benchmarks (explicit Prism $P_6$ genus-1 and Petersen genus-2 witnesses).
  - `genus_finite_d_mc.py` — Finite-$d$ ($d \in \{2,4,6,8\}$) Haar $U(d)$ and $O(d)$ Monte Carlo checks.
  - `dehn_commutator_area.py` — Exact van Kampen commutator-filling area and Cohn–Lempel genus across expanders and 2D hexagonal tori.
- **Paper 2:**
  - `commutator_rank_full_audit.py` (with helper `commutator_rank_exp.py`) — Exact rational Hankel-rank audit & Chained-Equality tightness.
  - `multicut_algebra_exp.py` — Multi-cut rank spectra and $f_{\mathrm{3M}}$ expander collapse ($K_{3,3}$, Wagner $M_8$).
  - `verify_multicut_theorems.py` — Verification of separator, DFA Hadamard-automaton, and Venn-atom bounds.
  - `multiparty_tensor_exp.py` — Exhaustive split-atom lemma, $\mathrm{SL}_2(\mathbb{Z})$ diagonalization, and Paley expander path counting.
  - `verify_multiparty_theorems.py` — Explicit simple Margulis–Gabber–Galil induced matching & partition-rank verification.

---

## Citation

```bibtex
@misc{panthee2026genus,
  title  = {The Topological Genus Barrier for Higher-Order Free Probability on 3-XOR-SAT and 3-SAT},
  author = {Saurav Panthee},
  year   = {2026},
  url    = {https://github.com/nessalabs/research}
}

@misc{panthee2026multicut,
  title  = {Multi-Cut Hankel-Rank Lower Bounds in the Free Projection Algebra via Ramanujan Hypergraphs and Partition Rank},
  author = {Saurav Panthee},
  year   = {2026},
  url    = {https://github.com/nessalabs/research}
}
```
