# The Topological Genus Barrier for Higher-Order Free Probability on 3-XOR-SAT and Its 4-Clause 3-SAT Encoding

**Saurav Panthee** — December 2026  
*LaTeX source:* [`genus-barrier.tex`](genus-barrier.tex) · *Lean 4 proofs:* [`../../lean/MathFormalization/StallingsCollapse.lean`](../../lean/MathFormalization/StallingsCollapse.lean) · *Python scripts:* [`../../experiments/`](../../experiments/)

---

## Abstract

We establish a sharp topological barrier against random-matrix and higher-order free-probability relaxations of sparse 3-XOR-SAT and its 4-clause palindromic 3-SAT encoding. Embedding Boolean variables as $d \times d$ Haar-random traceless involutions $g_i = U_i D U_i^*$ ($g_i^2 = I_d$) in the free product group $G_n = \mathbb{Z}_2^{*n}$, we combine surface-genus characterizations of commutator length (Culler 1981; Cohn–Lempel 1972) and unitary Weingarten genus expansions (Collins–Śniady 2006; Magee–Puder 2019) with a new **Stallings Parallel-Path Collapse Theorem**.

Our main results are fourfold:

1. **Universal Multi-Use Genus Barrier (Tanner Girth $\ge 10$):** For any linear 3-uniform hypergraph $\Phi = (V,\mathcal{E})$ whose bipartite Tanner graph $T(\Phi)$ has girth at least $10$ (equivalently, Berge girth $\ge 5$), *every* parity-contradiction word $W \in K_{\mathrm{all}}(\Phi) \cap [G_n, G_n]$ with non-empty odd clause support $S(W) \neq \emptyset$ (of arbitrary length, allowing unlimited clause repetitions and variable permutations) satisfies
   $$g_{\min}(W) = \operatorname{cl}_{\mathbb{Z}_2^{*n}}(W) \ge \left\lceil \frac{d_{\mathrm{dual}}(\Phi)+6}{12} \right\rceil.$$
2. **Sharp Girth-$8$ vs. Girth-$10$ Phase Transition:** The girth-$10$ hypothesis is best possible: the cubic Prism family $P_k = C_k \square K_2$ ($k \ge 4$) has Tanner girth $8$ and linear dual distance $d_{\mathrm{dual}}(P_k) = 2k = \frac{2}{3}n$, yet admits an explicit parity-contradiction witness with $g_{\min}(P_k) = \operatorname{cl}_{G_n}(P_k) = 1$ for all $k$.
3. **Linear-Order Topological Blindness in the $1/d^{2g}$ Genus Expansion:** On girth-$\ge 10$ families with $d_{\mathrm{dual}}(\Phi) = \Omega(n)$ (including every connected cubic graph of girth $\ge 5$), every moment $\mathbb{E}[\frac{1}{d}\operatorname{Tr}(H_\Phi(s)^k)]$ of both the 3-XOR-SAT Hamiltonian and its 4-clause palindromic 3-SAT encoding has identical formal $d^{-2g}$ Laurent coefficients between satisfiable and unsatisfiable sign assignments through genus $g < \lceil(d_{\mathrm{dual}}(\Phi)+6)/12\rceil = \Omega(n)$. For fixed $n$ and $k$, the moment discrepancy is $O_{n,k}(d^{-2\lceil(d_{\mathrm{dual}}(\Phi)+6)/12\rceil})$ as $d \to \infty$ (with uncontrolled $(n,k)$-dependent constants; nothing is implied for $d = \mathrm{poly}(n)$).
4. **Quadratic Commutator-Filling Area on Expanders:** On any $d$-regular Tseitin expander with $d = O(1)$ and Cheeger constant $h(G) = \omega(n^{-1/2})$ ($n = |E|$), every single-use Tseitin contradiction word requires van Kampen commutator-filling area $\operatorname{Area}_{\mathrm{comm}}(W) = \Omega(h(G)^2 n^2)$, separating expansion-driven area from girth-driven genus (on the graph-girth-$6$, Tanner-girth-$12$ 2D hexagonal torus, $\operatorname{cl} = \Theta(n)$ while minimum $\operatorname{Area} = O(n \log n)$ via convex drawings).

Three local 2-step girth-$10$ Stallings collapse helper lemmas (`typeT_two_step_impossible`, `typeT_step1_no_shared_clause`, and `typeS_no_escape_step`) are machine-verified in Lean 4.36.0 with zero `sorry`s and zero custom axioms; the main theorems are proved analytically.

---

## Key Results & Benchmarks

### Benchmark Summary (Table 1)

| Instance | Clauses $m$ | Tanner Girth | $d_{\mathrm{dual}}$ | Max Flips/Seg | Universal LB | Upper Bound on $g_{\min}$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| $K_4$ | 4 | 6 | 4 | 4 | 1 | 1 |
| Fano $PG(2,2)$ | 7 | 6 | 4 | 6 | 1 | 1 |
| Mermin–Peres $K_{3,3}$ | 6 | 8 | 6 | 6 | 1 | 1 |
| Prism $P_6$ | 12 | 8 | 12 | 12 | 1 | 1 |
| **Petersen** | 10 | **10** | 10 | **2** | 2 | 2 |
| **Heawood** | 14 | **12** | 14 | **2** | 2 | 3 |
| **McGee** | 24 | **14** | 24 | **2** | 3 | 10 |
| **Tutte–Coxeter** | 30 | **16** | 30 | **2** | 3 | 12 |

### Exact Weingarten Verification Highlights
- Full $K_4$ SAT–UNSAT moment difference at $k=4$: $\frac{3}{8}d^{-2} + O(d^{-4})$ (palindromic 3-XOR) and $\frac{3}{16}d^{-2} + O(d^{-4})$ (4-clause palindromic 3-SAT).
- Explicit 12-letter (6-variable) reduced Petersen witness $W_{\mathrm{Pet}} = g_1 g_2 g_3 g_4 g_5 g_1 g_3 g_6 g_2 g_5 g_6 g_4$ ($g_{\min} = 2$):
  $$\mathbb{E}\!\left[\frac{1}{d}\operatorname{Tr}(W_{\mathrm{Pet}})\right] = \frac{2d^4 - 5d^2 - 1}{(d^2 - 1)^5} = 2 d^{-6} + O(d^{-8}),$$
  showing extra genus-$2$ cancellation strictly below the $O(d^{-4})$ bound of Proposition 3.1.

For complete proofs, formal definitions, remarks on the non-orientable $O(d)$ ensemble, and the full bibliography, see [`genus-barrier.tex`](genus-barrier.tex).
