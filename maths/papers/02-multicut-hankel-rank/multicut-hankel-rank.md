# Multi-Cut Hankel-Rank Lower Bounds in the Free Projection Algebra via Ramanujan Hypergraphs and Partition Rank

**Saurav Panthee** — December 2026  
*LaTeX source:* [`multicut-hankel-rank.tex`](multicut-hankel-rank.tex) · *Lean 4 proofs:* [`../../lean/MathFormalization/`](../../lean/MathFormalization/) · *Python scripts:* [`../../experiments/`](../../experiments/)

---

## Abstract

We study algebraic branching program (ABP) complexity of Boolean functions inside the non-commutative **free projection algebra** $\mathcal{I}_n(\mathbb{C}) := \mathbb{C}\langle P_1,\dots,P_n\rangle / \langle P_i^2 - P_i\rangle \cong \mathbb{C}[\mathbb{Z}_2^{*n}]$ ($g_i := 1 - 2P_i$, $g_i^2 = 1$). Minimizing the stutter-free free-monoid Hankel rank $R(\tilde{f}) := \operatorname{rank}(H_{\mathrm{nc}}(\tilde{f}))$ over the commutator coset $\tilde{f}_0 + \mathfrak{c}_n$ ($\mathfrak{c}_n = \ker(\pi_{\mathrm{ab}}: \mathbb{C}[\mathbb{Z}_2^{*n}] \twoheadrightarrow \mathbb{C}[\mathbb{Z}_2^n])$) captures commutative Boolean ABP width up to an $O(n)$ factor, whereas fixing $\tilde{f} = \tilde{f}_0$ recovers Nisan's non-commutative ABP rank (Nisan 1991).

We chart the multi-cut transition between these extremes:

1. **Tight Alternation-Depth Rank Stability:** Across any single cut $(A,B)$ where every word in $\operatorname{supp}(\tilde{f})$ switches from $B$ to $A$ at most $b$ times, $\operatorname{rank}(\operatorname{Comm}_{A,B}(f)) \le \sum_{j=0}^b R^{2j+1}$, giving $R \ge (\frac{3}{4}\operatorname{rank}(\operatorname{Comm}_{A,B}(f)))^{1/(2b+1)}$ (an algebraicization of Alon–Maass 1988 into $\mathbb{C}[\mathbb{Z}_2^{*n}]$), and the exponent $\frac{1}{2b+1}$ is asymptotically sharp via $(2b+1)$-Chained Equality. Across the stutter-free inversion filtration $\mathcal{F}_k^{\operatorname{inv}}(\mathfrak{c}_n)$, this forces super-polynomial rank up to $k = o(n^2/\log^2 n)$.
2. **Sharp Expander Counterexample ($f_{\mathrm{3M}}$):** Simultaneous $2^{\Omega(n)}$ communication rank across *every* balanced cut does *not* imply super-polynomial Hankel rank: on any 3-regular expander decomposed into three perfect matchings $M_1 \cup M_2 \cup M_3$, the function $f_{\mathrm{3M}} = \mathrm{PAL}_{M_1} \vee \mathrm{PAL}_{M_2} \vee \mathrm{PAL}_{M_3}$ has $\operatorname{rank}(\operatorname{Comm}_{A,B}(f_{\mathrm{3M}})) \ge 2^{\Omega(n)}$ across every balanced cut, yet admits a multilinear lift of exact Hankel rank $R(\tilde{f}_{\mathrm{3M}}) \le 11n - 5 = O(n)$ covered by $M = 7$ cuts.
3. **Multi-Cut Lower Bounds up to $M = \Theta(\sqrt{\log n})$ Cuts:** Combining an $M$-cut Hadamard-automaton decomposition, a minimal split-atom lemma ($2 \le d \le M$), a unimodular $\mathrm{SL}_2(\mathbb{Z})$ local diagonalization over $\mathbb{C}$ invoking Naslund's partition-rank theorem (Naslund 2020), and an explicit $k$-walk non-bipartite Lubotzky–Phillips–Sarnak Ramanujan expander hypergraph $H_k(G)$ ($n = q(q^2-1)/2$, $\left(\frac{p}{q}\right) = 1$), we construct for each $M \ge 2$ an explicit degree-$M$ parity function $f_{H_M(G)}$ and an explicit anti-monotone $M$-CNF formula $\Phi_{H_M(G)}$ (including explicit 3-SAT at $M = 3$) whose finite-support lifts in $\mathbb{C}[\mathbb{Z}_2^{*n}]$ covered by $M$ cuts satisfy
   $$R(\tilde{f}) \ge \frac{1}{(2b+2)(2b+3)^{M-1}}\!\left(\frac{3}{4M}\, 2^m\right)^{\!\frac{1}{2b+1}}, \qquad m \ge \frac{\alpha^{3M-2}}{2^{3M^2 + O(M\log M)}}\, n,$$
   yielding $2^{\Omega(n/(2b+1))}$ lower bounds for every constant $M \ge 2$ and $2^{n^{\Omega(1)}}$ lower bounds up to $M = c\sqrt{\log_2 n}$ ($c < 1/\sqrt{3}$) cuts for $b = O(n^{1-3c^2-\varepsilon})$. Because $f_{H_M(G)}$ and $\Phi_{H_M(G)}$ are products of polynomially many constant-size factors (hence easy for unrestricted commutative ABPs), this separates the restricted $M$-cut, $b$-alternation lift model from general $\mathsf{DET}/\mathrm{poly}$.

Elementary combinatorial and algebraic helper lemmas (`MinimalSplitAtom.lean`, `SL2Diagonalization.lean`, `EulerAndAlternation.lean`, `StutterFreeInversion.lean`) are machine-verified in Lean 4.36.0 with zero `sorry`s and zero custom axioms; the main theorems are proved analytically.

---

## Verification Highlights
- **Exact rational audit of $f_{\mathrm{3M}}$:** $R(\tilde{f}_{\mathrm{3M}}) = 20$ on $K_{3,3}$ ($n=6$) and $R = 30$ on Wagner $M_8$ ($n=8$, vs. upper bound $11n-5=83$).
- **Exhaustive split-atom check:** Verified across all $7$ ($M=2$), $193$ ($M=3$), and $63{,}775$ ($M=4$) valid subsets $D \subseteq \{0,1\}^M$.
- **Explicit simple Margulis–Gabber–Galil expanders** (max degree $8$ after removing self-loops/multi-edges; $n = 100, 225, 400, 900$, $k=3$): zero stray hyperedges in $V(M')$ across $5$ sampled balanced $3$-partitions per $n$, with mean induced matching sizes $\bar{m} = 2.2, 3.6, 7.2, 15.8$ (minimums $2, 3, 6, 14$, giving $\operatorname{prank}_3^{\mathbb{C}} \ge 2^{14}$ on all $5$ sampled partitions at $n=900$).

For complete proofs, formal definitions, prior-art comparison (Alon–Maass 1988, Babai–Nisan–Szegedy 1992, Anderson et al. 2018, Lovett 2019, Naslund 2020, Brand–Kaski–Wang 2026), and the full bibliography, see [`multicut-hankel-rank.tex`](multicut-hankel-rank.tex).
