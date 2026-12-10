/-
  Axiom Audit: prints the exact Lean 4 kernel axioms used by every formalized theorem.
  Expected output: ONLY standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`)
  or empty — ZERO `sorryAx` and ZERO custom axioms!
-/
import MathFormalization

-- 1. Minimal Split-Atom Subset Lemma + Sharpness
#print axioms MathFormalization.MinimalSplitAtom.minimal_split_atom_subset
#print axioms MathFormalization.MinimalSplitAtom.basisSet_allSplit
#print axioms MathFormalization.MinimalSplitAtom.basisSet_tight

-- 2. Exact SL_2(Z) Local Diagonalization (CommRing & Int)
#print axioms MathFormalization.SL2Diagonalization.det_matL
#print axioms MathFormalization.SL2Diagonalization.matL_mul_matLInv
#print axioms MathFormalization.SL2Diagonalization.matLInv_mul_matL
#print axioms MathFormalization.SL2Diagonalization.sl2_single_diagonalization
#print axioms MathFormalization.SL2Diagonalization.sl2_kronecker_diagonalization
#print axioms MathFormalization.SL2Diagonalization.int_T_kron_two_eq_parity
#print axioms MathFormalization.SL2Diagonalization.int_diag_entry_ne_zero
#print axioms MathFormalization.SL2Diagonalization.sl2_Z_parity_and_dcnf_diagonalization

-- 3. Alternation-Depth Sum Bound, Vertex-Separator Sum Bound, Anti-Naturality No-Go
#print axioms MathFormalization.EulerAndAlternation.oddPowSum_exact
#print axioms MathFormalization.EulerAndAlternation.alternation_depth_sum_bound
#print axioms MathFormalization.EulerAndAlternation.vertex_separator_sum_bound
#print axioms MathFormalization.EulerAndAlternation.anti_naturality_xor_subadditivity_nogo

-- 4. Stutter-Free Inversion vs Cut-Alternation Inequality
#print axioms MathFormalization.StutterFreeInversion.altCount_mul_succ_le_two_mul_cutInvCount
#print axioms MathFormalization.StutterFreeInversion.altCount_mul_succ_le_two_mul_invCount
#print axioms MathFormalization.StutterFreeInversion.stutterFree_invCount_zero_iff

-- 5. Girth-10 Stallings Parallel-Path Collapse Core (2-Step Local Obstructions)
#print axioms MathFormalization.StallingsCollapse.typeT_two_step_impossible
#print axioms MathFormalization.StallingsCollapse.typeT_step1_no_shared_clause
#print axioms MathFormalization.StallingsCollapse.typeS_no_escape_step
