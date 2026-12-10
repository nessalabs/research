/-
  Expedition 4, Lemma 2: Exact SL_2(Z) Local Diagonalization of Parity & d-CNF Tensors.

  Over ANY commutative ring R (and instantiated over Int), let
    L = [[1, 0], [-1, 1]] ∈ SL_2(R)   (det L = 1, L⁻¹ = [[1, 0], [1, 1]]).
  We prove:
  1. `L_mul_Linv` & `Linv_mul_L`: L ∈ SL_2(R) with determinant 1.
  2. `applyL_ones` & `applyL_e1`: L · 1 = e_0 and L · e_1 = e_1.
  3. `sl2_single_diagonalization` (m = 1, any d ≥ 1):
       (L^{⊗ d})(1^{⊗ d} - c · e_1^{⊗ d})(y)
         = (if ∀ i, y i = false then 1 else 0) - c · (if ∀ i, y i = true then 1 else 0),
     which vanishes off-diagonal (whenever y is not constant) and equals `1` on `0^d`
     and `-c` on `1^d`.
  4. `sl2_kronecker_diagonalization` (any d ≥ 1, any m ≥ 1):
     For the m-fold Kronecker power `T_kron d m c`,
       ((L^{⊗ m})^{⊗ d} (T_kron d m c))(y)
         = if (∀ i, y i = y 0) then (-c)^{hammingWeight (y 0)} else 0.
  5. Over Int:
     - `T_kron d m 2` equals the exact parity tensor `(-1)^{∑_j ∏_i x_{i,j}}`,
     - `T_kron d m 1` equals the exact anti-monotone d-CNF tensor `∏_j (1 - ∏_i x_{i,j})`,
     - For every `c : Int` with `c ≠ 0` (in particular `c = 2` and `c = 1`),
       every diagonal entry `(-c)^{|x|}` is NONZERO!
-/

namespace MathFormalization.SL2Diagonalization

/-- Minimal self-contained Commutative Ring typeclass (zero external dependencies). -/
class CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg_self : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section RingOps

variable {R : Type} [CommRing R]

instance : Zero R := ⟨CommRing.zero⟩
instance : One R := ⟨CommRing.one⟩
instance : Add R := ⟨CommRing.add⟩
instance : Neg R := ⟨CommRing.neg⟩
instance : Sub R := ⟨fun a b => CommRing.add a (CommRing.neg b)⟩
instance : Mul R := ⟨CommRing.mul⟩

def rpow (a : R) : Nat → R
  | 0 => 1
  | n + 1 => rpow a n * a

theorem radd_assoc (a b c : R) : (a + b) + c = a + (b + c) := CommRing.add_assoc a b c
theorem radd_comm (a b : R) : a + b = b + a := CommRing.add_comm a b
theorem rzero_add (a : R) : (0 : R) + a = a := CommRing.zero_add a
theorem radd_zero (a : R) : a + (0 : R) = a := by rw [radd_comm, rzero_add]
theorem radd_neg (a : R) : a + (-a) = (0 : R) := CommRing.add_neg_self a
theorem rneg_add (a : R) : (-a) + a = (0 : R) := by rw [radd_comm, radd_neg]
theorem rmul_assoc (a b c : R) : (a * b) * c = a * (b * c) := CommRing.mul_assoc a b c
theorem rmul_comm (a b : R) : a * b = b * a := CommRing.mul_comm a b
theorem rone_mul (a : R) : (1 : R) * a = a := CommRing.one_mul a
theorem rmul_one (a : R) : a * (1 : R) = a := by rw [rmul_comm, rone_mul]
theorem rleft_distrib (a b c : R) : a * (b + c) = a * b + a * c := CommRing.left_distrib a b c
theorem rright_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [rmul_comm, rleft_distrib, rmul_comm c a, rmul_comm c b]

theorem radd_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => (-a) + x) h
  rw [← radd_assoc, ← radd_assoc, rneg_add, rzero_add, rzero_add] at h1
  exact h1

theorem rneg_zero : -(0 : R) = 0 := by
  apply radd_left_cancel (a := (0 : R))
  rw [radd_neg, rzero_add]

theorem rmul_zero (a : R) : a * (0 : R) = 0 := by
  apply radd_left_cancel (a := a * 0)
  rw [← rleft_distrib, rzero_add, radd_zero]

theorem rzero_mul (a : R) : (0 : R) * a = 0 := by rw [rmul_comm, rmul_zero]

theorem rmul_neg (a b : R) : a * (-b) = -(a * b) := by
  apply radd_left_cancel (a := a * b)
  rw [← rleft_distrib, radd_neg, rmul_zero, radd_neg]

theorem rneg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [rmul_comm, rmul_neg, rmul_comm]

theorem rneg_neg (a : R) : -(-a) = a := by
  apply radd_left_cancel (a := -a)
  rw [radd_neg, rneg_add]

theorem rsub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl

theorem rneg_add_distrib (a b : R) : -(a + b) = (-a) + (-b) := by
  apply radd_left_cancel (a := a + b)
  rw [radd_neg]
  symm
  calc (a + b) + ((-a) + (-b))
      = a + (b + ((-a) + (-b))) := radd_assoc _ _ _
    _ = a + ((b + (-b)) + (-a)) := by rw [radd_comm (-a) (-b), ← radd_assoc b (-b) (-a)]
    _ = a + (0 + (-a)) := by rw [radd_neg]
    _ = a + (-a) := by rw [rzero_add]
    _ = 0 := radd_neg a

theorem radd_add_add_comm (a b c e : R) : (a + b) + (c + e) = (a + c) + (b + e) := by
  calc (a + b) + (c + e)
      = a + (b + (c + e)) := radd_assoc a b (c + e)
    _ = a + ((b + c) + e) := by rw [← radd_assoc b c e]
    _ = a + ((c + b) + e) := by rw [radd_comm b c]
    _ = a + (c + (b + e)) := by rw [radd_assoc c b e]
    _ = (a + c) + (b + e) := (radd_assoc a c (b + e)).symm

private theorem ite_pos {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_neg {α : Type} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · contradiction
  · rfl

/-! ### 1. The Matrix `L = [[1, 0], [-1, 1]] ∈ SL_2(R)` -/

/-- `L = [[1, 0], [-1, 1]]` indexed by `Bool` (`false` = 0, `true` = 1). -/
def matL : Bool → Bool → R
  | false, false => 1
  | false, true  => 0
  | true,  false => -1
  | true,  true  => 1

/-- Inverse `L⁻¹ = [[1, 0], [1, 1]]`. -/
def matLInv : Bool → Bool → R
  | false, false => 1
  | false, true  => 0
  | true,  false => 1
  | true,  true  => 1

/-- Standard basis and all-ones vectors in `R^2`. -/
def vecOnes : Bool → R := fun _ => 1
def vecE0 : Bool → R := fun b => if b then 0 else 1
def vecE1 : Bool → R := fun b => if b then 1 else 0

/-- 2×2 matrix-vector multiplication `(M * v)(y) = M(y, 0)*v(0) + M(y, 1)*v(1)`. -/
def applyMat2 (M : Bool → Bool → R) (v : Bool → R) (y : Bool) : R :=
  M y false * v false + M y true * v true

/-- 2×2 matrix multiplication. -/
def mulMat2 (A B : Bool → Bool → R) (i j : Bool) : R :=
  A i false * B false j + A i true * B true j

/-- 2×2 determinant. -/
def det2 (M : Bool → Bool → R) : R :=
  M false false * M true true - M false true * M true false

theorem det_matL : det2 (R := R) matL = 1 := by
  simp only [det2, matL, rsub_eq_add_neg, rone_mul, rzero_mul, rneg_zero, radd_zero]

theorem matL_mul_matLInv (i j : Bool) :
    mulMat2 (R := R) matL matLInv i j = if i = j then 1 else 0 := by
  cases i <;> cases j <;>
    simp [mulMat2, matL, matLInv, rmul_one, rmul_zero, radd_zero, rzero_add, rneg_add]

theorem matLInv_mul_matL (i j : Bool) :
    mulMat2 (R := R) matLInv matL i j = if i = j then 1 else 0 := by
  cases i <;> cases j <;>
    simp [mulMat2, matL, matLInv, rmul_one, rmul_zero, radd_zero, rzero_add, radd_neg,
          rmul_neg, rneg_zero]

theorem applyL_ones (y : Bool) : applyMat2 (R := R) matL vecOnes y = vecE0 y := by
  cases y <;>
    simp [applyMat2, matL, vecOnes, vecE0, rmul_one, radd_zero, rneg_add]

theorem applyL_e1 (y : Bool) : applyMat2 (R := R) matL vecE1 y = vecE1 y := by
  cases y <;>
    simp [applyMat2, matL, vecE1, rmul_one, rmul_zero, radd_zero, rzero_add]

/-! ### 2. Finite Products & Sums over `Fin d → Bool` -/

/-- Prepend an element to a `Fin n`-indexed family (pure Lean 4, no Mathlib). -/
def finCons {α : Type} {n : Nat} (a : α) (f : Fin n → α) : Fin (n + 1) → α :=
  Fin.cases a f

/-- Product `∏_{i : Fin d} f i`. -/
def prodFin : (d : Nat) → (Fin d → R) → R
  | 0, _ => 1
  | d + 1, f => f 0 * prodFin d (fun i => f i.succ)

/-- Sum over all Boolean vectors `x : Fin d → Bool`. -/
def sumBoolFin : (d : Nat) → ((Fin d → Bool) → R) → R
  | 0, f => f Fin.elim0
  | d + 1, f =>
    sumBoolFin d (fun x => f (finCons false x)) +
    sumBoolFin d (fun x => f (finCons true x))

theorem sumBoolFin_add (d : Nat) (f g : (Fin d → Bool) → R) :
    sumBoolFin d (fun x => f x + g x) = sumBoolFin d f + sumBoolFin d g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sumBoolFin]
    rw [ih, ih]
    exact radd_add_add_comm _ _ _ _

theorem sumBoolFin_mul_left (d : Nat) (c : R) (f : (Fin d → Bool) → R) :
    sumBoolFin d (fun x => c * f x) = c * sumBoolFin d f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sumBoolFin]
    rw [ih, ih, ← rleft_distrib]

theorem sumBoolFin_neg (d : Nat) (f : (Fin d → Bool) → R) :
    sumBoolFin d (fun x => -(f x)) = -(sumBoolFin d f) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sumBoolFin]
    rw [ih, ih, ← rneg_add_distrib]

theorem sumBoolFin_sub (d : Nat) (f g : (Fin d → Bool) → R) :
    sumBoolFin d (fun x => f x - g x) = sumBoolFin d f - sumBoolFin d g := by
  simp only [rsub_eq_add_neg, sumBoolFin_add, sumBoolFin_neg]

/-! ### 3. Action of `L^{⊗ d}` on `d`-Mode Tensors -/

/-- Action of `L^{⊗ d}` on a `d`-mode tensor `T : (Fin d → Bool) → R`. -/
def applyTensorL (d : Nat) (T : (Fin d → Bool) → R) (y : Fin d → Bool) : R :=
  sumBoolFin d (fun x => prodFin d (fun i => matL (y i) (x i)) * T x)

/-- `L^{⊗ d}` factors exactly on rank-1 tensors `∏_i v_i(x_i)`. -/
theorem applyTensorL_rank1 (d : Nat) (v : Fin d → Bool → R) (y : Fin d → Bool) :
    applyTensorL d (fun x => prodFin d (fun i => v i (x i))) y =
      prodFin d (fun i => applyMat2 matL (v i) (y i)) := by
  induction d with
  | zero =>
    simp [applyTensorL, sumBoolFin, prodFin, rone_mul]
  | succ d ih =>
    simp only [applyTensorL, sumBoolFin, prodFin]
    have hstep : ∀ (b : Bool),
        sumBoolFin d (fun x =>
          (matL (y 0) (finCons b x 0) * prodFin d (fun i => matL (y i.succ) (finCons b x i.succ))) *
          (v 0 (finCons b x 0) * prodFin d (fun i => v i.succ (finCons b x i.succ)))) =
        (matL (y 0) b * v 0 b) *
          prodFin d (fun i => applyMat2 matL (v i.succ) (y i.succ)) := by
      intro b
      have hrew : (fun x : Fin d → Bool =>
          (matL (y 0) (finCons b x 0) * prodFin d (fun i => matL (y i.succ) (finCons b x i.succ))) *
          (v 0 (finCons b x 0) * prodFin d (fun i => v i.succ (finCons b x i.succ)))) =
        (fun x : Fin d → Bool =>
          (matL (y 0) b * v 0 b) *
          (prodFin d (fun i => matL (y i.succ) (x i)) * prodFin d (fun i => v i.succ (x i)))) := by
        funext x
        change (matL (y 0) b * prodFin d (fun i => matL (y i.succ) (x i))) *
               (v 0 b * prodFin d (fun i => v i.succ (x i))) = _
        calc (matL (y 0) b * prodFin d (fun i => matL (y i.succ) (x i))) *
             (v 0 b * prodFin d (fun i => v i.succ (x i)))
            = matL (y 0) b * (prodFin d (fun i => matL (y i.succ) (x i)) *
              (v 0 b * prodFin d (fun i => v i.succ (x i)))) := rmul_assoc _ _ _
          _ = matL (y 0) b * (v 0 b *
              (prodFin d (fun i => matL (y i.succ) (x i)) * prodFin d (fun i => v i.succ (x i)))) := by
              rw [← rmul_assoc (prodFin d _), rmul_comm (prodFin d _) (v 0 b), rmul_assoc]
          _ = (matL (y 0) b * v 0 b) *
              (prodFin d (fun i => matL (y i.succ) (x i)) * prodFin d (fun i => v i.succ (x i))) :=
              (rmul_assoc _ _ _).symm
      rw [hrew, sumBoolFin_mul_left]
      exact congrArg (fun z => (matL (y 0) b * v 0 b) * z)
        (ih (fun i => v i.succ) (fun i => y i.succ))
    rw [hstep false, hstep true, ← rright_distrib]
    rfl

/-- Indicator tensor `1^{⊗ d}` is identically `1`. -/
theorem prodFin_ones (d : Nat) (x : Fin d → Bool) :
    prodFin d (fun i => vecOnes (R := R) (x i)) = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [prodFin, vecOnes, rone_mul]
    exact ih (fun i => x i.succ)

/-- Indicator tensor `e_0^{⊗ d}` equals `1` iff all coordinates are `false`. -/
theorem prodFin_e0 (d : Nat) (x : Fin d → Bool) :
    prodFin d (fun i => vecE0 (R := R) (x i)) =
      if ∀ i : Fin d, x i = false then 1 else 0 := by
  induction d with
  | zero =>
    simp [prodFin]
  | succ d ih =>
    simp only [prodFin]
    rw [ih (fun i => x i.succ)]
    cases hx0 : x 0
    · simp only [vecE0, Bool.false_eq_true, ↓reduceIte, rone_mul]
      by_cases hrest : ∀ i : Fin d, x i.succ = false
      · have hall : ∀ i : Fin (d + 1), x i = false := Fin.cases hx0 hrest
        simp [hrest, hall]
      · have hnot : ¬ ∀ i : Fin (d + 1), x i = false := fun h => hrest (fun i => h i.succ)
        simp [hrest, hnot]
    · have hnot : ¬ ∀ i : Fin (d + 1), x i = false := by
        intro h; have := h 0; rw [hx0] at this; cases this
      simp [vecE0, rzero_mul, hnot]

/-- Indicator tensor `e_1^{⊗ d}` equals `1` iff all coordinates are `true`. -/
theorem prodFin_e1 (d : Nat) (x : Fin d → Bool) :
    prodFin d (fun i => vecE1 (R := R) (x i)) =
      if ∀ i : Fin d, x i = true then 1 else 0 := by
  induction d with
  | zero =>
    simp [prodFin]
  | succ d ih =>
    simp only [prodFin]
    rw [ih (fun i => x i.succ)]
    cases hx0 : x 0
    · have hnot : ¬ ∀ i : Fin (d + 1), x i = true := by
        intro h; have := h 0; rw [hx0] at this; cases this
      simp [vecE1, rzero_mul, hnot]
    · simp only [vecE1, ↓reduceIte, rone_mul]
      by_cases hrest : ∀ i : Fin d, x i.succ = true
      · have hall : ∀ i : Fin (d + 1), x i = true := Fin.cases hx0 hrest
        simp [hrest, hall]
      · have hnot : ¬ ∀ i : Fin (d + 1), x i = true := fun h => hrest (fun i => h i.succ)
        simp [hrest, hnot]

/-- Single-coordinate tensor `T_single d c = 1^{⊗ d} - c · e_1^{⊗ d}`. -/
def T_single (d : Nat) (c : R) (x : Fin d → Bool) : R :=
  1 - c * (if ∀ i : Fin d, x i = true then 1 else 0)

/--
**Exact `SL_2` Local Diagonalization (`m = 1`, any `CommRing R`):**
`(L^{⊗ d})(1^{⊗ d} - c · e_1^{⊗ d}) = e_0^{⊗ d} - c · e_1^{⊗ d}`.
-/
theorem sl2_single_diagonalization (d : Nat) (c : R) (y : Fin d → Bool) :
    applyTensorL d (T_single d c) y =
      (if ∀ i : Fin d, y i = false then 1 else 0) -
      c * (if ∀ i : Fin d, y i = true then 1 else 0) := by
  unfold applyTensorL T_single
  have hrew : (fun x : Fin d → Bool =>
      prodFin d (fun i => matL (y i) (x i)) *
        (1 - c * (if ∀ i : Fin d, x i = true then 1 else 0))) =
    (fun x : Fin d → Bool =>
      prodFin d (fun i => matL (y i) (x i)) * prodFin d (fun i => vecOnes (x i)) -
      c * (prodFin d (fun i => matL (y i) (x i)) * prodFin d (fun i => vecE1 (x i)))) := by
    funext x
    rw [prodFin_ones, prodFin_e1, rsub_eq_add_neg, rsub_eq_add_neg, rleft_distrib, rmul_neg]
    congr 2
    rw [← rmul_assoc, rmul_comm (prodFin d _) c, rmul_assoc]
  rw [hrew, sumBoolFin_sub, sumBoolFin_mul_left]
  have h1 := applyTensorL_rank1 d (fun _ => vecOnes (R := R)) y
  have h2 := applyTensorL_rank1 d (fun _ => vecE1 (R := R)) y
  unfold applyTensorL at h1 h2
  rw [h1, h2]
  have h1' : prodFin d (fun i => applyMat2 matL vecOnes (y i)) =
      prodFin d (fun i => vecE0 (R := R) (y i)) := by
    congr 1; funext i; exact applyL_ones (y i)
  have h2' : prodFin d (fun i => applyMat2 matL vecE1 (y i)) =
      prodFin d (fun i => vecE1 (R := R) (y i)) := by
    congr 1; funext i; exact applyL_e1 (y i)
  rw [h1', h2', prodFin_e0, prodFin_e1]

/--
Diagonal evaluation of `sl2_single_diagonalization` for `d ≥ 1`:
vanishes off-diagonal, equals `1` on `0^d`, and equals `-c` on `1^d`.
-/
theorem sl2_single_diagonal_entry {d : Nat} (hd : 1 ≤ d) (c : R) (y : Fin d → Bool) :
    applyTensorL d (T_single d c) y =
      if ∀ i : Fin d, y i = y ⟨0, hd⟩ then
        if y ⟨0, hd⟩ then -c else 1
      else 0 := by
  rw [sl2_single_diagonalization]
  by_cases hconst : ∀ i : Fin d, y i = y ⟨0, hd⟩
  · rw [ite_pos hconst]
    cases hy0 : y ⟨0, hd⟩
    · have hallF : ∀ i : Fin d, y i = false := fun i => (hconst i).trans hy0
      have hnotT : ¬ ∀ i : Fin d, y i = true := by
        intro h; have := h ⟨0, hd⟩; rw [hy0] at this; cases this
      rw [ite_pos hallF, ite_neg hnotT, rmul_zero, rsub_eq_add_neg, rneg_zero, radd_zero]
      rfl
    · have hallT : ∀ i : Fin d, y i = true := fun i => (hconst i).trans hy0
      have hnotF : ¬ ∀ i : Fin d, y i = false := by
        intro h; have := h ⟨0, hd⟩; rw [hy0] at this; cases this
      rw [ite_neg hnotF, ite_pos hallT, rmul_one, rsub_eq_add_neg, rzero_add]
      rfl
  · rw [ite_neg hconst]
    have hnotF : ¬ ∀ i : Fin d, y i = false := by
      intro h; apply hconst; intro i; rw [h i, h ⟨0, hd⟩]
    have hnotT : ¬ ∀ i : Fin d, y i = true := by
      intro h; apply hconst; intro i; rw [h i, h ⟨0, hd⟩]
    rw [ite_neg hnotF, ite_neg hnotT, rmul_zero, rsub_eq_add_neg, rneg_zero, rzero_add]

/-! ### 4. Full `m`-Fold Kronecker Power `(L^{⊗ m})^{⊗ d}` -/

/-- Hamming weight `|x|` of a Boolean vector `x : Fin m → Bool`. -/
def hammingWeight : (m : Nat) → (Fin m → Bool) → Nat
  | 0, _ => 0
  | m + 1, x => (if x 0 then 1 else 0) + hammingWeight m (fun j => x j.succ)

/--
Kronecker-product action `(L^{⊗ m})^{⊗ d}` on an `m`-coordinate `d`-mode tensor
`T : (Fin m → Fin d → Bool) → R` (where `x j i` is coordinate `j` of party `i`).
Defined recursively over the `m` independent coordinates `j = 0, ..., m - 1`.
-/
def applyKroneckerL (d : Nat) : (m : Nat) → ((Fin m → Fin d → Bool) → R) →
    (Fin m → Fin d → Bool) → R
  | 0, T, _ => T Fin.elim0
  | m + 1, T, y =>
    applyTensorL d
      (fun x0 => applyKroneckerL d m (fun xrest => T (finCons x0 xrest)) (fun j => y j.succ))
      (y 0)

/-- The `m`-fold Kronecker tensor `T_kron d m c (x) = ∏_{j=0}^{m-1} T_single d c (x j)`. -/
def T_kron (d : Nat) (m : Nat) (c : R) (x : Fin m → Fin d → Bool) : R :=
  prodFin m (fun j => T_single d c (x j))

/-- Linearity of `applyTensorL` in a right scalar factor. -/
private theorem applyTensorL_mul_right (d : Nat) (f : (Fin d → Bool) → R) (s : R)
    (y : Fin d → Bool) :
    applyTensorL d (fun x => f x * s) y = applyTensorL d f y * s := by
  unfold applyTensorL
  have hrew : (fun x : Fin d → Bool => prodFin d (fun i => matL (y i) (x i)) * (f x * s)) =
      (fun x : Fin d → Bool => s * (prodFin d (fun i => matL (y i) (x i)) * f x)) := by
    funext x
    rw [← rmul_assoc, rmul_comm _ s]
  rw [hrew, sumBoolFin_mul_left, rmul_comm]

/--
**Full `m`-Fold Kronecker `SL_2` Local Diagonalization (Expedition 4, Lemma 2):**
For every `d ≥ 1`, `m : Nat`, and `c : R`,
  `((L^{⊗ m})^{⊗ d} (T_kron d m c))(y) =`
    - `(-c)^{|y_0|}` if all `d` parties agree on every coordinate (`∀ j i, y j i = y j 0`),
    - `0` otherwise (exact diagonal tensor!).
-/
theorem sl2_kronecker_diagonalization {d : Nat} (hd : 1 ≤ d) (m : Nat) (c : R)
    (y : Fin m → Fin d → Bool) :
    applyKroneckerL d m (T_kron d m c) y =
      if ∀ j : Fin m, ∀ i : Fin d, y j i = y j ⟨0, hd⟩ then
        rpow (-c) (hammingWeight m (fun j => y j ⟨0, hd⟩))
      else 0 := by
  induction m with
  | zero =>
    simp [applyKroneckerL, T_kron, prodFin, hammingWeight, rpow]
  | succ m ih =>
    simp only [applyKroneckerL, T_kron, prodFin]
    have hinner : (fun x0 : Fin d → Bool =>
        applyKroneckerL d m
          (fun xrest =>
            T_single d c (finCons x0 xrest 0) *
            prodFin m (fun i => T_single d c (finCons x0 xrest i.succ)))
          (fun j => y j.succ)) =
      (fun x0 : Fin d → Bool =>
        T_single d c x0 * applyKroneckerL d m (T_kron d m c) (fun j => y j.succ)) := by
      funext x0
      have hscale : ∀ (k : Nat) (s : R) (F : (Fin k → Fin d → Bool) → R)
          (z : Fin k → Fin d → Bool),
          applyKroneckerL d k (fun u => s * F u) z = s * applyKroneckerL d k F z := by
        intro k
        induction k with
        | zero => intro s F z; rfl
        | succ k ihk =>
          intro s F z
          simp only [applyKroneckerL]
          have h1 : (fun u0 => applyKroneckerL d k (fun ur => s * F (finCons u0 ur)) (fun j => z j.succ)) =
              (fun u0 => applyKroneckerL d k (fun ur => F (finCons u0 ur)) (fun j => z j.succ) * s) := by
            funext u0; rw [ihk, rmul_comm]
          rw [h1, applyTensorL_mul_right, rmul_comm]
      exact hscale m (T_single d c x0) (T_kron d m c) (fun j => y j.succ)
    rw [hinner, applyTensorL_mul_right, ih (fun j => y j.succ), sl2_single_diagonal_entry hd]
    by_cases h0 : ∀ i : Fin d, y 0 i = y 0 ⟨0, hd⟩
    · by_cases hrest : ∀ j : Fin m, ∀ i : Fin d, y j.succ i = y j.succ ⟨0, hd⟩
      · have hall : ∀ j : Fin (m + 1), ∀ i : Fin d, y j i = y j ⟨0, hd⟩ :=
          Fin.cases h0 hrest
        rw [ite_pos h0, ite_pos hrest, ite_pos hall]
        simp only [hammingWeight]
        by_cases hy0 : y 0 ⟨0, hd⟩ = true
        · rw [ite_pos hy0, ite_pos hy0]
          have hadd : 1 + hammingWeight m (fun j => y j.succ ⟨0, hd⟩) =
              hammingWeight m (fun j => y j.succ ⟨0, hd⟩) + 1 := by omega
          rw [hadd, rpow, rmul_comm]
        · rw [ite_neg hy0, ite_neg hy0, Nat.zero_add, rone_mul]
      · have hnot : ¬ ∀ j : Fin (m + 1), ∀ i : Fin d, y j i = y j ⟨0, hd⟩ :=
          fun h => hrest (fun j => h j.succ)
        rw [ite_pos h0, ite_neg hrest, ite_neg hnot, rmul_zero]
    · have hnot : ¬ ∀ j : Fin (m + 1), ∀ i : Fin d, y j i = y j ⟨0, hd⟩ :=
        fun h => h0 (h 0)
      rw [ite_neg h0, ite_neg hnot, rzero_mul]

end RingOps

/-! ### 5. Instantiation over `Int`: Exact `T_m^{(d)}`, `D_m^{(d)}`, and Nonzero Diagonals -/

instance : CommRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_self := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- Over `Int`, `rpow a k = a ^ k`. -/
theorem int_rpow_eq_pow (a : Int) (k : Nat) : rpow a k = a ^ k := by
  induction k with
  | zero =>
    change (1 : Int) = a ^ 0
    rw [Int.pow_zero]
  | succ k ih =>
    change rpow a k * a = a ^ (k + 1)
    rw [ih, Int.pow_succ]

/--
**Nonzero Diagonal Entries over `Int`:**
For any `c : Int` with `c ≠ 0` (in particular `c = 2` for `T_m^{(d)}` and `c = 1` for `D_m^{(d)}`),
every induced diagonal entry `(-c)^{|x|}` is nonzero!
-/
theorem int_diag_entry_ne_zero {c : Int} (hc : c ≠ 0) (w : Nat) :
    rpow (-c) w ≠ 0 := by
  induction w with
  | zero =>
    simp only [rpow]
    exact Int.one_ne_zero
  | succ w ih =>
    simp only [rpow]
    intro h
    rcases Int.mul_eq_zero.mp h with h1 | h2
    · exact ih h1
    · exact hc (by omega)

/-- Number of coordinates `j ∈ Fin m` where all `d` parties have `x j i = true`. -/
def countAllTrue (d : Nat) : (m : Nat) → (Fin m → Fin d → Bool) → Nat
  | 0, _ => 0
  | m + 1, x =>
    (if ∀ i : Fin d, x 0 i = true then 1 else 0) + countAllTrue d m (fun j => x j.succ)

/--
**Exact Identification of the Parity Tensor `T_m^{(d)}`:**
Over `Int`, `T_kron d m 2 x = (-1)^{∑_j ∏_i x_{i,j}}`.
-/
theorem int_T_kron_two_eq_parity (d m : Nat) (x : Fin m → Fin d → Bool) :
    T_kron (R := Int) d m 2 x = if countAllTrue d m x % 2 = 0 then 1 else -1 := by
  induction m with
  | zero =>
    simp [T_kron, prodFin, countAllTrue]
  | succ m ih =>
    have hrec : T_kron (R := Int) d (m + 1) 2 x =
        T_single (R := Int) d 2 (x 0) * T_kron (R := Int) d m 2 (fun j => x j.succ) := rfl
    rw [hrec, ih (fun j => x j.succ)]
    by_cases h0 : ∀ i : Fin d, x 0 i = true
    · have hsingle : T_single (R := Int) d 2 (x 0) = -1 := by
        unfold T_single
        rw [ite_pos h0]
        decide
      have hcnt : countAllTrue d (m + 1) x = 1 + countAllTrue d m (fun j => x j.succ) := by
        simp [countAllTrue, h0]
      rw [hsingle, hcnt]
      by_cases hp : countAllTrue d m (fun j => x j.succ) % 2 = 0
      · have hp' : ¬ ((1 + countAllTrue d m (fun j => x j.succ)) % 2 = 0) := by omega
        simp [hp, hp']
      · have hp' : (1 + countAllTrue d m (fun j => x j.succ)) % 2 = 0 := by omega
        simp [hp, hp']
    · have hsingle : T_single (R := Int) d 2 (x 0) = 1 := by
        unfold T_single
        rw [ite_neg h0]
        decide
      have hcnt : countAllTrue d (m + 1) x = countAllTrue d m (fun j => x j.succ) := by
        simp [countAllTrue, h0]
      rw [hsingle, hcnt]
      exact Int.one_mul _

/--
**Corollary (Exact `SL_2(Z)` Diagonalization of `T_m^{(d)}` and `D_m^{(d)}` with Nonzero Diagonals):**
For `d ≥ 1`, `m : Nat`, and `c ∈ {1, 2}` over `Int`, `(L^{⊗ m})^{⊗ d} (T_kron d m c)` is
strictly diagonal with nonzero diagonal entries `(-c)^{|x|}`.
-/
theorem sl2_Z_parity_and_dcnf_diagonalization {d : Nat} (hd : 1 ≤ d) (m : Nat)
    (c : Int) (hc : c ≠ 0) (y : Fin m → Fin d → Bool) :
    applyKroneckerL (R := Int) d m (T_kron d m c) y =
      (if ∀ j : Fin m, ∀ i : Fin d, y j i = y j ⟨0, hd⟩ then
        (-c) ^ (hammingWeight m (fun j => y j ⟨0, hd⟩))
      else 0) ∧
    ((-c) ^ (hammingWeight m (fun j => y j ⟨0, hd⟩)) ≠ 0) := by
  constructor
  · rw [sl2_kronecker_diagonalization hd m c y, int_rpow_eq_pow]
  · rw [← int_rpow_eq_pow]
    exact int_diag_entry_ne_zero hc _

end MathFormalization.SL2Diagonalization
