/-
  Expedition 3: Stutter-Free Inversion vs Cut-Alternation Inequality.
  For any cut `t : Nat` splitting `Nat` into `L_t = {x | x < t}` and `R_t = {x | x ≥ t}`
  and any word `w : List Nat`:
  - `altCount t w` = number of adjacent R_t → L_t transitions (`b_t(w)`).
  - `cutInvCount t w` = number of pairs `(p, q)` with `p < q`, `w[p] ≥ t`, `w[q] < t`.
  - `invCount w` = total inversion count `|{(p, q) | p < q ∧ w[p] > w[q]}|`.

  We prove:
  1. `b_t(w) * (b_t(w) + 1) ≤ 2 * cutInvCount t w` (equivalently `b(b+1)/2 ≤ inv_t(w)`).
  2. `cutInvCount t w ≤ invCount w`, hence `b_t(w) * (b_t(w) + 1) ≤ 2 * invCount w`.
  3. For stutter-free words (`∀ i, w[i] ≠ w[i+1]`), `invCount w = 0 ↔ w.Pairwise (· < ·)`.
-/

namespace MathFormalization.StutterFreeInversion

/-- Number of elements `< t` in `w`. -/
def countL (t : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x < t then 1 else 0) + countL t xs

/-- Number of elements `< x` in `xs`. -/
def countSmaller (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (if y < x then 1 else 0) + countSmaller x ys

/-- Total inversion count of a word `w : List Nat`. -/
def invCount : List Nat → Nat
  | [] => 0
  | x :: xs => countSmaller x xs + invCount xs

/-- Number of cut-inversions across `t` (`p < q`, `w[p] ≥ t`, `w[q] < t`). -/
def cutInvCount (t : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if t ≤ x then countL t xs else 0) + cutInvCount t xs

/-- Auxiliary state machine counting adjacent `R_t → L_t` transitions. -/
def altCountAux (inR : Bool) (t : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
    (if inR && decide (x < t) then 1 else 0) + altCountAux (decide (t ≤ x)) t xs

/-- Cut-alternation count `b_t(w)`: number of adjacent `R_t → L_t` transitions in `w`. -/
def altCount (t : Nat) (w : List Nat) : Nat :=
  altCountAux false t w

/-- Every `R_t → L_t` transition lands on a distinct element of `L_t`. -/
theorem altCountAux_le_countL (t : Nat) :
    ∀ (inR : Bool) (w : List Nat), altCountAux inR t w ≤ countL t w := by
  intro inR w
  induction w generalizing inR with
  | nil => simp [altCountAux, countL]
  | cons x xs ih =>
    simp only [altCountAux, countL]
    by_cases hlt : x < t
    · have hge : ¬ (t ≤ x) := by omega
      have h1 := ih false
      cases inR <;> simp [hlt, hge] <;> omega
    · have hge : t ≤ x := by omega
      have h1 := ih true
      cases inR <;> simp [hlt, hge] <;> omega

/-- Strengthened inductive invariant for `b(b+1)/2 ≤ inv_t(w)`. -/
private theorem altCountAux_mul_succ_le (t : Nat) :
    ∀ (inR : Bool) (w : List Nat),
      altCountAux inR t w * (altCountAux inR t w + 1) ≤
        2 * (cutInvCount t w + if inR then countL t w else 0) := by
  intro inR w
  induction w generalizing inR with
  | nil => simp [altCountAux, cutInvCount, countL]
  | cons x xs ih =>
    simp only [altCountAux, cutInvCount, countL]
    by_cases hlt : x < t
    · have hge : ¬ (t ≤ x) := by omega
      cases inR
      · -- inR = false, x < t
        simpa [hlt, hge] using ih false
      · -- inR = true, x < t: alternation increases by 1
        simp only [hlt, hge, decide_true, Bool.true_and, ↓reduceIte, decide_false, Nat.zero_add]
        have hih := ih false
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hih
        have hle := altCountAux_le_countL t false xs
        have hcalc : ∀ b : Nat, (1 + b) * (1 + b + 1) = b * (b + 1) + 2 * b + 2 := by
          intro b
          have h1 : (1 + b) * (1 + b + 1) = 1 * (1 + b + 1) + b * (1 + b + 1) := Nat.add_mul 1 b _
          have h2 : b * (1 + b + 1) = b * (b + 1) + b * 1 := by
            have : 1 + b + 1 = (b + 1) + 1 := by omega
            rw [this, Nat.mul_add]
          rw [h1, h2]
          omega
        rw [hcalc (altCountAux false t xs)]
        omega
    · have hge : t ≤ x := by omega
      have hih := ih true
      simp only [↓reduceIte] at hih
      cases inR <;> simp [hlt, hge] <;> omega

/--
**Cut-Alternation vs Cut-Inversion Inequality:**
For every cut `t : Nat` and every word `w : List Nat`,
`b_t(w) * (b_t(w) + 1) ≤ 2 * cutInvCount t w` (equivalently `b(b+1)/2 ≤ inv_t(w)`).
-/
theorem altCount_mul_succ_le_two_mul_cutInvCount (t : Nat) (w : List Nat) :
    altCount t w * (altCount t w + 1) ≤ 2 * cutInvCount t w := by
  simpa [altCount] using altCountAux_mul_succ_le t false w

theorem countL_le_countSmaller {t x : Nat} (hx : t ≤ x) (xs : List Nat) :
    countL t xs ≤ countSmaller x xs := by
  induction xs with
  | nil => simp [countL, countSmaller]
  | cons y ys ih =>
    simp only [countL, countSmaller]
    by_cases hy : y < t
    · have hyx : y < x := by omega
      simp [hy, hyx]; omega
    · simp [hy]; omega

/-- Every cut-inversion is a genuine inversion: `cutInvCount t w ≤ invCount w`. -/
theorem cutInvCount_le_invCount (t : Nat) (w : List Nat) :
    cutInvCount t w ≤ invCount w := by
  induction w with
  | nil => simp [cutInvCount, invCount]
  | cons x xs ih =>
    simp only [cutInvCount, invCount]
    by_cases hx : t ≤ x
    · have hle := countL_le_countSmaller hx xs
      simp [hx]; omega
    · simp [hx]; omega

/--
**Stutter-Free Inversion vs Cut-Alternation Inequality (Expedition 3):**
For every cut `t : Nat` and every word `w : List Nat`,
`b_t(w) * (b_t(w) + 1) ≤ 2 * invCount w` (i.e. `b_t(w)(b_t(w) + 1)/2 ≤ inv(w)`).
-/
theorem altCount_mul_succ_le_two_mul_invCount (t : Nat) (w : List Nat) :
    altCount t w * (altCount t w + 1) ≤ 2 * invCount w := by
  have h1 := altCount_mul_succ_le_two_mul_cutInvCount t w
  have h2 := cutInvCount_le_invCount t w
  omega

/-- A word is stutter-free if no two adjacent letters are equal. -/
def StutterFree : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x ≠ y ∧ StutterFree (y :: rest)

private theorem countSmaller_eq_zero_iff (x : Nat) (xs : List Nat) :
    countSmaller x xs = 0 ↔ ∀ y ∈ xs, x ≤ y := by
  induction xs with
  | nil => simp [countSmaller]
  | cons y ys ih =>
    simp only [countSmaller, List.mem_cons, forall_eq_or_imp]
    by_cases hy : y < x
    · simp only [hy, ↓reduceIte]
      constructor
      · intro h; omega
      · intro ⟨h1, _⟩; omega
    · simp only [hy, ↓reduceIte, Nat.zero_add, ih]
      constructor
      · intro h; exact ⟨by omega, h⟩
      · intro ⟨_, h⟩; exact h

/--
**Zero-Inversion Characterization of Stutter-Free Words:**
A stutter-free word `w` has `invCount w = 0` if and only if `w` is strictly increasing
(`w.Pairwise (· < ·)`).
-/
theorem stutterFree_invCount_zero_iff (w : List Nat) (hsf : StutterFree w) :
    invCount w = 0 ↔ w.Pairwise (· < ·) := by
  induction w with
  | nil => simp [invCount]
  | cons x xs ih =>
    cases xs with
    | nil => simp [invCount, countSmaller]
    | cons y ys =>
      obtain ⟨hxy, hsf'⟩ := hsf
      show countSmaller x (y :: ys) + invCount (y :: ys) = 0 ↔
           List.Pairwise (· < ·) (x :: y :: ys)
      rw [List.pairwise_cons]
      constructor
      · intro hzero
        have hc0 : countSmaller x (y :: ys) = 0 := by omega
        have hi0 : invCount (y :: ys) = 0 := by omega
        have hle := (countSmaller_eq_zero_iff x (y :: ys)).mp hc0
        have hpw : List.Pairwise (· < ·) (y :: ys) := (ih hsf').mp hi0
        refine ⟨?_, hpw⟩
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h =>
          rw [h]
          have := hle y (List.mem_cons_self ..)
          omega
        | inr h =>
          have hyz : y < z := (List.pairwise_cons.mp hpw).1 z h
          have hxy' : x ≤ y := hle y (List.mem_cons_self ..)
          omega
      · intro ⟨hx_lt, hpw⟩
        have hi0 : invCount (y :: ys) = 0 := (ih hsf').mpr hpw
        have hc0 : countSmaller x (y :: ys) = 0 := by
          refine (countSmaller_eq_zero_iff x (y :: ys)).mpr ?_
          intro z hz
          have := hx_lt z hz
          omega
        omega

end MathFormalization.StutterFreeInversion
