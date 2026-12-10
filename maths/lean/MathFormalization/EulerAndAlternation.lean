/-
  Expedition 3 & 4 Core Quantitative Bounds:
  1. Alternation-Depth Sum Bound:
     - Exact geometric identity: (R^2 - 1) * ∑_{j=0}^b R^{2j+1} = R^{2b+3} - R
     - Inequality for R ≥ 2: 3 * ∑_{j=0}^b R^{2j+1} ≤ 4 * R^{2b+1}
     - Vertex-Separator sum bound for R ≥ 2, k ≥ 1: R^{2k} + 2 * ∑_{j=1}^{2k-1} R^j ≤ 3 * R^{2k}.
  2. 1-Line Anti-Naturality vs XOR-Sub-Additivity No-Go Theorem:
     For any finite domain equipped with an involution `⊕` and any complexity measure `μ`
     satisfying `μ (f ⊕ g) ≤ μ f + μ g`, the existence of a single function `f*` with
     `μ f* > 2 * T` forces at least half of all functions to have `μ g > T`.
-/

namespace MathFormalization.EulerAndAlternation

/-! ### 1. Alternation-Depth Sum Bound & Vertex-Separator Sum Bound -/

/-- Odd-power sum `∑_{j=0}^b R^{2j+1}`. -/
def oddPowSum (R : Nat) : Nat → Nat
  | 0 => R
  | b + 1 => oddPowSum R b + R ^ (2 * (b + 1) + 1)

/--
**Exact Geometric Identity for Odd-Power Sum:**
For all `R ≥ 1` and `b : Nat`, `(R^2 - 1) * ∑_{j=0}^b R^{2j+1} + R = R^{2b+3}`.
-/
theorem oddPowSum_exact (R : Nat) (hR : 1 ≤ R) (b : Nat) :
    (R ^ 2 - 1) * oddPowSum R b + R = R ^ (2 * b + 3) := by
  induction b with
  | zero =>
    simp only [oddPowSum, Nat.mul_zero, Nat.zero_add]
    have h1 : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR
    have hmul : (R ^ 2 - 1) * R + R = R ^ 2 * R := by
      rw [Nat.sub_mul, Nat.one_mul]
      have hle : R ≤ R ^ 2 * R := Nat.le_mul_of_pos_left R (by omega)
      omega
    rw [hmul]
    show R ^ 2 * R = R ^ 3
    simp [Nat.pow_succ]
  | succ b ih =>
    simp only [oddPowSum]
    rw [Nat.mul_add, Nat.add_right_comm, ih]
    have h1 : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR
    have hpow : R ^ (2 * b + 3) * R ^ 2 = R ^ (2 * (b + 1) + 3) := by
      rw [← Nat.pow_add]
      exact congrArg (R ^ ·) (by omega)
    have hle : R ^ (2 * b + 3) ≤ R ^ 2 * R ^ (2 * b + 3) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hsub : (R ^ 2 - 1) * R ^ (2 * b + 3) + R ^ (2 * b + 3) = R ^ 2 * R ^ (2 * b + 3) := by
      rw [Nat.sub_mul, Nat.one_mul]
      omega
    have heq : 2 * (b + 1) + 1 = 2 * b + 3 := by omega
    rw [heq, Nat.add_comm (R ^ (2 * b + 3)), hsub, Nat.mul_comm, hpow]

/--
**Alternation-Depth Sum Bound (Expedition 3, Theorem 1):**
For every `R ≥ 2` and `b : Nat`, `3 * ∑_{j=0}^b R^{2j+1} ≤ 4 * R^{2b+1}`
(i.e. `∑_{j=0}^b R^{2j+1} ≤ (4/3) * R^{2b+1}`).
-/
theorem alternation_depth_sum_bound (R : Nat) (hR : 2 ≤ R) (b : Nat) :
    3 * oddPowSum R b ≤ 4 * R ^ (2 * b + 1) := by
  induction b with
  | zero =>
    simp only [oddPowSum, Nat.mul_zero, Nat.zero_add, Nat.pow_one]
    omega
  | succ b ih =>
    simp only [oddPowSum]
    have hR2 : 4 ≤ R ^ 2 := by
      have : 2 * 2 ≤ R * R := Nat.mul_le_mul hR hR
      simpa [Nat.pow_two] using this
    have hpow : R ^ (2 * (b + 1) + 1) = R ^ (2 * b + 1) * R ^ 2 := by
      rw [← Nat.pow_add]
      exact congrArg (R ^ ·) (by omega)
    have h4 : 4 * R ^ (2 * b + 1) ≤ R ^ (2 * (b + 1) + 1) := by
      rw [hpow, Nat.mul_comm (R ^ (2 * b + 1))]
      exact Nat.mul_le_mul_right _ hR2
    omega

/-- Geometric sum `∑_{j=1}^m R^j`. -/
def geomSumFrom1 (R : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => geomSumFrom1 R m + R ^ (m + 1)

/--
**Vertex-Separator Sum Bound (Expedition 3, Multi-Cut Theorem 1):**
For every `R ≥ 2` and `k ≥ 1`, `R^{2k} + 2 * ∑_{j=1}^{2k-1} R^j ≤ 3 * R^{2k}`.
-/
theorem vertex_separator_sum_bound (R : Nat) (hR : 2 ≤ R) (k : Nat) (hk : 1 ≤ k) :
    R ^ (2 * k) + 2 * geomSumFrom1 R (2 * k - 1) ≤ 3 * R ^ (2 * k) := by
  have hgeom : ∀ m : Nat, geomSumFrom1 R m ≤ R ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp [geomSumFrom1]
    | succ m ih =>
      simp only [geomSumFrom1]
      have hpow : R ^ (m + 1 + 1) = R ^ (m + 1) * R := Nat.pow_succ R (m + 1)
      have h2 : 2 * R ^ (m + 1) ≤ R ^ (m + 1) * R := by
        rw [Nat.mul_comm 2]
        exact Nat.mul_le_mul_left _ hR
      omega
  have hm := hgeom (2 * k - 1)
  have hidx : 2 * k - 1 + 1 = 2 * k := by omega
  rw [hidx] at hm
  omega

/-! ### 3. 1-Line Anti-Naturality vs XOR-Sub-Additivity No-Go Theorem -/

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {L : List α}, L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    cases hp : p a
    · exact nodup_filter p hnd'.2
    · refine List.nodup_cons.mpr ⟨?_, nodup_filter p hnd'.2⟩
      intro hmem
      exact hnd'.1 (List.mem_filter.mp hmem).1

private theorem nodup_map_of_inj {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj hinj hnd'.2⟩
    intro hmem
    obtain ⟨b, hbs, hba⟩ := List.mem_map.mp hmem
    exact hnd'.1 ((hinj b a hba) ▸ hbs)

/--
**Anti-Naturality vs XOR-Sub-Additivity No-Go Theorem:**
Let `G` be a finite domain (given as a duplicate-free list `univ : List α` closed under
an involution `xor : α → α → α`), and let `μ : α → Nat` be any XOR-sub-additive complexity
measure (`∀ a b, μ (xor a b) ≤ μ a + μ b`).
If there exists a single hard element `f*` with `μ f* > 2 * T`, then at least half of all
elements in `univ` must be hard (`μ g > T`):
  `2 * (univ.filter (fun g => decide (μ g > T))).length ≥ univ.length`.
Equivalently, any XOR-sub-additive complexity measure with a super-threshold witness
cannot be anti-natural (cannot have density `< 1/2` of hard functions).
-/
theorem anti_naturality_xor_subadditivity_nogo
    {α : Type} [DecidableEq α]
    (univ : List α) (hnd : univ.Nodup)
    (xor : α → α → α)
    (hclosed : ∀ f g, f ∈ univ → g ∈ univ → xor f g ∈ univ)
    (hinv_right : ∀ f g, xor (xor f g) g = f)
    (hinv_left : ∀ f g, xor f (xor f g) = g)
    (μ : α → Nat)
    (hsubadd : ∀ a b, μ (xor a b) ≤ μ a + μ b)
    (T : Nat) (f_star : α) (hf_mem : f_star ∈ univ) (hf_hard : 2 * T < μ f_star) :
    univ.length ≤ 2 * (univ.filter (fun g => decide (T < μ g))).length := by
  let easy := univ.filter (fun g => decide (μ g ≤ T))
  let hard := univ.filter (fun g => decide (T < μ g))
  -- Step 1: Every element of `univ` is either easy or hard
  have hpart : ∀ L : List α,
      L.length = (L.filter (fun g => decide (μ g ≤ T))).length +
                 (L.filter (fun g => decide (T < μ g))).length := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, List.filter_cons]
      by_cases hx : μ x ≤ T
      · have hx' : ¬ (T < μ x) := by omega
        simp [hx, hx', ih]
        omega
      · have hx' : T < μ x := by omega
        simp [hx, hx', ih]
        omega
  have htotal : univ.length = easy.length + hard.length := hpart univ
  -- Step 2: The involution `g ↦ xor f_star g` injects `easy` into `hard`
  have hmap_sub : ∀ y ∈ easy.map (xor f_star), y ∈ hard := by
    intro y hy
    obtain ⟨g, hg_easy, rfl⟩ := List.mem_map.mp hy
    have hg_pair := List.mem_filter.mp hg_easy
    have hg_univ : g ∈ univ := hg_pair.1
    have hg_le : μ g ≤ T := of_decide_eq_true hg_pair.2
    have hfg_hard : T < μ (xor f_star g) := by
      have h1 := hsubadd (xor f_star g) g
      rw [hinv_right f_star g] at h1
      omega
    exact List.mem_filter.mpr ⟨hclosed f_star g hf_mem hg_univ, decide_eq_true hfg_hard⟩
  have heasy_nd : easy.Nodup := nodup_filter _ hnd
  have hmap_nd : (easy.map (xor f_star)).Nodup := by
    refine nodup_map_of_inj ?_ heasy_nd
    intro a b hab
    have := congrArg (xor f_star) hab
    simpa [hinv_left] using this
  -- Step 3: Pigeonhole for Nodup lists: `A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length`
  have hnodup_le : ∀ (A B : List α), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro A
    induction A with
    | nil => intro _ _ _; simp
    | cons a as ih =>
      intro B hAnd hmem
      have hAnd' := List.nodup_cons.mp hAnd
      have haB : a ∈ B := hmem a (List.mem_cons_self ..)
      obtain ⟨B1, B2, rfl⟩ := List.append_of_mem haB
      have hsub_rest : ∀ x ∈ as, x ∈ B1 ++ B2 := by
        intro x hx
        have hxB := hmem x (List.mem_cons_of_mem a hx)
        simp only [List.mem_append, List.mem_cons] at hxB ⊢
        rcases hxB with h1 | rfl | h2
        · exact Or.inl h1
        · exact absurd hx hAnd'.1
        · exact Or.inr h2
      have hle := ih (B1 ++ B2) hAnd'.2 hsub_rest
      simp only [List.length_cons, List.length_append] at hle ⊢
      omega
  have heasy_le_hard : easy.length ≤ hard.length := by
    have := hnodup_le (easy.map (xor f_star)) hard hmap_nd hmap_sub
    simpa [List.length_map] using this
  show univ.length ≤ 2 * hard.length
  omega

end MathFormalization.EulerAndAlternation
