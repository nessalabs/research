/-
  Expedition 4, Lemma 1: Minimal Split-Atom Subset Lemma.
  For every M >= 2 and every finite subset D of Bool^M (represented as a List)
  that is non-constant on every coordinate 0..M-1, there exists a duplicate-free
  subset S ⊆ D with 2 ≤ |S| ≤ M that is still non-constant on every coordinate.

  Also proves sharpness: the M standard basis vectors {e_0, ..., e_{M-1}} in Bool^M
  are non-constant on every coordinate, have size M, and no subset of size < M
  is non-constant on every coordinate.
-/

namespace MathFormalization.MinimalSplitAtom

/-- A list of Boolean vectors `D` is non-constant ("split") on coordinate `i`. -/
def IsSplitOn {M : Nat} (D : List (Fin M → Bool)) (i : Fin M) : Prop :=
  (∃ v ∈ D, v i = true) ∧ (∃ v ∈ D, v i = false)

/-- A list of Boolean vectors `D` is non-constant on every coordinate `0..M-1`. -/
def IsAllSplit {M : Nat} (D : List (Fin M → Bool)) : Prop :=
  ∀ i : Fin M, IsSplitOn D i

/-- Drop the last coordinate `Fin.last M` from a vector in `Bool^(M+1)`. -/
def proj {M : Nat} (v : Fin (M + 1) → Bool) : Fin M → Bool :=
  fun i => v i.castSucc

/-- Lift a list of projected vectors back into `D`, preserving length and `Nodup`. -/
private theorem lift_list {M : Nat} (D : List (Fin (M + 1) → Bool)) :
    ∀ (L : List (Fin M → Bool)),
      L.Nodup →
      (∀ u ∈ L, u ∈ D.map proj) →
      ∃ S : List (Fin (M + 1) → Bool),
        S.Nodup ∧ (∀ v ∈ S, v ∈ D) ∧ S.map proj = L := by
  intro L
  induction L with
  | nil =>
    intro _ _
    exact ⟨[], List.nodup_nil, by simp, rfl⟩
  | cons u us ih =>
    intro hnodup hmem
    have hnodup_cons := List.nodup_cons.mp hnodup
    have hu_in : u ∈ D.map proj := hmem u (List.mem_cons_self ..)
    obtain ⟨v, hvD, hvu⟩ := List.mem_map.mp hu_in
    obtain ⟨S, hSnodup, hSD, hSmap⟩ := ih hnodup_cons.2 (fun x hx => hmem x (List.mem_cons_of_mem u hx))
    have hv_not_mem : v ∉ S := by
      intro hvS
      have : proj v ∈ S.map proj := List.mem_map_of_mem hvS
      rw [hSmap, hvu] at this
      exact hnodup_cons.1 this
    refine ⟨v :: S, List.nodup_cons.mpr ⟨hv_not_mem, hSnodup⟩, ?_, ?_⟩
    · intro x hx
      cases List.mem_cons.mp hx with
      | inl h => exact h ▸ hvD
      | inr h => exact hSD x h
    · simp [hvu, hSmap]

/-- Base case `M = 2` of the Minimal Split-Atom Subset Lemma. -/
private theorem minimal_split_atom_two (D : List (Fin 2 → Bool)) (hD : IsAllSplit D) :
    ∃ S : List (Fin 2 → Bool),
      S.Nodup ∧ (∀ v ∈ S, v ∈ D) ∧ 2 ≤ S.length ∧ S.length ≤ 2 ∧ IsAllSplit S := by
  have h0 := hD ⟨0, by omega⟩
  have h1 := hD ⟨1, by omega⟩
  obtain ⟨⟨v1, hv1D, hv1_0⟩, ⟨v2, hv2D, hv2_0⟩⟩ := h0
  by_cases h1eq : v1 ⟨1, by omega⟩ = v2 ⟨1, by omega⟩
  · -- v1 and v2 agree on coordinate 1; pick v3 ∈ D with opposite bit on coordinate 1
    have h3 : ∃ v3 ∈ D, v3 ⟨1, by omega⟩ = !(v1 ⟨1, by omega⟩) := by
      cases hv : v1 ⟨1, by omega⟩
      · simpa using h1.1
      · simpa using h1.2
    obtain ⟨v3, hv3D, hv3_1⟩ := h3
    cases hv3_0 : v3 ⟨0, by omega⟩
    · -- v3 0 = false, pair with v1 (v1 0 = true)
      have hne : v1 ≠ v3 := by
        intro h; rw [h] at hv1_0; rw [hv3_0] at hv1_0; cases hv1_0
      refine ⟨[v1, v3], ?_, ?_, by simp, by simp, ?_⟩
      · simp [hne]
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro i
        match i with
        | ⟨0, _⟩ => exact ⟨⟨v1, by simp, hv1_0⟩, ⟨v3, by simp, hv3_0⟩⟩
        | ⟨1, _⟩ =>
          cases hv : v1 ⟨1, by omega⟩
          · rw [hv] at hv3_1
            exact ⟨⟨v3, by simp, hv3_1⟩, ⟨v1, by simp, hv⟩⟩
          · rw [hv] at hv3_1
            exact ⟨⟨v1, by simp, hv⟩, ⟨v3, by simp, hv3_1⟩⟩
    · -- v3 0 = true, pair with v2 (v2 0 = false)
      have hne : v2 ≠ v3 := by
        intro h; rw [h] at hv2_0; rw [hv3_0] at hv2_0; cases hv2_0
      refine ⟨[v2, v3], ?_, ?_, by simp, by simp, ?_⟩
      · simp [hne]
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro i
        match i with
        | ⟨0, _⟩ => exact ⟨⟨v3, by simp, hv3_0⟩, ⟨v2, by simp, hv2_0⟩⟩
        | ⟨1, _⟩ =>
          cases hv : v1 ⟨1, by omega⟩
          · rw [hv] at hv3_1 h1eq
            exact ⟨⟨v3, by simp, hv3_1⟩, ⟨v2, by simp, h1eq.symm⟩⟩
          · rw [hv] at hv3_1 h1eq
            exact ⟨⟨v2, by simp, h1eq.symm⟩, ⟨v3, by simp, hv3_1⟩⟩
  · -- v1 and v2 already differ on both coordinates
    have hne : v1 ≠ v2 := by
      intro h; rw [h] at hv1_0; rw [hv2_0] at hv1_0; cases hv1_0
    refine ⟨[v1, v2], ?_, ?_, by simp, by simp, ?_⟩
    · simp [hne]
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro i
      match i with
      | ⟨0, _⟩ => exact ⟨⟨v1, by simp, hv1_0⟩, ⟨v2, by simp, hv2_0⟩⟩
      | ⟨1, _⟩ =>
        cases hv1' : v1 ⟨1, by omega⟩ <;> cases hv2' : v2 ⟨1, by omega⟩
        · exact absurd (hv1'.trans hv2'.symm) h1eq
        · exact ⟨⟨v2, by simp, hv2'⟩, ⟨v1, by simp, hv1'⟩⟩
        · exact ⟨⟨v1, by simp, hv1'⟩, ⟨v2, by simp, hv2'⟩⟩
        · exact absurd (hv1'.trans hv2'.symm) h1eq

/--
**Minimal Split-Atom Subset Lemma (Expedition 4, Lemma 1).**
For every `M ≥ 2` and every finite subset `D ⊆ Bool^M` that is non-constant on every
coordinate `0..M-1`, there exists a duplicate-free subset `S ⊆ D` with `2 ≤ |S| ≤ M`
that is still non-constant on every coordinate.
-/
theorem minimal_split_atom_subset {M : Nat} (hM : 2 ≤ M) :
    ∀ (D : List (Fin M → Bool)), IsAllSplit D →
      ∃ S : List (Fin M → Bool),
        S.Nodup ∧ (∀ v ∈ S, v ∈ D) ∧ 2 ≤ S.length ∧ S.length ≤ M ∧ IsAllSplit S := by
  induction M with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        -- M = 2
        exact minimal_split_atom_two
      | succ k' =>
        -- M = (k' + 2) + 1; IH applies to k' + 2 ≥ 2
        intro D hD
        have hD_proj : IsAllSplit (D.map proj) := by
          intro i
          have hi := hD i.castSucc
          exact ⟨let ⟨v, hv, hvt⟩ := hi.1; ⟨proj v, List.mem_map_of_mem hv, hvt⟩,
                 let ⟨v, hv, hvf⟩ := hi.2; ⟨proj v, List.mem_map_of_mem hv, hvf⟩⟩
        obtain ⟨S_proj, hS_proj_nodup, hS_proj_sub, hS_proj_ge2, hS_proj_le, hS_proj_split⟩ :=
          ih (by omega) (D.map proj) hD_proj
        obtain ⟨S', hS'_nodup, hS'_sub, hS'_map⟩ := lift_list D S_proj hS_proj_nodup hS_proj_sub
        have hS'_len : S'.length = S_proj.length := by
          have := congrArg List.length hS'_map
          simpa using this
        have hS'_castSplit : ∀ i : Fin (k' + 2), IsSplitOn S' i.castSucc := by
          intro i
          have hi := hS_proj_split i
          constructor
          · obtain ⟨u, hu, hut⟩ := hi.1
            rw [← hS'_map] at hu
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
            exact ⟨v, hv, hut⟩
          · obtain ⟨u, hu, huf⟩ := hi.2
            rw [← hS'_map] at hu
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
            exact ⟨v, hv, huf⟩
        let last : Fin (k' + 3) := Fin.last (k' + 2)
        -- Check whether S' is already split on the last coordinate
        by_cases hlast : IsSplitOn S' last
        · refine ⟨S', hS'_nodup, hS'_sub, by omega, by omega, ?_⟩
          intro i
          refine Fin.lastCases hlast hS'_castSplit i
        · -- S' is non-empty (length ≥ 2) and constant on `last`
          cases hS'_eq : S' with
          | nil =>
            rw [hS'_eq] at hS'_len
            simp at hS'_len
            omega
          | cons v0 rest =>
            have hv0_mem : v0 ∈ S' := by rw [hS'_eq]; exact List.mem_cons_self ..
            -- Every element of S' agrees with v0 on `last`
            have hconst : ∀ v ∈ S', v last = v0 last := by
              intro v hv
              cases hv0b : v0 last <;> cases hvb : v last
              · rfl
              · exact absurd ⟨⟨v, hv, hvb⟩, ⟨v0, hv0_mem, hv0b⟩⟩ hlast
              · exact absurd ⟨⟨v0, hv0_mem, hv0b⟩, ⟨v, hv, hvb⟩⟩ hlast
              · rfl
            -- Pick w ∈ D with opposite bit on `last`
            have hlastD := hD last
            have hw_ex : ∃ w ∈ D, w last = !(v0 last) := by
              cases hb : v0 last
              · simpa using hlastD.1
              · simpa using hlastD.2
            obtain ⟨w, hwD, hw_last⟩ := hw_ex
            have hw_not_mem : w ∉ S' := by
              intro hwS'
              have := hconst w hwS'
              rw [hw_last] at this
              cases hb : v0 last <;> simp [hb] at this
            refine ⟨w :: S', List.nodup_cons.mpr ⟨hw_not_mem, hS'_nodup⟩, ?_, ?_, ?_, ?_⟩
            · intro x hx
              cases List.mem_cons.mp hx with
              | inl h => exact h ▸ hwD
              | inr h => exact hS'_sub x h
            · simp; omega
            · simp; omega
            · intro i
              refine Fin.lastCases ?_ ?_ i
              · cases hb : v0 last
                · rw [hb] at hw_last
                  exact ⟨⟨w, List.mem_cons_self .., hw_last⟩,
                         ⟨v0, List.mem_cons_of_mem w hv0_mem, hb⟩⟩
                · rw [hb] at hw_last
                  exact ⟨⟨v0, List.mem_cons_of_mem w hv0_mem, hb⟩,
                         ⟨w, List.mem_cons_self .., hw_last⟩⟩
              · intro j
                have hj := hS'_castSplit j
                exact ⟨let ⟨v, hv, hvt⟩ := hj.1; ⟨v, List.mem_cons_of_mem w hv, hvt⟩,
                       let ⟨v, hv, hvf⟩ := hj.2; ⟨v, List.mem_cons_of_mem w hv, hvf⟩⟩

/-- Standard basis vector `e_i ∈ Bool^M`. -/
def basisVec (M : Nat) (i : Fin M) : Fin M → Bool :=
  fun j => decide (i = j)

/-- The set of `M` standard basis vectors `{e_0, ..., e_{M-1}}`. -/
def basisSet (M : Nat) : List (Fin M → Bool) :=
  (List.finRange M).map (basisVec M)

/--
**Sharpness of Lemma 1:** For every `M ≥ 2`, `basisSet M` is split on every coordinate,
has length `M`, and every subset `S ⊆ basisSet M` that is split on every coordinate
must contain all `M` basis vectors (so `S.length ≥ M`).
-/
theorem basisSet_allSplit {M : Nat} (hM : 2 ≤ M) : IsAllSplit (basisSet M) := by
  intro i
  constructor
  · refine ⟨basisVec M i, List.mem_map_of_mem (List.mem_finRange i), ?_⟩
    simp [basisVec]
  · -- Pick some j ≠ i (possible since M ≥ 2)
    by_cases hi0 : i.val = 0
    · let j : Fin M := ⟨1, by omega⟩
      have hji : j ≠ i := by
        intro h; have := congrArg Fin.val h; simp only [j] at this; omega
      refine ⟨basisVec M j, List.mem_map_of_mem (List.mem_finRange j), ?_⟩
      simp [basisVec, hji]
    · let j : Fin M := ⟨0, by omega⟩
      have hji : j ≠ i := by
        intro h; have := congrArg Fin.val h; simp only [j] at this; omega
      refine ⟨basisVec M j, List.mem_map_of_mem (List.mem_finRange j), ?_⟩
      simp [basisVec, hji]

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

theorem basisSet_tight {M : Nat} (S : List (Fin M → Bool))
    (hsub : ∀ v ∈ S, v ∈ basisSet M) (hsplit : IsAllSplit S) :
    M ≤ S.length := by
  -- Every basis vector `basisVec M i` must appear in `S`
  have hall : ∀ i : Fin M, basisVec M i ∈ S := by
    intro i
    obtain ⟨v, hvS, hvi⟩ := (hsplit i).1
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp (hsub v hvS)
    simp only [basisVec, decide_eq_true_eq] at hvi
    subst hvi
    exact hvS
  have hnodup : (basisSet M).Nodup := by
    unfold basisSet
    refine nodup_map_of_inj ?_ (List.nodup_finRange M)
    intro i j hij
    have := congrFun hij j
    simp [basisVec] at this
    exact this
  have hsub' : ∀ v ∈ basisSet M, v ∈ S := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact hall i
  have hlen : (basisSet M).length ≤ S.length := by
    -- Elementary induction on any Nodup list whose elements all lie in S
    have aux : ∀ (A B : List (Fin M → Bool)), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
      intro A
      induction A with
      | nil => intro _ _ _; simp
      | cons a as ih =>
        intro B hnd hmem
        have hnd' := List.nodup_cons.mp hnd
        have haB : a ∈ B := hmem a (List.mem_cons_self ..)
        obtain ⟨B1, B2, rfl⟩ := List.append_of_mem haB
        have hsub_rest : ∀ x ∈ as, x ∈ B1 ++ B2 := by
          intro x hx
          have hxB := hmem x (List.mem_cons_of_mem a hx)
          simp only [List.mem_append, List.mem_cons] at hxB ⊢
          rcases hxB with h1 | rfl | h2
          · exact Or.inl h1
          · exact absurd hx hnd'.1
          · exact Or.inr h2
        have hle := ih (B1 ++ B2) hnd'.2 hsub_rest
        simp only [List.length_cons, List.length_append] at hle ⊢
        omega
    exact aux (basisSet M) S hnodup hsub'
  simpa [basisSet] using hlen

end MathFormalization.MinimalSplitAtom
