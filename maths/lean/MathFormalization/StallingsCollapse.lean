/-
  Expedition 4, Theorem 2 (Step 2): Girth-10 Stallings Parallel-Path Collapse Core.

  For any linear 3-uniform hypergraph Φ = (V, C) whose bipartite Tanner graph T(Φ)
  has girth ≥ 10 (no 4-, 6-, or 8-cycles):
  1. `typeT_two_step_impossible`: From a Type-T state `(var a0, var b0)` with `a0 ≠ b0`
     not sharing a clause, NO reduced 2-step parallel walk `(x1, x2)` (`x1 ≠ x2`) can
     continue through clauses on both branches — every case forces a 4-, 6-, or 8-cycle
     in T(Φ).
  2. `typeT_step1_no_shared_clause`: After step 1 from Type-T `(var a0, var b0)` via `x1`
     to `(var a1, var b1)`, the new endpoints `a1, b1` also share NO clause (otherwise
     T(Φ) has a 4- or 6-cycle). This rules out the mixed spoke-vs-clause step `x2 ∈ {a1, b1}`.
  3. `typeS_no_escape_step`: From a Type-S state `(base, var y)` stepping via `x1 ≠ y`
     through clause `c = {y, x1, z}` to `(var x1, var z)`, NO reduced second step `x2 ∉ c`
     can take valid clause steps on both branches — it forces a 4- or 6-cycle in T(Φ).
-/

namespace MathFormalization.StallingsCollapse

/-- A linear 3-uniform hypergraph with bipartite Tanner girth ≥ 10. -/
structure Girth10Hypergraph (V C : Type) where
  /-- Incidence relation `inc c v` meaning variable `v` belongs to clause `c`. -/
  inc : C → V → Prop
  /-- Every clause has size 3: any 4 variables in a clause have a repeat. -/
  size_three : ∀ c v1 v2 v3 v4,
    inc c v1 → inc c v2 → inc c v3 → inc c v4 →
    v1 = v2 ∨ v1 = v3 ∨ v1 = v4 ∨ v2 = v3 ∨ v2 = v4 ∨ v3 = v4
  /-- No 4-cycle (linearity): two distinct clauses share at most 1 variable. -/
  no_4_cycle : ∀ c1 c2 v1 v2,
    c1 ≠ c2 → v1 ≠ v2 →
    inc c1 v1 → inc c1 v2 → inc c2 v1 → inc c2 v2 → False
  /-- No 6-cycle in the bipartite Tanner graph T(Φ). -/
  no_6_cycle : ∀ c1 c2 c3 v1 v2 v3,
    c1 ≠ c2 → c2 ≠ c3 → c3 ≠ c1 →
    v1 ≠ v2 → v2 ≠ v3 → v3 ≠ v1 →
    inc c1 v1 → inc c2 v1 →
    inc c2 v2 → inc c3 v2 →
    inc c3 v3 → inc c1 v3 → False
  /-- No 8-cycle in the bipartite Tanner graph T(Φ). -/
  no_8_cycle : ∀ c1 c2 c3 c4 v1 v2 v3 v4,
    c1 ≠ c2 → c1 ≠ c3 → c1 ≠ c4 → c2 ≠ c3 → c2 ≠ c4 → c3 ≠ c4 →
    v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 → v2 ≠ v3 → v2 ≠ v4 → v3 ≠ v4 →
    inc c1 v1 → inc c2 v1 →
    inc c2 v2 → inc c3 v2 →
    inc c3 v3 → inc c4 v3 →
    inc c4 v4 → inc c1 v4 → False

/-- A clause triangle step `var a --(x, c)--> var b` in the Stallings graph Γ_⋆:
    `a, x, b` are pairwise distinct variables all belonging to clause `c`. -/
def ClauseStep {V C : Type} (H : Girth10Hypergraph V C) (a x b : V) (c : C) : Prop :=
  a ≠ x ∧ x ≠ b ∧ a ≠ b ∧ H.inc c a ∧ H.inc c x ∧ H.inc c b

/--
**Core Lemma 1 (Type-T 2-Step Impossibility at Tanner Girth ≥ 10):**
Suppose two parallel walks start at `var a0` and `var b0` where `a0 ≠ b0` do NOT share a clause.
If step 1 reads `x1` via clauses `c1, c1'` to `(var a1, var b1)`, then NO reduced second step
`x2 ≠ x1` can advance both walks via clause steps `(c2, c2')`.
(The mixed spoke-vs-clause case `x2 ∈ {a1, b1}` is ruled out separately by
`typeT_step1_no_shared_clause`.)
-/
theorem typeT_two_step_impossible {V C : Type} (H : Girth10Hypergraph V C)
    {a0 b0 x1 a1 b1 x2 a2 b2 : V} {c1 c1' c2 c2' : C}
    (hno_shared : ∀ c, H.inc c a0 → H.inc c b0 → False)
    (hstep1a : ClauseStep H a0 x1 a1 c1)
    (hstep1b : ClauseStep H b0 x1 b1 c1')
    (hred : x2 ≠ x1)
    (hstep2a : ClauseStep H a1 x2 a2 c2)
    (hstep2b : ClauseStep H b1 x2 b2 c2') :
    False := by
  obtain ⟨ha0x1, hx1a1, ha0a1, hc1a0, hc1x1, hc1a1⟩ := hstep1a
  obtain ⟨hb0x1, hx1b1, hb0b1, hc1'b0, hc1'x1, hc1'b1⟩ := hstep1b
  obtain ⟨ha1x2, hx2a2, ha1a2, hc2a1, hc2x2, hc2a2⟩ := hstep2a
  obtain ⟨hb1x2, hx2b2, hb1b2, hc2'b1, hc2'x2, hc2'b2⟩ := hstep2b
  -- Step 1: c1 ≠ c1' (otherwise a0, b0 share c1)
  have hc1_ne_c1' : c1 ≠ c1' := fun h => hno_shared c1 hc1a0 (h ▸ hc1'b0)
  -- Step 2: a1 ≠ b1 (otherwise c1, c1' share both x1 and a1 = b1, a 4-cycle!)
  have ha1_ne_b1 : a1 ≠ b1 := by
    intro h
    exact H.no_4_cycle c1 c1' x1 a1 hc1_ne_c1' hx1a1 hc1x1 hc1a1 hc1'x1 (h ▸ hc1'b1)
  -- Step 3: c2 ≠ c1 (if c2 = c1, then x2 ∈ c1 = {a0, x1, a1}, and x2 ≠ x1, x2 ≠ a1, so x2 = a0)
  by_cases hc2_c1 : c2 = c1
  · -- x2 ∈ c1 = {a0, x1, a1}, so x2 = a0
    have hx2_c1 : H.inc c1 x2 := hc2_c1 ▸ hc2x2
    have h4 := H.size_three c1 a0 x1 a1 x2 hc1a0 hc1x1 hc1a1 hx2_c1
    have hx2_a0 : x2 = a0 := by
      rcases h4 with h | h | h | h | h | h
      · exact absurd h ha0x1
      · exact absurd h ha0a1
      · exact h.symm
      · exact absurd h hx1a1
      · exact absurd h.symm hred
      · exact absurd h ha1x2
    -- Then c2' contains x2 = a0 and b1; check c2' vs c1' and c1
    have hc2'_a0 : H.inc c2' a0 := hx2_a0 ▸ hc2'x2
    by_cases hc2'_c1' : c2' = c1'
    · exact hno_shared c1' (hc2'_c1' ▸ hc2'_a0) hc1'b0
    · by_cases hc2'_c1 : c2' = c1
      · exact H.no_4_cycle c1 c1' x1 b1 hc1_ne_c1' hx1b1 hc1x1 (hc2'_c1 ▸ hc2'b1) hc1'x1 hc1'b1
      · -- 6-cycle: c1 - x1 - c1' - b1 - c2' - a0 - c1!
        exact H.no_6_cycle c1 c1' c2' x1 b1 a0
          hc1_ne_c1' (Ne.symm hc2'_c1') hc2'_c1
          hx1b1 (hx2_a0 ▸ hb1x2) ha0x1
          hc1x1 hc1'x1 hc1'b1 hc2'b1 hc2'_a0 hc1a0
  · -- Symmetric check: c2' = c1'
    by_cases hc2'_c1' : c2' = c1'
    · have hx2_c1' : H.inc c1' x2 := hc2'_c1' ▸ hc2'x2
      have h4 := H.size_three c1' b0 x1 b1 x2 hc1'b0 hc1'x1 hc1'b1 hx2_c1'
      have hx2_b0 : x2 = b0 := by
        rcases h4 with h | h | h | h | h | h
        · exact absurd h hb0x1
        · exact absurd h hb0b1
        · exact h.symm
        · exact absurd h hx1b1
        · exact absurd h.symm hred
        · exact absurd h hb1x2
      have hc2_b0 : H.inc c2 b0 := hx2_b0 ▸ hc2x2
      by_cases hc2_c1' : c2 = c1'
      · exact H.no_4_cycle c1 c1' x1 a1 hc1_ne_c1' hx1a1 hc1x1 hc1a1 hc1'x1 (hc2_c1' ▸ hc2a1)
      · -- 6-cycle: c1' - x1 - c1 - a1 - c2 - b0 - c1'!
        exact H.no_6_cycle c1' c1 c2 x1 a1 b0
          (Ne.symm hc1_ne_c1') (Ne.symm hc2_c1) hc2_c1'
          hx1a1 (hx2_b0 ▸ ha1x2) hb0x1
          hc1'x1 hc1x1 hc1a1 hc2a1 hc2_b0 hc1'b0
    · -- Check if c2 = c1' (would give 4-cycle with c1 on {x1, a1} or 6-cycle)
      by_cases hc2_c1' : c2 = c1'
      · exact H.no_4_cycle c1 c1' x1 a1 hc1_ne_c1' hx1a1 hc1x1 hc1a1 hc1'x1 (hc2_c1' ▸ hc2a1)
      · -- Check if c2' = c1
        by_cases hc2'_c1 : c2' = c1
        · exact H.no_4_cycle c1 c1' x1 b1 hc1_ne_c1' hx1b1 hc1x1 (hc2'_c1 ▸ hc2'b1) hc1'x1 hc1'b1
        · -- Check if c2 = c2' (gives 6-cycle c1 - a1 - c2 - b1 - c1' - x1 - c1!)
          by_cases hc2_c2' : c2 = c2'
          · exact H.no_6_cycle c1 c2 c1' a1 b1 x1
              (Ne.symm hc2_c1) hc2_c1' (Ne.symm hc1_ne_c1')
              ha1_ne_b1 (Ne.symm hx1b1) hx1a1
              hc1a1 hc2a1 (hc2_c2' ▸ hc2'b1) hc1'b1 hc1'x1 hc1x1
          · -- All 4 clauses c1, c2, c2', c1' are pairwise distinct, and
            -- all 4 variables a1, x2, b1, x1 are pairwise distinct -> 8-cycle!
            exact H.no_8_cycle c1 c2 c2' c1' a1 x2 b1 x1
              (Ne.symm hc2_c1) (Ne.symm hc2'_c1) hc1_ne_c1' hc2_c2' hc2_c1' hc2'_c1'
              ha1x2 ha1_ne_b1 (Ne.symm hx1a1) (Ne.symm hb1x2) hred (Ne.symm hx1b1)
              hc1a1 hc2a1 hc2x2 hc2'x2 hc2'b1 hc1'b1 hc1'x1 hc1x1

/--
**Core Lemma 1b (Type-T Step-1 No Shared Clause at Tanner Girth ≥ 10):**
After step 1 from Type-T `(var a0, var b0)` (where `a0, b0` share no clause) via `x1`
through clauses `(c1, c1')` to `(var a1, var b1)`, the endpoints `a1` and `b1` also share
NO clause `c2`. Consequently, NO mixed spoke-vs-clause step `x2 ∈ {a1, b1}` can occur on
step 2 (since the branch not taking a spoke would need a clause containing both `a1` and `b1`).
-/
theorem typeT_step1_no_shared_clause {V C : Type} (H : Girth10Hypergraph V C)
    {a0 b0 x1 a1 b1 : V} {c1 c1' c2 : C}
    (hno_shared : ∀ c, H.inc c a0 → H.inc c b0 → False)
    (hstep1a : ClauseStep H a0 x1 a1 c1)
    (hstep1b : ClauseStep H b0 x1 b1 c1')
    (hc2a1 : H.inc c2 a1) (hc2b1 : H.inc c2 b1) :
    False := by
  obtain ⟨_, hx1a1, _, hc1a0, hc1x1, hc1a1⟩ := hstep1a
  obtain ⟨_, hx1b1, _, hc1'b0, hc1'x1, hc1'b1⟩ := hstep1b
  have hc1_ne_c1' : c1 ≠ c1' := fun h => hno_shared c1 hc1a0 (h ▸ hc1'b0)
  have ha1_ne_b1 : a1 ≠ b1 := fun h =>
    H.no_4_cycle c1 c1' x1 a1 hc1_ne_c1' hx1a1 hc1x1 hc1a1 hc1'x1 (h ▸ hc1'b1)
  by_cases hc2_c1 : c2 = c1
  · exact H.no_4_cycle c1 c1' x1 b1 hc1_ne_c1' hx1b1 hc1x1 (hc2_c1 ▸ hc2b1) hc1'x1 hc1'b1
  · by_cases hc2_c1' : c2 = c1'
    · exact H.no_4_cycle c1 c1' x1 a1 hc1_ne_c1' hx1a1 hc1x1 hc1a1 hc1'x1 (hc2_c1' ▸ hc2a1)
    · -- 6-cycle: c1 - a1 - c2 - b1 - c1' - x1 - c1!
      exact H.no_6_cycle c1 c2 c1' a1 b1 x1
        (Ne.symm hc2_c1) hc2_c1' (Ne.symm hc1_ne_c1')
        ha1_ne_b1 (Ne.symm hx1b1) hx1a1
        hc1a1 hc2a1 hc2b1 hc1'b1 hc1'x1 hc1x1

/--
**Core Lemma 2 (Type-S No-Escape Lemma at Tanner Girth ≥ 10):**
After stepping from Type S `(base, var y)` via `x1 ≠ y` through clause `c = {y, x1, z}`
to `(var x1, var z)`, NO reduced step `x2 ∉ {y, x1, z}` can take valid clause steps
`(c_p, c_q)` on both branches — it forces a 4-cycle or 6-cycle in T(Φ)!
-/
theorem typeS_no_escape_step {V C : Type} (H : Girth10Hypergraph V C)
    {y x1 z x2 a2 b2 : V} {c cp cq : C}
    (hstep1 : ClauseStep H y x1 z c)
    (hx2_ne_y : x2 ≠ y) (hx2_ne_x1 : x2 ≠ x1) (hx2_ne_z : x2 ≠ z)
    (hstep2p : ClauseStep H x1 x2 a2 cp)
    (hstep2q : ClauseStep H z x2 b2 cq) :
    False := by
  obtain ⟨hyx1, hx1z, hyz, hcy, hcx1, hcz⟩ := hstep1
  obtain ⟨hx1x2, hx2a2, hx1a2, hcpx1, hcpx2, hcpa2⟩ := hstep2p
  obtain ⟨hzx2, hx2b2, hzb2, hcqz, hcqx2, hcqb2⟩ := hstep2q
  -- x2 cannot lie in c = {y, x1, z}
  have hx2_not_c : ¬ H.inc c x2 := by
    intro hcx2
    have h4 := H.size_three c y x1 z x2 hcy hcx1 hcz hcx2
    rcases h4 with h | h | h | h | h | h
    · exact hyx1 h
    · exact hyz h
    · exact hx2_ne_y h.symm
    · exact hx1z h
    · exact hx2_ne_x1 h.symm
    · exact hx2_ne_z h.symm
  have hcp_ne_c : cp ≠ c := fun h => hx2_not_c (h ▸ hcpx2)
  have hcq_ne_c : cq ≠ c := fun h => hx2_not_c (h ▸ hcqx2)
  by_cases hcp_cq : cp = cq
  · -- cp = cq shares both x1 and z with c -> 4-cycle!
    exact H.no_4_cycle c cp x1 z (Ne.symm hcp_ne_c) hx1z hcx1 hcz hcpx1 (hcp_cq ▸ hcqz)
  · -- 6-cycle: c - x1 - cp - x2 - cq - z - c!
    exact H.no_6_cycle c cp cq x1 x2 z
      (Ne.symm hcp_ne_c) hcp_cq hcq_ne_c
      hx1x2 (Ne.symm hzx2) (Ne.symm hx1z)
      hcx1 hcpx1 hcpx2 hcqx2 hcqz hcz

end MathFormalization.StallingsCollapse
