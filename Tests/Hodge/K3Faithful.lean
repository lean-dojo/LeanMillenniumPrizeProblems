import Tests.Hodge.K3Shape
import Tests.Hodge.K3Coherence
open MillenniumHodge VarietyDefinition

/-!
# A faithful K3 package: `H^{2,0} ⊕ H^{1,1} ⊕ H^{0,2} = H^2`

`K3Shape.k3Data` carries only the `(1,1)` summand, so its decomposition does **not** span `H^2`
(`k3Data_decomposition_does_not_span`).  A genuine K3 satisfies

    H^2 = H^{2,0} ⊕ H^{1,1} ⊕ H^{0,2},     1 + 20 + 1 = 22 = b_2,

and this file builds exactly that shape: the three summands, their pairwise disjointness, and the
spanning of `H^2`.
-/

namespace Tests.Hodge.K3Faithful

open Tests.Hodge.K3Shape

/-- `H^{2,0}`: supported only on coordinate 20. -/
def h20C : Submodule ℂ (Fin 22 → ℂ) where
  carrier := {v | ∀ i : Fin 22, (i : ℕ) ≠ 20 → v i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by intro a b ha hb i hi; simp [ha i hi, hb i hi]
  smul_mem' := by intro c a ha i hi; simp [ha i hi]

/-- `H^{0,2}`: supported only on coordinate 21. -/
def h02C : Submodule ℂ (Fin 22 → ℂ) where
  carrier := {v | ∀ i : Fin 22, (i : ℕ) ≠ 21 → v i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by intro a b ha hb i hi; simp [ha i hi, hb i hi]
  smul_mem' := by intro c a ha i hi; simp [ha i hi]

theorem picardC_disjoint_h20C : (picardC ⊓ h20C) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro v hv
  obtain ⟨h1, h2⟩ := hv
  rw [Submodule.mem_bot]
  funext i
  by_cases hi : (i : ℕ) = 20
  · have hie : i = (20 : Fin 22) := Fin.ext hi
    simp only [hie, h1.1, Pi.zero_apply]
  · exact h2 i hi

theorem picardC_disjoint_h02C : (picardC ⊓ h02C) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro v hv
  obtain ⟨h1, h2⟩ := hv
  rw [Submodule.mem_bot]
  funext i
  by_cases hi : (i : ℕ) = 21
  · have hie : i = (21 : Fin 22) := Fin.ext hi
    simp only [hie, h1.2, Pi.zero_apply]
  · exact h2 i hi

theorem h20C_disjoint_h02C : (h20C ⊓ h02C) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro v hv
  obtain ⟨h1, h2⟩ := hv
  rw [Submodule.mem_bot]
  funext i
  by_cases hi : (i : ℕ) = 20
  · have hne : (i : ℕ) ≠ 21 := by rw [hi]; decide
    exact h2 i hne
  · exact h1 i hi

/-- The summand pattern: `(1,1)` gets the Picard lattice, `(2,0)` and `(0,2)` get their lines,
everything else is bottom. -/
noncomputable def k3fSubspace (n p q : ℕ) : Submodule ℂ (Fin 22 → ℂ) :=
  if p = 1 ∧ q = 1 ∧ n = 2 then picardC
  else if p = 2 ∧ q = 0 ∧ n = 2 then h20C
  else if p = 0 ∧ q = 2 ∧ n = 2 then h02C
  else ⊥

theorem k3fSubspace_11 : k3fSubspace 2 1 1 = picardC := by
  rw [k3fSubspace]; exact if_pos ⟨rfl, rfl, rfl⟩

theorem k3fSubspace_20 : k3fSubspace 2 2 0 = h20C := by
  rw [k3fSubspace]
  rw [if_neg (by decide : ¬ (2 = 1 ∧ 0 = 1 ∧ 2 = 2))]
  exact if_pos ⟨rfl, rfl, rfl⟩

theorem k3fSubspace_02 : k3fSubspace 2 0 2 = h02C := by
  rw [k3fSubspace]
  rw [if_neg (by decide : ¬ (0 = 1 ∧ 2 = 1 ∧ 2 = 2))]
  rw [if_neg (by decide : ¬ (0 = 2 ∧ 2 = 0 ∧ 2 = 2))]
  exact if_pos ⟨rfl, rfl, rfl⟩

/-- Every vector splits into the three parts, coordinatewise. -/
theorem decompose (v : Fin 22 → ℂ) :
    ∃ a ∈ picardC, ∃ b ∈ h20C, ∃ c ∈ h02C, a + b + c = v := by
  refine ⟨fun i => if ((i:ℕ) = 20 ∨ (i:ℕ) = 21) then 0 else v i, ?_,
    fun i => if (i:ℕ) = 20 then v i else 0, ?_,
    fun i => if (i:ℕ) = 21 then v i else 0, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · show (if (((20 : Fin 22):ℕ) = 20 ∨ ((20 : Fin 22):ℕ) = 21) then (0:ℂ) else v 20) = 0
      simp
    · show (if (((21 : Fin 22):ℕ) = 20 ∨ ((21 : Fin 22):ℕ) = 21) then (0:ℂ) else v 21) = 0
      simp
  · intro i hi
    show (if (i:ℕ) = 20 then v i else 0) = 0
    rw [if_neg hi]
  · intro i hi
    show (if (i:ℕ) = 21 then v i else 0) = 0
    rw [if_neg hi]
  · funext i
    by_cases h20 : (i:ℕ) = 20
    · simp [h20]
    · by_cases h21 : (i:ℕ) = 21
      · simp [h21]
      · simp [h20, h21]

/-- **Her: the three parts fill the whole group.** -/
theorem top_eq_sup : (⊤ : Submodule ℂ (Fin 22 → ℂ)) = picardC ⊔ h20C ⊔ h02C := by
  refine le_antisymm ?_ le_top
  intro v _
  obtain ⟨a, ha, b, hb, c, hc, hsum⟩ := decompose v
  rw [← hsum, Submodule.mem_sup]
  refine ⟨a + b, ?_, c, hc, by abel⟩
  rw [Submodule.mem_sup]
  exact ⟨a, ha, b, hb, rfl⟩

/-- **The decomposition spans `H^2`.** -/
theorem k3f_decomposition_spans (X : SmoothProjectiveVariety ℂ) :
    (⨆ p : ℕ, ⨆ q : ℕ, ⨆ (_h : p + q = 2), k3fSubspace 2 p q) = ⊤ := by
  have hge : (picardC ⊔ h20C ⊔ h02C) ≤
      ⨆ p : ℕ, ⨆ q : ℕ, ⨆ (_h : p + q = 2), k3fSubspace 2 p q := by
    rw [← k3fSubspace_11, ← k3fSubspace_20, ← k3fSubspace_02]
    refine sup_le (sup_le ?_ ?_) ?_
    · exact le_iSup_of_le 1 (le_iSup_of_le 1 (le_iSup_of_le rfl le_rfl))
    · exact le_iSup_of_le 2 (le_iSup_of_le 0 (le_iSup_of_le rfl le_rfl))
    · exact le_iSup_of_le 0 (le_iSup_of_le 2 (le_iSup_of_le rfl le_rfl))
  exact le_antisymm le_top (top_eq_sup ▸ hge)

end Tests.Hodge.K3Faithful
