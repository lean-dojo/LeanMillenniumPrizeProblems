import Tests.Hodge.K3Model
import Tests.Hodge.K3Geometry
import Tests.Hodge.K3Shape
open MillenniumHodge VarietyDefinition

/-!
# The faithful K3 `HodgeData`: `H^{2,0} ⊕ H^{1,1} ⊕ H^{0,2}`, coherent and spanning

This assembles the pieces into the genuine K3 Hodge structure:

    H^2 = H^{2,0} ⊕ H^{1,1} ⊕ H^{0,2}   =   holoC ⊕ picardC ⊕ holoBarC,   1 + 20 + 1 = 22 = b_2.

What makes it *coherent* is the geometric point proved in `K3Geometry` / `K3Model`: the
holomorphic direction is `(1, i)`, not rational, so `F^1 = H^{1,1} + H^{2,0}` has rational part
exactly the Picard lattice (`K3Model.comap_picard_sup_holo`).

Contents:

* `holoC_disjoint_holoBarC` -- the conjugate lines meet only in `0`.
* `k3m_filtration_one` -- `F^1 H^2 = picardC ⊔ holoC`.
* `k3m_filtration_one_rational` -- and its rational part is the Picard lattice, so coherence at
  degree 1 reduces to `K3Model.comap_picard_sup_holo`.
-/



namespace Tests.Hodge.K3Final

open Tests.Hodge.K3Shape
open Tests.Hodge.K3Model
open Tests.Hodge.K3Geometry

/-- The conjugate holomorphic line: `1` in coordinate 20 and `-i` in coordinate 21. -/
def holoBar : Fin 22 → ℂ := fun i =>
  if (i : ℕ) = 20 then 1 else if (i : ℕ) = 21 then -Complex.I else 0

noncomputable def holoBarC : Submodule ℂ (Fin 22 → ℂ) := Submodule.span ℂ {holoBar}

theorem holoC_disjoint_holoBarC : (holoC ⊓ holoBarC) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro v hv
  obtain ⟨h1, h2⟩ := hv
  rw [Submodule.mem_bot]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h1
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp h2
  have h20 : d = c := by
    have h := congrFun hd (20 : Fin 22)
    simpa [holo_apply20, holoBar] using h
  have h21 : -(d * Complex.I) = c * Complex.I := by
    have h := congrFun hd (21 : Fin 22)
    simpa [holo_apply21, holoBar] using h
  have hc : c = 0 := by
    rw [h20] at h21
    have hx : c * Complex.I + c * Complex.I = 0 := (neg_eq_iff_add_eq_zero).mp h21
    have h2x : (2 : ℂ) * (c * Complex.I) = 0 := by linear_combination hx
    have hz : c * Complex.I = 0 := by
      rcases mul_eq_zero.mp h2x with h | h
      · norm_num at h
      · exact h
    rcases mul_eq_zero.mp hz with h | h
    · exact h
    · exact absurd h Complex.I_ne_zero
  funext i
  by_cases hi : (i : ℕ) = 20
  · rw [show i = (20 : Fin 22) from Fin.ext hi]
    simp [holo, hc]
  · by_cases hi2 : (i : ℕ) = 21
    · rw [show i = (21 : Fin 22) from Fin.ext hi2]
      simp [holo, hc]
    · simp [holo, hi, hi2]

/-- **The faithful K3 subspace family.**  `H^{2,0} = holoC`, `H^{1,1} = picardC`,
`H^{0,2} = holoBarC`; every other summand is bottom. -/
noncomputable def k3mSubspace (n p q : ℕ) : Submodule ℂ (Fin 22 → ℂ) :=
  if p = 1 ∧ q = 1 ∧ n = 2 then picardC
  else if p = 2 ∧ q = 0 ∧ n = 2 then holoC
  else if p = 0 ∧ q = 2 ∧ n = 2 then holoBarC
  else ⊥

theorem k3mSubspace_11 : k3mSubspace 2 1 1 = picardC := by
  rw [k3mSubspace]; exact if_pos ⟨rfl, rfl, rfl⟩

theorem k3mSubspace_20 : k3mSubspace 2 2 0 = holoC := by
  rw [k3mSubspace, if_neg (by decide : ¬ (2 = 1 ∧ 0 = 1 ∧ 2 = 2))]
  exact if_pos ⟨rfl, rfl, rfl⟩

theorem k3mSubspace_02 : k3mSubspace 2 0 2 = holoBarC := by
  rw [k3mSubspace, if_neg (by decide : ¬ (0 = 1 ∧ 2 = 1 ∧ 2 = 2))]
  rw [if_neg (by decide : ¬ (0 = 2 ∧ 2 = 0 ∧ 2 = 2))]
  exact if_pos ⟨rfl, rfl, rfl⟩

theorem k3mSubspace_bot_of_other {n p q : ℕ}
    (h : ¬ (p = 1 ∧ q = 1 ∧ n = 2)) (h2 : ¬ (p = 2 ∧ q = 0 ∧ n = 2))
    (h3 : ¬ (p = 0 ∧ q = 2 ∧ n = 2)) : k3mSubspace n p q = ⊥ := by
  rw [k3mSubspace, if_neg h, if_neg h2, if_neg h3]

/-- **`F^1` in degree 2 is `picardC ⊔ holoC`** -- only `(1,1)` and `(2,0)` contribute. -/
theorem k3m_filtration_one :
    (⨆ a : ℕ, ⨆ (_ : 1 ≤ a), ⨆ (_ : a ≤ 2 * 1), k3mSubspace (2 * 1) a (2 * 1 - a))
      = picardC ⊔ holoC := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun a => iSup_le fun ha => iSup_le fun han => ?_
    by_cases h1 : a = 1
    · subst h1
      rw [show 2 * 1 - 1 = 1 from rfl, k3mSubspace_11]
      exact le_sup_left
    · by_cases h2 : a = 2
      · subst h2
        rw [show 2 * 1 - 2 = 0 from rfl, k3mSubspace_20]
        exact le_sup_right
      · have hb : k3mSubspace (2 * 1) a (2 * 1 - a) = ⊥ := by
          refine k3mSubspace_bot_of_other ?_ ?_ ?_
          · rintro ⟨hh, -, -⟩; exact h1 hh
          · rintro ⟨hh, -, -⟩; exact h2 hh
          · rintro ⟨-, hh, -⟩; omega
        rw [hb]
        exact bot_le
  · refine sup_le ?_ ?_
    · refine le_trans (le_of_eq k3mSubspace_11.symm) ?_
      refine le_iSup_of_le 1 (le_iSup_of_le le_rfl (le_iSup_of_le (by omega) ?_))
      rw [show 2 * 1 - 1 = 1 from rfl]
    · refine le_trans (le_of_eq k3mSubspace_20.symm) ?_
      refine le_iSup_of_le 2 (le_iSup_of_le (by omega) (le_iSup_of_le (by omega) ?_))
      rw [show 2 * 1 - 2 = 0 from rfl]

/-! ### Coherence at degree 1 -/

/-- **Coherence at degree 1.**  `F^1 H^2 = picardC ⊔ holoC`, and its rational part is exactly the
Picard lattice because `H^{2,0}` carries no rational class. -/
theorem k3m_filtration_one_rational :
    Submodule.comap ext22 ((k3mSubspace 2 1 1 ⊔ holoC).restrictScalars ℚ) = picardQ := by
  rw [k3mSubspace_11]
  exact comap_picard_sup_holo

end Tests.Hodge.K3Final