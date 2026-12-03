import Tests.Hodge.K3Shape
open MillenniumHodge VarietyDefinition

/-!
# The K3 package is coherent -- so it is a legitimate model, not just a shape

`K3Shape.lean` builds `k3Data` and proves the Hodge conjecture holds there with real content
(`k3Data_has_content`, `k3Data_conjecture_one`).  But a `HodgeData` is only admissible if it is
**coherent**: off-degree summands must vanish, and the class space must agree with the filtration space.

Neither was checked there.  This file closes that gap, so `k3Data` stands as a complete model:

* `k3Data_coherent` -- `HodgeDataCoherence (k3Data X)` holds.
* `k3Data_coherent_with_content` -- and it does so while the degree-1 class space is a genuine
  20-dimensional lattice, i.e. the coherence is not achieved by collapsing to `⊥` or `⊤`.

That last theorem is the point: a model can satisfy every structural anchor **and** carry non-trivial
Hodge-theoretic content.  Every earlier coherent model in this PR got coherence by being degenerate; this
one does not.
-/

namespace Tests.Hodge.K3Coherence

open Tests.Hodge.K3Shape

/-- The subspace formula, unfolded so rewrites can key on it. -/
theorem k3_subspace_formula (X : SmoothProjectiveVariety ℂ) (n p q : ℕ) :
    (k3Data X).hodge_subspace n p q =
      if p = 1 ∧ q = 1 ∧ n = 2 then picardC else (⊥ : Submodule ℂ (Fin 22 → ℂ)) := rfl

/-- Off-degree summands vanish. -/
theorem k3_subspace_eq_bot_of_degree_ne (X : SmoothProjectiveVariety ℂ) {n p q : ℕ}
    (h : p + q ≠ n) : (k3Data X).hodge_subspace n p q = ⊥ := by
  rw [k3_subspace_formula]
  exact if_neg (by rintro ⟨h1, h2, h3⟩; omega)

/-- The only nonzero summand sits at `(1,1)` in degree 2. -/
theorem k3_subspace_two_one_one (X : SmoothProjectiveVariety ℂ) :
    (k3Data X).hodge_subspace (2 * 1) 1 1 = picardC := by
  rw [k3_subspace_formula]
  exact if_pos ⟨rfl, rfl, rfl⟩

/-- The filtration at degree 2, level 1 is the Picard lattice: only `(1,1)` contributes. -/
theorem k3_filtration_two_one (X : SmoothProjectiveVariety ℂ) :
    (k3Data X).hodge_filtration (2 * 1) 1 = picardC := by
  refine le_antisymm ?_ ?_
  · rw [HodgeData.hodge_filtration]
    refine iSup_le fun a => iSup_le fun ha => iSup_le fun han => ?_
    by_cases h : a = 1
    · subst h
      rw [show 2 * 1 - 1 = 1 from rfl, k3_subspace_two_one_one]
    · have hb : (k3Data X).hodge_subspace (2 * 1) a (2 * 1 - a) = ⊥ := by
        rw [k3_subspace_formula]
        exact if_neg (by rintro ⟨h1, -, -⟩; exact h h1)
      rw [hb]
      exact bot_le
  · rw [← k3_subspace_two_one_one]
    exact HodgeData.hodge_subspace_le_hodge_filtration (k3Data X) (2 * 1) 1 1 le_rfl (by omega)

/-- In degree 1 the class space and the filtration space coincide -- the Picard lattice. -/
theorem k3_class_eq_filtration_one (X : SmoothProjectiveVariety ℂ) :
    (k3Data X).hodge_class 1 = (k3Data X).hodge_class_filtration 1 := by
  rw [HodgeData.hodge_class, HodgeData.hodge_class_filtration, k3_filtration_two_one]
  rw [k3_subspace_two_one_one]

/-- In every other degree both sides are bottom, because the `(p,p)` summand is. -/
theorem k3_class_eq_filtration_of_ne_one (X : SmoothProjectiveVariety ℂ) {p : ℕ} (hp : p ≠ 1) :
    (k3Data X).hodge_class p = (k3Data X).hodge_class_filtration p := by
  have hpp : (k3Data X).hodge_subspace (2 * p) p p = ⊥ := by
    rw [k3_subspace_formula]
    exact if_neg (by rintro ⟨h1, -, -⟩; exact hp h1)
  have hfil : (k3Data X).hodge_filtration (2 * p) p = ⊥ := by
    rw [HodgeData.hodge_filtration]
    refine iSup_eq_bot.mpr fun a => iSup_eq_bot.mpr fun ha => iSup_eq_bot.mpr fun han => ?_
    by_cases h : a = p
    · subst h
      rw [show 2 * a - a = a from by omega]
      exact hpp
    · rw [k3_subspace_formula]
      exact if_neg (by rintro ⟨-, h2, h3⟩; omega)
  rw [HodgeData.hodge_class, HodgeData.hodge_class_filtration, hpp, hfil]

/-- **The K3 package is coherent.** -/
theorem k3Data_coherent (X : SmoothProjectiveVariety ℂ) : HodgeDataCoherence (k3Data X) := by
  refine ⟨?_, ?_⟩
  · intro n p q hdeg
    exact k3_subspace_eq_bot_of_degree_ne X hdeg
  · intro p
    by_cases hp : p = 1
    · subst hp
      exact k3_class_eq_filtration_one X
    · exact k3_class_eq_filtration_of_ne_one X hp

/-- **Coherence with content.**  The package is coherent AND its degree-1 class space is the genuine
20-dimensional Picard lattice -- neither `⊥` nor `⊤`.  So the structural anchors do not force
degeneracy. -/
theorem k3Data_coherent_with_content (X : SmoothProjectiveVariety ℂ) :
    HodgeDataCoherence (k3Data X) ∧ (k3Data X).hodge_class 1 = picardQ ∧
      (k3Data X).hodge_class 1 ≠ ⊥ ∧ (k3Data X).hodge_class 1 ≠ ⊤ :=
  ⟨k3Data_coherent X, k3Data_hodge_class_one X,
    (k3Data_has_content X).2.1, ((k3Data_has_content X).2.2).1⟩

end Tests.Hodge.K3Coherence