import Problems.Hodge.Millennium

/-!
# Which features of a `HodgeData` the Clay statement can see

`cycle_class` carries freedom beyond the anchors.  This file pins down exactly how much of that
freedom the conjecture notices: `HodgeConjecture X d` is a statement about `hodge_class` and
`algebraic_cohomology` only, and `algebraic_cohomology` is by definition the *span of the range* of
`cycle_class`.  So a replacement of the cycle-class map with the same range span produces literally
the same statement, and -- this is the sharper half -- keeps the realization canonical.

That is the precise sense in which the map is pinned: not to a specific geometric definition, but
to its range up to span, with the residual freedom provably invisible to the target.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.ClayInvarianceAudit

universe u1 u2 u3

/-- Replace the cycle-class map of a fixed `HodgeData`, keeping every other field.  The `(p,p)`
requirement is the only constraint any replacement must satisfy. -/
noncomputable def withCycles {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)
    (f : ∀ p : ℕ, d.algebraic_cycle p → d.cohomology_q (2 * p))
    (hf : ∀ (p : ℕ) (Z : d.algebraic_cycle p),
      d.extension_of_scalars_qc (2 * p) (f p Z) ∈ d.hodge_subspace (2 * p) p p) :
    HodgeData.{u1, u2, u3} X :=
  { d with cycle_class := f, cycle_class_is_pp := hf }

/-- The algebraic cohomology of a replaced map is the span of the new range, by definition. -/
theorem withCycles_algebraic_cohomology {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X)
    (f : ∀ p : ℕ, d.algebraic_cycle p → d.cohomology_q (2 * p))
    (hf : ∀ (p : ℕ) (Z : d.algebraic_cycle p),
      d.extension_of_scalars_qc (2 * p) (f p Z) ∈ d.hodge_subspace (2 * p) p p) (p : ℕ) :
    (withCycles d f hf).algebraic_cohomology p = Submodule.span ℚ (Set.range (f p)) := rfl

/-- Replacing the cycle-class map does not change the Hodge class spaces: `hodge_class` does not
read it. -/
theorem withCycles_hodge_class {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)
    (f : ∀ p : ℕ, d.algebraic_cycle p → d.cohomology_q (2 * p))
    (hf : ∀ (p : ℕ) (Z : d.algebraic_cycle p),
      d.extension_of_scalars_qc (2 * p) (f p Z) ∈ d.hodge_subspace (2 * p) p p) (p : ℕ) :
    (withCycles d f hf).hodge_class p = d.hodge_class p := rfl

/-- Coherence survives the replacement, since it only mentions `hodge_subspace` and `hodge_class`. -/
theorem withCycles_coherent {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)
    (f : ∀ p : ℕ, d.algebraic_cycle p → d.cohomology_q (2 * p))
    (hf : ∀ (p : ℕ) (Z : d.algebraic_cycle p),
      d.extension_of_scalars_qc (2 * p) (f p Z) ∈ d.hodge_subspace (2 * p) p p)
    (coh : HodgeDataCoherence d) : HodgeDataCoherence (withCycles d f hf) :=
  ⟨coh.hodge_subspace_eq_bot_of_degree_ne, coh.hodge_class_eq_hodge_class_filtration⟩

/-- **The invariance.**  A replacement with the same range span leaves the Hodge conjecture
unchanged, in both directions. -/
theorem hodgeConjecture_withCycles_iff {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X)
    (f : ∀ p : ℕ, d.algebraic_cycle p → d.cohomology_q (2 * p))
    (hf : ∀ (p : ℕ) (Z : d.algebraic_cycle p),
      d.extension_of_scalars_qc (2 * p) (f p Z) ∈ d.hodge_subspace (2 * p) p p)
    (hspan : ∀ p : ℕ, Submodule.span ℚ (Set.range (f p)) = d.algebraic_cohomology p) :
    _root_.MillenniumHodge.HodgeConjecture X (withCycles d f hf) ↔
      _root_.MillenniumHodge.HodgeConjecture X d := by
  refine forall_congr' fun p => ?_
  rw [withCycles_algebraic_cohomology d f hf p, hspan p, withCycles_hodge_class d f hf p]
  exact Iff.rfl

end Tests.Hodge.ClayInvarianceAudit