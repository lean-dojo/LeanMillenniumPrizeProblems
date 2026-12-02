import Problems.Hodge.Millennium
import Mathlib.Analysis.Complex.Cardinality

/-!
# Probe: the old vacuity proof no longer goes through

Not part of the default build.  This file replays the decisive step of the pre-repair vacuity
argument and must fail to compile.

Before the repair `points_equiv_scheme_points` was a bijection with the *whole* hom-set
`Spec ℂ ⟶ X`.  The argument bounded that hom-set by `𝔠` using the projective embedding and
concluded `IsEmpty (Spec ℂ ⟶ X)`, hence `IsEmpty points`, hence vanishing Betti cohomology, hence
`ClayHodge`.

With points now being the *sections*, the first step is unavailable: the embedding bounds the
section type, which says nothing about the full hom-set.
-/

open MillenniumHodge

namespace Probe.HodgeResistsVacuity

open AlgebraicGeometry VarietyDefinition CategoryTheory Cardinal

universe u1 u2 u3

/-- The old argument's first move: bound the *whole* hom-set by the projective embedding.
    With the repaired encoding the embedding applies to `points`, not to the hom-set. -/
theorem old_bound_fails (V : SmoothProjectiveVariety ℂ) :
    Cardinal.mk (Spec (CommRingCat.of ℂ) ⟶ V.X) ≤
      Cardinal.mk (Projectivization ℂ (Fin (V.realization.projective_embedding.ambient_dimension + 1) → ℂ)) := by
  exact Cardinal.mk_le_of_injective V.realization.projective_embedding.injective

end Probe.HodgeResistsVacuity
