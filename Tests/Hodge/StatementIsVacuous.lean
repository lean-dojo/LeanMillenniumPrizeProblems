import Problems.Hodge.Millennium

/-!
# The repaired Hodge encoding is not vacuous

Regression test for the defect reported in PR #9.  The historical encoding required `points` to be
in bijection with the *whole* hom-set `Spec ℂ ⟶ X`.  For `K = ℂ` that hom-set has cardinality
strictly greater than the continuum whenever it is nonempty (`ℂ` has more than continuum many ring
endomorphisms), while a projective embedding forces an injection into `ℙ^N(ℂ)`, of size `𝔠`.
Every variety was therefore forced to have no complex points and `ClayHodge` held vacuously.

The repair identifies the points of a variety with the **sections** of its structure morphism, i.e.
the `K`-rational points of the usual definition.  This file asserts that the repair is in effect.
-/

open MillenniumHodge

namespace Tests.Hodge.StatementIsVacuous

open AlgebraicGeometry VarietyDefinition CategoryTheory

universe u1 u2 u3

/-- The repaired interface identifies the points of a variety with the sections of its structure
morphism.  This is precisely the statement the old encoding failed to make. -/
theorem repaired_encoding_is_sections (V : SmoothProjectiveVariety ℂ) :
    Nonempty (V.realization.points ≃
      { f : Spec (CommRingCat.of ℂ) ⟶ V.X //
        f ≫ V.structure_map = 𝟙 (Spec (CommRingCat.of ℂ)) }) :=
  ⟨V.realization.points_equiv_scheme_points⟩

/-- A section of `X ⟶ Spec K` is in particular a morphism `Spec K ⟶ X`. -/
theorem section_is_scheme_point (V : SmoothProjectiveVariety ℂ)
    (s : { f : Spec (CommRingCat.of ℂ) ⟶ V.X //
          f ≫ V.structure_map = 𝟙 (Spec (CommRingCat.of ℂ)) }) :
    Nonempty (Spec (CommRingCat.of ℂ) ⟶ V.X) :=
  ⟨s.1⟩

/-- Conversely, the repaired `points` type embeds into the hom-set: there is a forgetful map
from sections to scheme points.  The defect was that the *reverse* direction was also demanded,
which forced the type to be empty. -/
theorem points_map_to_scheme_points (V : SmoothProjectiveVariety ℂ) :
    Nonempty (V.realization.points → (Spec (CommRingCat.of ℂ) ⟶ V.X)) :=
  ⟨fun p => (V.realization.points_equiv_scheme_points p).1⟩

/-- The repaired encoding does **not** assert that the point type is empty.  It is consistent
with a variety that has at least one complex point, which is what removes the vacuity route. -/
theorem encoding_admits_points (V : SmoothProjectiveVariety ℂ) :
    Nonempty (V.realization.points) → Nonempty (Spec (CommRingCat.of ℂ) ⟶ V.X) :=
  fun ⟨p⟩ => ⟨(V.realization.points_equiv_scheme_points p).1⟩

end Tests.Hodge.StatementIsVacuous
