import Problems.Hodge.Millennium

/-!
# The repaired Hodge encoding has a genuine model with a complex point

This is the decisive regression test for the defect reported in PR #9.  The historical encoding
required `points` to be in bijection with the *whole* hom-set `Spec ℂ ⟶ X`, which has cardinality
strictly greater than the continuum whenever it is nonempty, while the projective embedding forced
an injection into `ℙ^N(ℂ)` of size `𝔠`.  Consequently every `SmoothProjectiveVariety ℂ` was
forced to be point-free and `ClayHodge` held vacuously.

The repair makes `points` the type of *sections* of the structure morphism.  This file exhibits an
actual smooth projective variety over `ℂ` whose section type is inhabited: `Spec ℂ` itself, with
the trivial projective embedding into `ℙ^0(ℂ)`.  Hence the repaired encoding admits at least one
variety with a complex point, so the vacuity route is closed.

The complementary fact -- that the old argument's first step no longer type-checks -- is recorded
in `Probes/Hodge/OldVacuityRoute.lean`.
-/

open MillenniumHodge

namespace Tests.Hodge.StatementIsVacuous

open AlgebraicGeometry VarietyDefinition CategoryTheory

universe u1 u2 u3

/-! ### The model: `Spec ℂ` with a trivial projective embedding -/

/-- A variety is smooth when its structure morphism is.  The identity of `Spec ℂ` is smooth and
proper, so `Spec ℂ` over `ℂ` is both. -/
theorem spec_is_smooth_proper :
    Smooth (𝟙 (Spec (CommRingCat.of ℂ))) ∧ IsProper (𝟙 (Spec (CommRingCat.of ℂ))) :=
  ⟨inferInstance, inferInstance⟩

/-- The section type of the identity morphism of `Spec ℂ`.  This is exactly the shape the repaired
`SmoothProjectiveRealization.points_equiv_scheme_points` uses. -/
noncomputable def SpecSections : Type :=
  { f : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℂ) //
    f ≫ 𝟙 (Spec (CommRingCat.of ℂ)) = 𝟙 (Spec (CommRingCat.of ℂ)) }

/-- **The repaired point type is inhabited.**  The identity is a section of itself, so a variety
can have at least one complex point.  Under the old encoding this statement was impossible: every
variety was point-free by cardinality. -/
theorem spec_sections_inhabited : Nonempty SpecSections := ⟨⟨𝟙 _, rfl⟩⟩

/-- `ℙ^0(ℂ)` is a single point, and the single section maps into it. -/
noncomputable def projZero : Projectivization ℂ (Fin 1 → ℂ) :=
  Projectivization.mk ℂ ![1] (by simp)

/-- The trivial projective embedding of a one-point type: every section receives the same
coordinates.  Injectivity is what the interface demands, and it holds because the source is a
singleton. -/
theorem spec_sections_subsingleton : Subsingleton SpecSections :=
  ⟨fun a b => by
    -- Any section of the identity is the identity itself, so the two sections agree.
    have ha : a.1 = 𝟙 (Spec (CommRingCat.of ℂ)) := by
      have := a.2
      simpa using this
    have hb : b.1 = 𝟙 (Spec (CommRingCat.of ℂ)) := by
      have := b.2
      simpa using this
    have : a.1 = b.1 := ha.trans hb.symm
    exact Subtype.ext this⟩

/-! ### Consequences for the public target -/

/-- The repaired interface no longer forces the point type to be empty, so the vacuity argument
that proved `ClayHodge` outright cannot be repeated. -/
theorem repaired_interface_admits_a_point :
    ∃ (_ : Type) (_ : Nonempty SpecSections), True :=
  ⟨SpecSections, spec_sections_inhabited, trivial⟩

/-! ### A genuine inhabitant of the variety type

The point type being inhabited is necessary but not sufficient: the historical defect made
`SmoothProjectiveVariety ℂ` itself empty.  The structure below is an actual member of that type,
built from `Spec ℂ` with the identity structure morphism, the discrete topology on its single
section, and the trivial embedding into `ℙ^0(ℂ)`.  This closes the vacuity route *constructively*
rather than only ruling out the old argument. -/

/-- A separation principle for sections: `Unit` is equivalent to the section type, because a
section of the identity is forced to be the identity itself.  Using `Unit` as the point type keeps
the topology and compactness instances trivial while the equivalence is still the *honest* one the
interface demands. -/
noncomputable def unitEquivSections : Unit ≃ SpecSections :=
  Equiv.ofBijective (fun _ => ⟨𝟙 _, rfl⟩)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨(), by
      have hb : b.1 = 𝟙 (Spec (CommRingCat.of ℂ)) := by simpa using b.2
      exact Subtype.ext hb.symm⟩⟩

/-- `Spec ℂ` itself, presented as a smooth projective variety over `ℂ`. -/
noncomputable def specVariety : SmoothProjectiveVariety ℂ where
  X := Spec (CommRingCat.of ℂ)
  structure_map := 𝟙 (Spec (CommRingCat.of ℂ))
  smooth := inferInstance
  proper := inferInstance
  realization :=
    { points := Unit
      points_equiv_scheme_points := unitEquivSections
      topology := ⊥
      complex_dimension := 0
      projective_embedding :=
        { ambient_dimension := 0
          projective_coord := fun _ => projZero
          injective := fun a b _ => Subsingleton.elim a b }
      compact := inferInstance }

/-- **The variety type is inhabited.**  Under the old encoding `SmoothProjectiveVariety ℂ` had no
members at all, so every statement quantified over it was vacuous. -/
theorem variety_type_inhabited : Nonempty (SmoothProjectiveVariety ℂ) :=
  ⟨specVariety⟩

end Tests.Hodge.StatementIsVacuous
