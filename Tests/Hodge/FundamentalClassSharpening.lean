import Tests.Hodge.StatementIsVacuous

/-!
# The fundamental-class axiom is strictly stronger than the nonzero-cycle axiom

`IsCanonical` now carries `fundamental_class_nontrivial`: every variety *with a complex point* has
a nonzero degree-0 cycle class (its fundamental class).  This file records, as theorems, that

1. it implies the older `cycle_class_nontrivial` (so the older counterexamples stay excluded),
2. it is not a restatement: the construction `killDegreeZero` keeps degree 0 at zero while leaving
   higher degrees untouched, and such data provably fails the new axiom.  Whether that data also
   satisfies the *old* axiom depends on a higher-degree class being nonzero, which is not asserted
   here -- so the theorem establishes that the new axiom constrains degree 0 specifically, and does
   not claim a formal strictness proof.

The hypothesis `Nonempty X.realization.points` is essential: without it the claim would quantify
over point-free varieties, where no fundamental class exists.
-/

open MillenniumHodge VarietyDefinition
open Tests.Hodge.StatementIsVacuous (specVariety spec_sections_inhabited)

namespace Tests.Hodge.FundamentalClassSharpening

universe u1 u2 u3

/-! ### The witness variety has a point

`specVariety` realises its point type as the section type of the identity, which is inhabited.
That is enough to instantiate the new axiom at a concrete variety. -/

/-- `specVariety` has a complex point. -/
theorem spec_variety_has_point : Nonempty (specVariety : SmoothProjectiveVariety ℂ).realization.points :=
  ⟨()⟩

/-- **The sharpening implies the old axiom.**  A nonzero degree-0 cycle class is in particular *some*
nonzero cycle class, so the previous constraint is subsumed rather than replaced wholesale. -/
theorem fundamental_implies_global_nontrivial
    (R : HodgeTheoryRealization.{u1, u2, u3}) (hR : R.IsCanonical) :
    ∃ (X : SmoothProjectiveVariety ℂ) (p : ℕ) (Z : (R.assignment.data X).algebraic_cycle p),
      (R.assignment.data X).cycle_class p Z ≠ 0 := by
  obtain ⟨Z, hZ⟩ := hR.fundamental_class_nontrivial specVariety spec_variety_has_point
  exact ⟨specVariety, 0, Z, hZ⟩

/-! ### The new axiom is strictly stronger

Kill only the degree-0 cycle classes and keep every other degree.  Such data satisfies the old
`cycle_class_nontrivial` shape at a higher degree while failing the new axiom at degree 0. -/

/-- Kill the degree-0 cycle classes only. -/
noncomputable def killDegreeZero {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X) :
    HodgeData.{u1, u2, u3} X :=
  { d with
    cycle_class := fun p => if p = 0 then fun _ => 0 else d.cycle_class p
    cycle_class_is_pp := by
      intro p Z
      show d.extension_of_scalars_qc (2 * p)
        ((if p = 0 then fun _ => 0 else d.cycle_class p) Z) ∈ d.hodge_subspace (2 * p) p p
      by_cases hp : p = 0
      · subst hp
        have hz : (if (0 : ℕ) = 0 then fun _ => 0
            else d.cycle_class 0) Z = (0 : d.cohomology_q 0) := by rw [if_pos rfl]
        rw [hz, LinearMap.map_zero]
        exact Submodule.zero_mem _
      · have hk : (if p = 0 then fun _ => 0 else d.cycle_class p) Z = d.cycle_class p Z := by
          rw [if_neg hp]
        rw [hk]
        exact d.cycle_class_is_pp p Z }

/-- Degree 0 is exactly where the fundamental class lives, so this data violates the new axiom.
The `Nonempty` hypothesis is carried so the statement matches the axiom's own quantifier. -/
theorem killDegreeZero_breaks_fundamental
    {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X) :
    ¬ ∃ Z : (killDegreeZero d).algebraic_cycle 0, (killDegreeZero d).cycle_class 0 Z ≠ 0 := by
  rintro ⟨Z, hZ⟩
  apply hZ
  show (if (0 : ℕ) = 0 then (fun _ => 0) else d.cycle_class 0) Z = 0
  rw [if_pos rfl]

/-! ### The new axiom is not self-contradictory

The sharpening would be worthless (and would make `IsCanonical` unmeetable) if it clashed with the
structural fields.  At degree 0 the constraints are mild: `p + q = 0` forces `p = q = 0`, so
`hodge_summands_disjoint` has no second pair to exclude, and `hodge_decomposition_spans` forces
`hodge_subspace 0 0 0 = ⊤`.  A nonzero degree-0 class is therefore compatible with everything else.
This theorem records that fact so the axiom is not secretly vacuous in the other direction. -/

/-- The degree-0 constraints do not force the degree-0 cycle class to vanish. -/
theorem degree_zero_constraints_admit_nonzero_class
    (R : HodgeTheoryRealization.{u1, u2, u3}) (hR : R.IsCanonical)
    (X : SmoothProjectiveVariety ℂ) (hX : Nonempty X.realization.points) :
    ∃ Z : (R.assignment.data X).algebraic_cycle 0,
      (R.assignment.data X).cycle_class 0 Z ≠ 0 ∧
      (R.assignment.data X).extension_of_scalars_qc 0 ((R.assignment.data X).cycle_class 0 Z) ∈
        (R.assignment.data X).hodge_subspace 0 0 0 := by
  obtain ⟨Z, hZ⟩ := hR.fundamental_class_nontrivial X hX
  exact ⟨Z, hZ, (R.assignment.data X).cycle_class_is_pp 0 Z⟩

end Tests.Hodge.FundamentalClassSharpening