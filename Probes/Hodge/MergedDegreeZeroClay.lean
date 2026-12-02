import Problems.Hodge.Millennium

section
private abbrev proofMeshRootFrozenContract (witness : (
  (∀ (R : MillenniumHodge.HodgeTheoryRealization) (hR : R.IsCanonical) (X : VarietyDefinition.SmoothProjectiveVariety ℂ) (x : (R.assignment.data X).cohomology_q (2 * 0)), x ∈ (R.assignment.data X).hodge_class 0 → ∃ (c : (R.assignment.data X).algebraic_cycle 0 →₀ ℚ), (R.assignment.data X).cycle_class_combination 0 c = x)
) → True := fun _ => True.intro) : Prop :=
  (fun {p : Prop} (_ : p → True) => p) witness
end

section
theorem Conjectures.Hodge.DegreeZeroClay : ∀ (R : MillenniumHodge.HodgeTheoryRealization) (hR : R.IsCanonical) (X : VarietyDefinition.SmoothProjectiveVariety ℂ) (x : (R.assignment.data X).cohomology_q (2 * 0)), x ∈ (R.assignment.data X).hodge_class 0 → ∃ (c : (R.assignment.data X).algebraic_cycle 0 →₀ ℚ), (R.assignment.data X).cycle_class_combination 0 c = x :=
  by
      intro R hR X x hx
      have hmem : x ∈ (R.assignment.data X).algebraic_cohomology 0 := by
        rw [hR.degree_zero_cycles_span X]
        exact Submodule.mem_top
      exact (VarietyDefinition.HodgeData.mem_algebraic_cohomology_iff_cycle_span (R.assignment.data X) 0 x).mp hmem
end

example : proofMeshRootFrozenContract := @Conjectures.Hodge.DegreeZeroClay
