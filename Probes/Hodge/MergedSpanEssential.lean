import Problems.Hodge.Millennium

section
private abbrev proofMeshRootFrozenContract (witness : (
  (∀ (X : VarietyDefinition.SmoothProjectiveVariety ℂ) (d : VarietyDefinition.HodgeData X) (p : ℕ) (x : d.cohomology_q (2 * p)), x ∈ d.algebraic_cohomology p → ∃ (coeff : d.algebraic_cycle p →₀ ℚ), d.cycle_class_combination p coeff = x)
) → True := fun _ => True.intro) : Prop :=
  (fun {p : Prop} (_ : p → True) => p) witness
end

section
theorem Conjectures.Hodge.SpanEssential : ∀ (X : VarietyDefinition.SmoothProjectiveVariety ℂ) (d : VarietyDefinition.HodgeData X) (p : ℕ) (x : d.cohomology_q (2 * p)), x ∈ d.algebraic_cohomology p → ∃ (coeff : d.algebraic_cycle p →₀ ℚ), d.cycle_class_combination p coeff = x :=
  by
      intro X d p x hx
      exact (VarietyDefinition.HodgeData.mem_algebraic_cohomology_iff_cycle_span d p x).mp hx
end

example : proofMeshRootFrozenContract := @Conjectures.Hodge.SpanEssential
