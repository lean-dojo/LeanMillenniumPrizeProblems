import Problems.Hodge.Millennium

section
private abbrev proofMeshRootFrozenContract (witness : (
  (∀ (X : VarietyDefinition.SmoothProjectiveVariety ℂ) (d : VarietyDefinition.HodgeData X) (p : ℕ) (Z : d.algebraic_cycle p), d.cycle_class p Z ∈ d.algebraic_cohomology p)
) → True := fun _ => True.intro) : Prop :=
  (fun {p : Prop} (_ : p → True) => p) witness
end

section
theorem Conjectures.Hodge.ScalingPreservesSpan : ∀ (X : VarietyDefinition.SmoothProjectiveVariety ℂ) (d : VarietyDefinition.HodgeData X) (p : ℕ) (Z : d.algebraic_cycle p), d.cycle_class p Z ∈ d.algebraic_cohomology p :=
  by
      intro X d p Z
      exact d.cycle_class_mem_algebraic p Z
end

example : proofMeshRootFrozenContract := @Conjectures.Hodge.ScalingPreservesSpan
