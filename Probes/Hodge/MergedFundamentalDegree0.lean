import Problems.Hodge.Millennium

section
private abbrev proofMeshRootFrozenContract (witness : (
  (∀ (X : VarietyDefinition.SmoothProjectiveVariety ℂ) (d : VarietyDefinition.HodgeData X) (Z : d.algebraic_cycle 0), d.cycle_class 0 Z ≠ 0 → d.algebraic_cohomology 0 ≠ ⊥)
) → True := fun _ => True.intro) : Prop :=
  (fun {p : Prop} (_ : p → True) => p) witness
end

section
theorem Conjectures.Hodge.FundamentalDegreeZero : ∀ (X : VarietyDefinition.SmoothProjectiveVariety ℂ) (d : VarietyDefinition.HodgeData X) (Z : d.algebraic_cycle 0), d.cycle_class 0 Z ≠ 0 → d.algebraic_cohomology 0 ≠ ⊥ :=
  by
      intro X d Z hZ hbot
      apply hZ
      have hmem : d.cycle_class 0 Z ∈ d.algebraic_cohomology 0 := d.cycle_class_mem_algebraic 0 Z
      rw [hbot] at hmem
      simpa using hmem
end

example : proofMeshRootFrozenContract := @Conjectures.Hodge.FundamentalDegreeZero
