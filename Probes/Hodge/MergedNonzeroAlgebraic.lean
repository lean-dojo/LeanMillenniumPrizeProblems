import Problems.Hodge.Millennium

section
private abbrev proofMeshRootFrozenContract (witness : (
  (∀ (X : VarietyDefinition.SmoothProjectiveVariety ℂ) (d : VarietyDefinition.HodgeData X) (p : ℕ) (Z : d.algebraic_cycle p), d.cycle_class p Z ≠ 0 → d.algebraic_cohomology p ≠ ⊥)
) → True := fun _ => True.intro) : Prop :=
  (fun {p : Prop} (_ : p → True) => p) witness
end

section
theorem Conjectures.Hodge.NonzeroAlgebraicV4 : ∀ (X : VarietyDefinition.SmoothProjectiveVariety ℂ) (d : VarietyDefinition.HodgeData X) (p : ℕ) (Z : d.algebraic_cycle p), d.cycle_class p Z ≠ 0 → d.algebraic_cohomology p ≠ ⊥ :=
  by
      intro X d p Z hZ hbot
      apply hZ
      have hmem : d.cycle_class p Z ∈ d.algebraic_cohomology p := d.cycle_class_mem_algebraic p Z
      rw [hbot] at hmem
      simpa using hmem
end

example : proofMeshRootFrozenContract := @Conjectures.Hodge.NonzeroAlgebraicV4
