import Problems.Hodge.Millennium

section
private abbrev proofMeshRootFrozenContract (witness : (
  (∀ (X : VarietyDefinition.SmoothProjectiveVariety ℂ) (d : VarietyDefinition.HodgeData X) (p : ℕ), d.hodge_class p = ⊥ → d.hodge_class p ≤ d.algebraic_cohomology p)
) → True := fun _ => True.intro) : Prop :=
  (fun {p : Prop} (_ : p → True) => p) witness
end

section
theorem Conjectures.Hodge.TrivialCase : ∀ (X : VarietyDefinition.SmoothProjectiveVariety ℂ) (d : VarietyDefinition.HodgeData X) (p : ℕ), d.hodge_class p = ⊥ → d.hodge_class p ≤ d.algebraic_cohomology p :=
  by
      intro X d p hbot
      rw [hbot]
      exact bot_le
end

example : proofMeshRootFrozenContract := @Conjectures.Hodge.TrivialCase
