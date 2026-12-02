import Problems.Hodge.Millennium

section
private abbrev proofMeshRootFrozenContract (witness : (
  (∀ (X : VarietyDefinition.SmoothProjectiveVariety ℂ) (d : VarietyDefinition.HodgeData X) (p : ℕ), d.hodge_subspace (2 * p) p p = ⊤ → d.hodge_class p = ⊤)
) → True := fun _ => True.intro) : Prop :=
  (fun {p : Prop} (_ : p → True) => p) witness
end

section
theorem Conjectures.Hodge.SummandTop : ∀ (X : VarietyDefinition.SmoothProjectiveVariety ℂ) (d : VarietyDefinition.HodgeData X) (p : ℕ), d.hodge_subspace (2 * p) p p = ⊤ → d.hodge_class p = ⊤ :=
  by
      intro X d p h
      rw [VarietyDefinition.HodgeData.hodge_class, h, Submodule.restrictScalars_top, Submodule.comap_top]
end

example : proofMeshRootFrozenContract := @Conjectures.Hodge.SummandTop
