import Problems.Hodge.Millennium

open AlgebraicGeometry VarietyDefinition CategoryTheory

namespace Probe.Witness

/-- Sections of `𝟙 : Spec ℂ ⟶ Spec ℂ`. -/
noncomputable def Sections : Type :=
  { f : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℂ) //
    f ≫ 𝟙 (Spec (CommRingCat.of ℂ)) = 𝟙 (Spec (CommRingCat.of ℂ)) }

/-- There is at least one section, so the repaired point type is not forced empty. -/
theorem sections_has_element : Nonempty Sections := ⟨⟨𝟙 _, rfl⟩⟩

end Probe.Witness
