import Problems.Hodge.Millennium
import Mathlib.LinearAlgebra.Projectivization.Basic

/-! Probe: build a genuine smooth projective variety with a complex point. -/
open AlgebraicGeometry VarietyDefinition CategoryTheory

universe u

/-- The one-point projective space. -/
def ambientOne : Projectivization ℂ (Fin 1 → ℂ) := Projectivization.mk ℂ ![1] (by simp)

example : Nonempty (Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℂ)) := ⟨𝟙 _⟩
