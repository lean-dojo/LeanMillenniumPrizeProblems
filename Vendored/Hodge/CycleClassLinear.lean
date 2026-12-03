module

public import Vendored.Hodge.CycleClassPinned

/-!
# The admissible cycle-class maps are closed under linear combinations

`CycleClassDatum` records two properties of a cycle-class map.  This file proves that the maps satisfying
those two properties, **with the cycle types and supports held fixed**, are closed under addition and
under `ℚ`-scaling, and that the zero map is admissible.  Consequently the constraint cannot single out
one map by any scalar argument: if any admissible map other than zero exists, its every `ℚ`-multiple is
admissible too.  So the admissible set is either `{0}` or it contains a whole line.

## Why this is the right thing to add

`zero_satisfies_class_properties` shows the two properties do not pin the map (the zero map is
admissible).  That is a negative statement about a single point.  This module strengthens it: the
admissible set is not merely "more than one point", it is closed under all linear combinations, so no *scalar* argument
could ever select the geometric Gysin class out of it.  Anything that pins the map must be an *extra
structural* condition (pairing with a dual, compatability with pushforward), not another constraint of
the same shape.

## What is NOT here

- These closure lemmas say nothing about whether the admissible set contains a **nonzero** element.
  That would need a concrete nonzero cohomology class, which this port does not have (see
  `VacuityAudit`'s `bettiQ_nontrivial_obligation`).  So "the set contains a line" and "the set is
  `{0}`" are both consistent with what is proved here, and neither is claimed.
- The submodule is over the function space with the support data fixed.  Maps with *different* supports
  cannot be added, and that restriction is real rather than cosmetic.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! Expose the declarations: without this the module compiles but exports nothing. -/
@[expose] public section

variable {N d : ℕ} {X : SmoothProjectiveVariety N d}

/-- The two class properties, as a predicate on a map `cl`, with the cycle/support data as parameters.
Keeping the supports fixed is what makes linear combinations well-defined: `cl₁ + cl₂` needs both to be
subject to the *same* kernel condition. -/
def IsAdmissibleCycleClassMap (Cycle : ℕ → Type)
    (support : ∀ p : ℕ, Cycle p → Set (CP N))
    (hclosed : ∀ p (Z : Cycle p), IsClosed[zariskiTopology N] (support p Z))
    (cl : ∀ p : ℕ, Cycle p → BettiQ X.topCat ((2 * p : ℕ) : ℤ)) : Prop :=
  (∀ p (Z : Cycle p),
      bettiToComplex X.topCat ((2 * p : ℕ) : ℤ) (cl p Z) ∈ hodgeComponent X (2 * p) p p) ∧
    (∀ p (Z : Cycle p),
      cl p Z ∈ LinearMap.ker
        (bettiQRestrict X.topCat (X.complOpen (support p Z) (hclosed p Z)) ((2 * p : ℕ) : ℤ)))

/-- The zero map is admissible.  Restated here in predicate form so the submodule argument below has a
uniform base case. -/
theorem isAdmissible_zero (Cycle : ℕ → Type) (support : ∀ p : ℕ, Cycle p → Set (CP N))
    (hclosed : ∀ p (Z : Cycle p), IsClosed[zariskiTopology N] (support p Z)) :
    IsAdmissibleCycleClassMap (N := N) (d := d) (X := X) Cycle support hclosed
      (fun _ _ => 0) := by
  refine ⟨fun p Z => ?_, fun p Z => ?_⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rw [LinearMap.mem_ker, map_zero]

/-- **Admissible maps are closed under addition.**  Both properties are membership conditions in
submodules, so each closes under `+`. -/
theorem isAdmissible_add (Cycle : ℕ → Type) (support : ∀ p : ℕ, Cycle p → Set (CP N))
    (hclosed : ∀ p (Z : Cycle p), IsClosed[zariskiTopology N] (support p Z))
    {cl₁ cl₂ : ∀ p : ℕ, Cycle p → BettiQ X.topCat ((2 * p : ℕ) : ℤ)}
    (h₁ : IsAdmissibleCycleClassMap (N := N) (d := d) (X := X) Cycle support hclosed cl₁)
    (h₂ : IsAdmissibleCycleClassMap (N := N) (d := d) (X := X) Cycle support hclosed cl₂) :
    IsAdmissibleCycleClassMap (N := N) (d := d) (X := X) Cycle support hclosed
      (fun p Z => cl₁ p Z + cl₂ p Z) := by
  obtain ⟨h₁h, h₁k⟩ := h₁
  obtain ⟨h₂h, h₂k⟩ := h₂
  refine ⟨fun p Z => ?_, fun p Z => ?_⟩
  · -- `bettiToComplex` is additive, then the target is a submodule.
    rw [map_add]
    exact Submodule.add_mem _ (h₁h p Z) (h₂h p Z)
  · have e₁ := h₁k p Z
    have e₂ := h₂k p Z
    rw [LinearMap.mem_ker] at e₁ e₂ ⊢
    rw [map_add, e₁, e₂, add_zero]

/-- **Admissible maps are closed under `ℚ`-scaling.** -/
theorem isAdmissible_smul (Cycle : ℕ → Type) (support : ∀ p : ℕ, Cycle p → Set (CP N))
    (hclosed : ∀ p (Z : Cycle p), IsClosed[zariskiTopology N] (support p Z))
    (q : ℚ) {cl : ∀ p : ℕ, Cycle p → BettiQ X.topCat ((2 * p : ℕ) : ℤ)}
    (h : IsAdmissibleCycleClassMap (N := N) (d := d) (X := X) Cycle support hclosed cl) :
    IsAdmissibleCycleClassMap (N := N) (d := d) (X := X) Cycle support hclosed
      (fun p Z => q • cl p Z) := by
  obtain ⟨hh, hk⟩ := h
  refine ⟨fun p Z => ?_, fun p Z => ?_⟩
  · rw [map_smul]
    exact Submodule.smul_mem _ _ (hh p Z)
  · have e := hk p Z
    rw [LinearMap.mem_ker] at e ⊢
    rw [map_smul, e, smul_zero]

end

end HodgeStatement
