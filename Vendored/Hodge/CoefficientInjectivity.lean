module

public import Vendored.Hodge.BettiCohomology
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Coefficient extension Q -> C is injective on Betti cohomology

This closes `bettiToComplex_injective_obligation`, which this repository had recorded as needing
"a ring homomorphism C -> Q, which does not exist".  That reasoning was wrong, and the error is
worth naming precisely: the argument needs a **Q-linear left inverse** of Q -> C, not a ring
homomorphism.  Since Q is a division ring, every injective Q-linear map has a left inverse
(`LinearMap.exists_leftInverse_of_injective`).  The retraction r : C ->_l[Q] Q is not
multiplicative and does not need to be -- it only has to be **additive**, so that `i` and `j`
form a split monomorphism in `AddCommGrpCat`, and then every functor in the chain
(constant sheaf, single complex, localisation `Q`, shift) carries that split monomorphism to a
split monomorphism, hence to a monomorphism, which can be cancelled on the left.

Then `complexify_eq_bot_iff` follows: a rational subspace vanishes iff its complexification does.

Reference: `hodge-computer/statement` PR #1, which proves this on the 4.36 line.  The statement and
the proof shape are theirs; the port needed no new mathematics, only the two transparency options
that this v4.31 snapshot requires (see below).

**Scope.**  This gives injectivity of `bettiToComplex`.  It does NOT give flatness of C over Q, and
it does not by itself prove any conjecture.  What it does remove is the `k < c` caveat from the
coniveau side: a failed coniveau can now be attributed to a nonzero complexification without
hypothesis.
-/

namespace HodgeStatement

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped HodgeStatement

/- The same two options the rest of the port needs: v4.31 is missing the `@[implicit_reducible]`
attributes that v4.36 has, so `AbSheaf` does not unfold far enough for the scoped
`HasDerivedCategory` instance to be found, and `TopCat.Sheaf` is `nonrec def` here but `nonrec
abbrev` upstream. -/
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] TopCat.Sheaf

@[expose] public section

/-- **Coefficient extension `Q -> C` is injective on Betti cohomology in every degree.**

A `Q`-linear retraction `C -> Q` exists because `Q` is a division ring, and it makes
`Q -> C` a split mono of abelian groups; every functor in the sheaf-to-cohomology chain preserves
split monos, so the induced map on `Hom`-sets is injective. -/
theorem bettiToComplex_injective (X : TopCat.{0}) (k : ℤ) :
    Function.Injective (bettiToComplex X k) := by
  obtain ⟨r, hr⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Rat.cast_injective)
  -- The retraction need only be additive: `i` and `j` split in `AddCommGrpCat`.
  let j := AddCommGrpCat.ofHom r.toAddMonoidHom
  have hji : AddCommGrpCat.ofHom (Rat.castHom ℂ).toAddMonoidHom ≫ j = 𝟙 _ := by
    ext q; exact LinearMap.congr_fun hr q
  -- The composite of the complex map with the retraction-induced map is the identity complex map.
  let g : (CochainComplex.singleFunctor (AbSheaf X) 0).obj (constSheaf X (AddCommGrpCat.of ℂ)) ⟶
      (CochainComplex.singleFunctor (AbSheaf X) 0).obj (constSheaf X (AddCommGrpCat.of ℚ)) :=
    (CochainComplex.singleFunctor (AbSheaf X) 0).map
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map j)
  have hcomp : constRatToComplexComplexMap X ≫ g = 𝟙 _ := by
    have h1 : (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
        (AddCommGrpCat.ofHom (Rat.castHom ℂ).toAddMonoidHom) ≫
        (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map j = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, hji]
      exact CategoryTheory.Functor.map_id _ _
    rw [constRatToComplexComplexMap, ← CategoryTheory.Functor.map_comp, h1]
    exact CategoryTheory.Functor.map_id _ _
  -- At the derived level the same identity holds, hence also after the shift.
  have hQ : DerivedCategory.Q.map (constRatToComplexComplexMap X) ≫ DerivedCategory.Q.map g = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, hcomp, CategoryTheory.Functor.map_id]
  have hshift : (DerivedCategory.Q.map (constRatToComplexComplexMap X))⟦k⟧' ≫
      (DerivedCategory.Q.map g)⟦k⟧' = 𝟙 _ := by
    simpa using congrArg (fun t => t⟦k⟧') hQ
  -- Every class is recovered from its image by post-composing with the retraction.
  have recover : ∀ z : BettiQ X k,
      (bettiToComplex X k z) ≫ (DerivedCategory.Q.map g)⟦k⟧' = z := by
    intro z
    rw [bettiToComplex_apply, hypercohomologyMap_apply, Category.assoc, hshift, Category.comp_id]
  intro x y h
  rw [← recover x, ← recover y, h]

/-- **A rational subspace vanishes exactly when its complexification vanishes.**

This is the direction that was previously conditional on an injectivity obligation; with
`bettiToComplex_injective` it holds outright. -/
theorem complexify_eq_bot_iff {X : TopCat.{0}} {k : ℤ}
    (H : Submodule ℚ (BettiQ X k)) : complexify H = ⊥ ↔ H = ⊥ := by
  constructor
  · intro h
    apply eq_bot_iff.mpr
    intro x hx
    apply (bettiToComplex_injective X k)
    rw [map_zero]
    simpa [h] using bettiToComplex_mem_complexify hx
  · rintro rfl
    unfold complexify
    simp

end

end HodgeStatement
