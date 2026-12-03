module

public import Vendored.Hodge.VacuityAudit

/-!
# The empty-complement obligation, reduced to the canonical form

`ConiveauTrivial` names `empty_complement_restriction_is_zero` as the gap blocking the coniveau-zero
case: the restriction map out of `X.complOpen X.carrier` is zero.  This module takes the first real
step: `X.complOpen X.carrier` **is** the empty open, so the obligation is about the empty open and
nothing else.

That is worth proving rather than asserting because `complOpen` is defined as the set of points of
`X.topCat` not lying in `Z`; with `Z = X.carrier` that set is empty, but this is a set-membership
statement inside a subtype and the reduction was not free.

## What remains, exactly

`restriction_from_empty_is_zero_obligation`: the restriction map out of `⊥ : Opens X` is zero.  This is
the whole remaining gap, and it is not trivial: `bettiQRestrict` is
`singleFunctor.map (freeZMap h) ≫ ·`, so the zero would have to come from `freeZ X ⊥` being a zero
object.  Intuitively that is true -- the free abelian sheaf on the empty set has no generators, and the
empty family covers `⊥`, forcing the sheaf value there to the terminal group -- but proving it needs the
sheafification limit over the empty cover, which this port does not develop.

So: one lemma of real content (the reduction), and the gap stated in its sharpest form.

**Not proved, not claimed:** that the obligation holds.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! Expose the declarations: without this the module compiles but exports nothing. -/
@[expose] public section

/-- The complement of the whole variety is the empty open.  This turns
`empty_complement_restriction_is_zero` into a statement about `⊥ : Opens X`. -/
theorem complOpen_carrier_eq_bot {N d : ℕ} (X : SmoothProjectiveVariety N d) :
    X.complOpen X.carrier X.isClosed_zariski = (⊥ : Opens X.topCat) := by
  ext x
  simp [SmoothProjectiveVariety.complOpen]

/-- **The remaining gap, in canonical form**: the restriction map out of the empty open is zero. -/
def restriction_from_empty_is_zero_obligation : Prop :=
  ∀ {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℤ),
    bettiQRestrict X.topCat (⊥ : Opens X.topCat) k = 0

/-- The original obligation follows from the canonical one, since the two openings are equal. -/
theorem empty_complement_restriction_of_empty_restriction
    (h : restriction_from_empty_is_zero_obligation) :
    empty_complement_restriction_is_zero := by
  intro N d X k
  rw [complOpen_carrier_eq_bot X]
  exact h X k

end

end HodgeStatement
