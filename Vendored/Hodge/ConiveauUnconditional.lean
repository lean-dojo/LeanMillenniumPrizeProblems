module

public import Vendored.Hodge.CoefficientInjectivity
public import Vendored.Hodge.ConiveauAsymmetry

/-!
# The `k < c` case, now unconditional

`ConiveauAsymmetry.generalizedHodgeConjecture_of_lt` proves that beyond the cohomological degree the
conjecture holds, but it had to assume `bettiToComplex_injective_obligation` -- this repository's
stand-in for the missing fact that the complexification map is injective.

`CoefficientInjectivity.bettiToComplex_injective` now supplies that fact.  This file therefore
restates the result with **no hypothesis**, and also records that the old obligation is no longer an
obligation: it is a theorem.

What changes for the statement itself: before this, a failed Hodge coniveau in degree `k` could only
be traced to a nonzero complexification *under an assumption*.  Now it is unconditional, so together
with `ConiveauVanishingComplexify` the two directions of that dichotomy are both hypothesis-free.

**Not claimed.**  This does not make any conjecture provable, and `k < c` was never the hard case --
it is the case the geometry settles without Hodge theory.  The gain is that it is settled outright.
-/

namespace HodgeStatement

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped HodgeStatement

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] TopCat.Sheaf

@[expose] public section

/-- **The former injectivity obligation is a theorem, not an assumption.**

This re-establishes `bettiToComplex_injective_obligation` as a proved `Prop`, so any downstream
statement that took it as a hypothesis can be restated without it. -/
theorem bettiToComplex_injective_obligation_proved :
    bettiToComplex_injective_obligation := by
  intro N d X k H hbot
  exact (complexify_eq_bot_iff (X := X.topCat) (k := (k : ℤ)) H).mp hbot

/-- **Beyond the cohomological degree the conjecture holds, unconditionally.**

If `k < c`, the Hodge-coniveau hypothesis forces the complexification of `H` to vanish; injectivity
then forces `H = bottom`, and `bottom` has geometric coniveau `≥ c` for free. -/
theorem generalizedHodgeConjecture_of_lt_unconditional {N d : ℕ}
    (X : SmoothProjectiveVariety N d) {k c : ℕ} (hc : k < c)
    (H : Submodule ℚ (BettiQ X.topCat k)) (h : HasHodgeConiveau X k c H) :
    HasGeometricConiveau X k c H := by
  have hbot : complexify H = ⊥ := (hasHodgeConiveau_eq_bot_of_lt X hc H).mp h
  have hHbot : H = ⊥ := (complexify_eq_bot_iff (X := X.topCat) (k := (k : ℤ)) H).mp hbot
  rw [hHbot]
  exact hasGeometricConiveau_bot X k c

end

end HodgeStatement
