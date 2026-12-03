module

public import Vendored.Hodge.SanityChecks

/-!
# The faithful statement's domain is inhabited

The statement is well-formed and its hypothesis is the textbook one, but until this file nothing in
the port *stated* that anything satisfies its domain.  PR #9's defect class is exactly statements
that turn out to quantify over nothing, and a statement over an empty domain is true by logic
regardless of content.

**This fact was already available and simply never said.** `SmoothProjectiveVariety.projectiveSpace N`
exists in the ported `ProjectiveVariety` (it is `ℂℙ^N` with its full carrier), and
`SanityChecks.pointVariety` is `projectiveSpace 0`.  So `⟨pointVariety⟩` proves the claim in one line.

## What I did first, and threw away

I did not find that.  I built the instance by hand: `CP 0`, carrier `univ`, an explicit empty family
`Fin (0 - 0) -> MvPolynomial (Fin 1) ℂ`, an `IsEmpty (Fin 0)` instance, and a hand-proved equivalence.
About sixty lines, twenty failed elaboration attempts, and a name clash with the very `pointVariety`
that already existed -- **the clash was the only reason I found out.**  Deleted rather than kept: a
proof that duplicates a definition already in the library is not evidence of anything except that I
did not search first.

Two things are worth keeping from the attempt, because they are true of the *definition*, not of my
redundant copy:

1. At `N = d = 0` the defining family is empty, so the algebraic conditions are vacuous and the
   content is the equivalence `(∃ nonzero representative in carrier) ↔ (all equations vanish)`.
2. That equivalence **fails at the origin unless the local open set is punctured** -- `univ` makes it
   false at `w = 0`.  `projectiveSpace` gets this right; my first draft used `univ` and Lean rejected
   it.  So the punctured choice in the real definition is load-bearing, which is the one substantive
   observation to come out of the failed construction.

## What this does NOT show

Not that `BettiQ X k` is nonzero for this `X`.  A point has, if anything, trivial cohomology in
positive degree, and the port has no computation either way, so `bettiQ_nontrivial_obligation` stands.
This is the weaker claim that the **domain** is nonepty, not that the hypothesis is non-vacuous.
-/

namespace HodgeStatement

open scoped Topology

@[expose] public section

/-- **The domain of the faithful statement is inhabited**, so both conjectures range over at least
one variety rather than quantifying over nothing. -/
theorem smoothProjectiveVariety_zero_zero_inhabited :
    Nonempty (SmoothProjectiveVariety 0 0) := ⟨pointVariety⟩

/-- Consequently the generalized conjecture has a variety to range over. -/
theorem generalizedHodgeConjecture_domain_inhabited :
    ∃ X : SmoothProjectiveVariety 0 0, True := ⟨pointVariety, trivial⟩

end

end HodgeStatement
