import Problems.PVersusNP.Composition

/-!
# Axiom checks for the composition-closure proof

`Problems/PVersusNP/Composition.lean` proves the hypothesis
`ClayPVersusNP.Support.PolynomialTimeComputableComposition` and the unconditional inclusion
`P ⊆ NP`. These checks fail the build if either picks up `sorryAx` or a custom axiom.
-/

namespace Tests.PVersusNP.Composition

open Millennium

/-- info: 'Millennium.ClayPVersusNP.Support.polynomialTimeComputableComposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ClayPVersusNP.Support.polynomialTimeComputableComposition

/-- info: 'Millennium.PolynomialTimeContainedInNondeterministicPolynomialTime.unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PolynomialTimeContainedInNondeterministicPolynomialTime.unconditional

end Tests.PVersusNP.Composition
