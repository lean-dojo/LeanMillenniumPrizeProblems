module

public import Vendored.Hodge.Statement
public import Vendored.Hodge.SanityChecks
public import Vendored.Hodge.ConiveauTrivial
public import Vendored.Hodge.ConiveauMono
public import Vendored.Hodge.ConiveauTextbook
public import Vendored.Hodge.OrdinaryForms
public import Vendored.Hodge.CycleClassPinned
public import Vendored.Hodge.CycleClassLinear
public import Vendored.Hodge.ConiveauVanishingComplexify
public import Vendored.Hodge.EmptyComplement
public import Vendored.Hodge.SpanSingleton
public import Vendored.Hodge.ConiveauLattice
public import Vendored.Hodge.HodgeComponentBasic
public import Vendored.Hodge.ConiveauAsymmetry
public import Vendored.Hodge.VacuityAudit
public import Vendored.Hodge.ConiveauMeet
public import Vendored.Hodge.HodgeComponentVanishing
public import Vendored.Hodge.ConiveauUnconditional
public import Vendored.Hodge.OrdinarySingleClass
public import Vendored.Hodge.DomainInhabited

/-!
# The faithful Hodge statement, in the repository's namespace

This module is the **production entry point** for the faithful formalization. It does not restate
anything: it re-exports `Vendored.Hodge.Statement` and `Vendored.Hodge.SanityChecks`, which together
re-base the Apache-2.0 formalization of `hodge-computer/statement` (commit `f65f5af`) onto this
repository's pinned Mathlib v4.31.0.

The contrast with `Problems.Hodge.Millennium.ClayHodge` is the point of this repository's Hodge
repair, so it is worth stating plainly:

| | `MillenniumHodge.ClayHodge` | `HodgeStatement.OrdinaryHodgeConjecture` |
|---|---|---|
| Cohomology | a **field** `cohomology_q` of a `HodgeData` record | derived-sheaf cohomology of `ℚ_{X^an}` |
| Hodge summands | a **field** `hodge_subspace` | `F^p ∩ \overline{F^q}`, `F` from the holomorphic de Rham complex |
| Cycle classes | a **field** `cycle_class` | Grothendieck's excision condition, no cycle-class map at all |
| Varieties | an abstract structure over `Spec ℂ` | `SmoothProjectiveVariety N d`, closed subvarieties of `ℂℙ^N` |
| Free data | seven `IsCanonical` axioms | none |

The first column is the interface that `Tests/Hodge/*.lean` constrains, and whose defects the earlier
rounds documented and repaired.  The second column is a genuine mathematical proposition.

**Nothing here is proved.**  `OrdinaryHodgeConjecture` is open; what this module establishes is that
the proposition which is open is the right one, and that it is non-vacuous
(`HodgeStatement.hodgeFiltration_antitone`, `..._zero`, `hasHodgeConiveau_zero_iff`,
`hasGeometricConiveau_bot`, `zariskiDim_cp0`, all with standard axioms only).
-/

@[expose] public section

namespace Problems.Hodge

open HodgeStatement

/-- The classical Hodge conjecture, faithfully stated: for every smooth projective complex variety
`X ⊆ ℂℙ^N` of pure dimension `d`, every `p`, and every rational `α ∈ H^{2p}(X^an, ℚ)` whose
complexification lies in `H^{p,p}(X^an)`, there is a Zariski-closed `Z ⊆ X` of codimension `≥ p`
such that `α` restricts to zero on `X^an \ Z`. -/
abbrev clayHodgeFaithful : Prop := OrdinaryHodgeConjecture

/-- Grothendieck's amended general form, of which the classical statement is the `k = 2p`, `c = p`
specialization. -/
abbrev grothendieckHodgeFaithful : Prop := GeneralizedHodgeConjecture

/-- The classical statement follows from the generalized one, inside Lean. -/
theorem clayHodgeFaithful_of_grothendieck :
    grothendieckHodgeFaithful → clayHodgeFaithful :=
  ordinaryHodgeConjecture_of_generalizedHodgeConjecture

/-- The faithful statement is not vacuous: the Hodge filtration is a decreasing filtration starting
at the whole cohomology group. -/
theorem clayHodgeFaithful_filtration_antitone {N d : ℕ} (X : SmoothProjectiveVariety N d) (k p q : ℕ)
    (hpq : p ≤ q) : hodgeFiltration X k q ≤ hodgeFiltration X k p :=
  hodgeFiltration_antitone X k hpq

/-- The faithful statement is not vacuous: the Hodge filtration starts at `⊤`. -/
theorem clayHodgeFaithful_filtration_zero {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ) :
    hodgeFiltration X k 0 = ⊤ :=
  hodgeFiltration_zero X k

/-- The faithful statement is not vacuous: `ℂℙ^0` is genuinely zero-dimensional in the Zariski
topology, so the variety hierarchy is inhabited at `N = d = 0`. -/
theorem clayHodgeFaithful_cp0_dim : zariskiDim (Set.univ : Set (CP 0)) = 0 :=
  zariskiDim_cp0

/-- The hypothesis of the conjecture is inhabited: the zero subspace has Hodge coniveau `≥ c` for
every `c`, with no geometric input. -/
theorem clayHodgeFaithful_hypothesis_inhabited {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ) :
    HasHodgeConiveau X k c (⊥ : Submodule ℚ (BettiQ X.topCat k)) :=
  hasHodgeConiveau_zero X k c

/-- Beyond the cohomological degree the Hodge-coniveau condition is an equality, not a tautology. -/
theorem clayHodgeFaithful_coniveau_is_equation {N d : ℕ} (X : SmoothProjectiveVariety N d) {k c : ℕ}
    (hc : k < c) (H : Submodule ℚ (BettiQ X.topCat k)) :
    HasHodgeConiveau X k c H ↔ complexify H = ⊥ :=
  hasHodgeConiveau_eq_bot_of_lt X hc H

/-- What the coniveau-zero case still needs, recorded as a first-class open obligation rather than
assumed: the restriction out of the empty open is the zero map. -/
def clayHodgeFaithful_empty_complement_obligation : Prop :=
  empty_complement_restriction_is_zero

/-- Coniveau zero follows from purity and that obligation. -/
theorem clayHodgeFaithful_zero_of_dim_le :
    ∀ {N d : ℕ} (X : SmoothProjectiveVariety N d), zariskiDim X.carrier ≤ (d : WithBot ℕ∞) →
      clayHodgeFaithful_empty_complement_obligation →
      ∀ (k : ℕ) (H : Submodule ℚ (BettiQ X.topCat k)),
        HasHodgeConiveau X k 0 H → HasGeometricConiveau X k 0 H :=
  generalizedHodgeConjecture_zero_of_dim_le

/-- Both coniveau conditions are antitone in the coniveau: the generalized statement's instances are
nested, not a bag of unrelated predicates. -/
theorem clayHodgeFaithful_coniveau_antitone {N d : Nat} (X : SmoothProjectiveVariety N d)
    {k c c' : Nat} (hcc : c' <= c) {H : Submodule Rat (BettiQ X.topCat k)}
    (h : HasHodgeConiveau X k c H) : HasHodgeConiveau X k c' H := 
  hasHodgeConiveau_antitone X hcc h

theorem clayHodgeFaithful_geometric_antitone {N d : Nat} (X : SmoothProjectiveVariety N d)
    {k c c' : Nat} (hcc : c' <= c) {H : Submodule Rat (BettiQ X.topCat k)}
    (h : HasGeometricConiveau X k c H) : HasGeometricConiveau X k c' H := 
  hasGeometricConiveau_antitone X hcc h

/-- **The hypothesis at `(2p, p)` in textbook form.**  `HasHodgeConiveau` is not merely a formal
device: at degree `2p` and coniveau `p` it is equivalent to `complexify H ≤ H^{p,p}`, which is the
textbook condition on a rational Hodge class.  Both directions are proved, so the ported generalized
statement's hypothesis really is the classical one. -/
theorem clayHodgeFaithful_component_iff {N d : Nat} (X : SmoothProjectiveVariety N d) (p : Nat)
    (H : Submodule Rat (BettiQ X.topCat ((2 * p : Nat) : Int))) :
    HasHodgeConiveau X (2 * p) p H ↔ complexify H <= hodgeComponent X (2 * p) p p := 
  hasHodgeConiveau_two_mul_iff X p H

/-- The ordinary conjecture in the form where the hypothesis is "the line spanned by the class has
Hodge coniveau `>= p`" rather than "`bettiToComplex` of it lies in `H^{p,p}`". -/
def clayHodgeFaithful_coniveauForm : Prop := 
  OrdinaryHodgeConjectureConiveauForm

/-- **The two wordings agree.**  Proved in both directions, so the Clay statement's meaning does not
depend on which description of a Hodge class is used.  This is a faithfulness property of the
formalization, not an assumption about the conjecture. -/
theorem clayHodgeFaithful_forms_agree :
    clayHodgeFaithful ↔ clayHodgeFaithful_coniveauForm := 
  ordinaryHodgeConjecture_iff_coniveauForm

/-! ### Cycle classes: the easy direction, proved -/

/-- A cycle-class map, pinned to the properties the conjecture's statements need. -/
def clayHodgeFaithful_cycleDatum {N d : Nat} (X : SmoothProjectiveVariety N d) : Type 1 :=
  CycleClassDatum X

/-- **The easy direction of the Hodge conjecture, proved for every cycle class**: a class that comes
from a codimension-`p` algebraic cycle satisfies both the hypothesis and the conclusion.  This needs
no conjecture -- it follows from the two defining properties of a cycle-class map. -/
theorem clayHodgeFaithful_easyDirection {N d : Nat} (X : SmoothProjectiveVariety N d) (p : Nat)
    (D : CycleClassDatum X) (Z : D.Cycle p) :
    HasHodgeConiveau X (2 * p) p (Submodule.span Rat {D.cl p Z}) ∧
      HasGeometricConiveau X (2 * p) p (Submodule.span Rat {D.cl p Z}) := 
  hodgeConjecture_holds_for_cycleClasses D p Z

/-- The two class properties do **not** determine the map: the zero class satisfies both.  Machine-
checked so that no future claim of "pinned cycle class" can be made on the strength of these two
properties alone. -/
theorem clayHodgeFaithful_cycleNotPinned {N d : Nat} (X : SmoothProjectiveVariety N d) (p : Nat)
    (Z : Set (CP N)) (hZ : @IsClosed (CP N) (zariskiTopology N) Z) :
    (bettiToComplex X.topCat ((2 * p : Nat) : Int) (0 : BettiQ X.topCat ((2 * p : Nat) : Int)) ∈
        hodgeComponent X (2 * p) p p) ∧
      (0 : BettiQ X.topCat ((2 * p : Nat) : Int)) ∈
        LinearMap.ker (bettiQRestrict X.topCat (X.complOpen Z hZ) ((2 * p : Nat) : Int)) := 
  zero_satisfies_class_properties (X := X) p Z hZ

/-! ### The coniveau family is closed under joins -/

/-- **The Hodge-coniveau classes form a family closed under joins**, which is what makes
Grothendieck's coniveau filtration definable.  Without it, "Hodge coniveau >= c" would only be a
property of individual subspaces and the filtration could not be built. -/
theorem clayHodgeFaithful_coniveau_sup {N d : Nat} (X : SmoothProjectiveVariety N d) {k c : Nat}
    {H1 H2 : Submodule Rat (BettiQ X.topCat k)}
    (h1 : HasHodgeConiveau X k c H1) (h2 : HasHodgeConiveau X k c H2) :
    HasHodgeConiveau X k c (H1 ⊔ H2) := 
  hasHodgeConiveau_sup X h1 h2

/-! ### Hodge components and the maximal-coniveau case -/

/-- `H^{p,q} <= F^p`, the first half of the definition of a Hodge component. -/
theorem clayHodgeFaithful_component_le_filtration {N d : Nat} (X : SmoothProjectiveVariety N d)
    (k p q : Nat) : hodgeComponent X k p q <= hodgeFiltration X k p := 
  hodgeComponent_le_filtration X k p q

/-- `H^{p,q} <= conj F^q`, the second half. -/
theorem clayHodgeFaithful_component_le_conj {N d : Nat} (X : SmoothProjectiveVariety N d)
    (k p q : Nat) : hodgeComponent X k p q <= conjSubmodule (hodgeFiltration X k q) := 
  hodgeComponent_le_conj_filtration X k p q

/-- **Maximal coniveau means pure of type `(k,0)`**: at `c = k` the hypothesis forces
`complexify H <= H^{k,0}`.  The extreme counterpart of the `(2p,p)` bridge. -/
theorem clayHodgeFaithful_max_coniveau_pure {N d : Nat} (X : SmoothProjectiveVariety N d) (k : Nat)
    (H : Submodule Rat (BettiQ X.topCat k)) (h : HasHodgeConiveau X k k H) :
    complexify H <= hodgeComponent X k k 0 := 
  hasHodgeConiveau_max_degree X k H h

/-! ### The geometric side is downward closed -/

/-- **Geometric coniveau passes to subspaces**: smaller rational subspace, same witness `Z`.
This is the structural asymmetry with the Hodge side, which is closed under JOINs
(`clayHodgeFaithful_coniveau_sup`) rather than under inclusions. -/
theorem clayHodgeFaithful_geometric_of_le {N d : Nat} (X : SmoothProjectiveVariety N d) {k c : Nat}
    {H H' : Submodule Rat (BettiQ X.topCat k)} (hle : H' <= H)
    (h : HasGeometricConiveau X k c H) : HasGeometricConiveau X k c H' := 
  hasGeometricConiveau_of_le X hle h

/-- Geometric coniveau is closed under a JOIN when both subspaces share the same witness set.  Not a
blanket lattice law: with different witnesses the join can drop below coniveau `c`. -/
theorem clayHodgeFaithful_geometric_sup {N d : Nat} (X : SmoothProjectiveVariety N d) {k c : Nat}
    {H H' : Submodule Rat (BettiQ X.topCat k)}
    (Z : Set (CP N)) (hZ : @IsClosed (CP N) (zariskiTopology N) Z) (hZX : Z <= X.carrier)
    (hdim : zariskiDim Z + (c : WithBot ENat) <= (d : WithBot ENat))
    (hH : H <= LinearMap.ker (bettiQRestrict X.topCat (X.complOpen Z hZ) k))
    (hH' : H' <= LinearMap.ker (bettiQRestrict X.topCat (X.complOpen Z hZ) k)) :
    HasGeometricConiveau X k c (H ⊔ H') := 
  hasGeometricConiveau_sup_of_common_witness X Z hZ hZX hdim hH hH'

/-- Sub-Hodge structures are closed under joins. -/
theorem clayHodgeFaithful_substructure_sup {N d : Nat} (X : SmoothProjectiveVariety N d) (k : Nat)
    {H H' : Submodule Rat (BettiQ X.topCat k)}
    (h : IsHodgeSubstructure X k H) (h' : IsHodgeSubstructure X k H') :
    IsHodgeSubstructure X k (H ⊔ H') := 
  isHodgeSubstructure_sup X k h h'

/-- **Beyond the degree, the conjecture holds given the injectivity hypothesis.**

Kept for continuity with earlier versions of this file, which could only state the result this way.
`clayHodgeFaithful_out_of_degree` below is the same conclusion with the hypothesis discharged, so
prefer that one; this theorem is true but strictly weaker. -/
theorem clayHodgeFaithful_of_lt {N d : Nat} (X : SmoothProjectiveVariety N d) {k c : Nat}
    (hc : k < c) (hinj : bettiToComplex_injective_obligation)
    (H : Submodule Rat (BettiQ X.topCat k)) (h : HasHodgeConiveau X k c H) :
    HasGeometricConiveau X k c H := 
  generalizedHodgeConjecture_of_lt X hc hinj H h

/-- The former injectivity obligation: complexification of a rational subspace is injective.

This was recorded as an unproved obligation in earlier versions.  It is now a **theorem**
(`HodgeStatement.bettiToComplex_injective_obligation_proved`), because a `Rat`-linear retraction of
`C -> Q` exists -- `Q` is a division ring, so every injective `Q`-linear map has a left inverse, and
the retraction only needs to be additive.  The definition is retained as the exact `Prop` that was
discharged, not as an open assumption. -/
def clayHodgeFaithful_injectivity_obligation : Prop := 
  bettiToComplex_injective_obligation

/-- The discharge: the former obligation holds. -/
theorem clayHodgeFaithful_injectivity_obligation_holds :
    clayHodgeFaithful_injectivity_obligation := 
  bettiToComplex_injective_obligation_proved

/-- **The hypothesis is automatically satisfied when the cohomology of that degree is trivial.**
This is a vacuity audit, not a proof: it shows where the statement's content comes from, and that
it is not self-guaranteeing. -/
theorem clayHodgeFaithful_hypothesis_vacuous_of_subsingleton {N d p : Nat}
    (X : SmoothProjectiveVariety N d) [Subsingleton (BettiQ X.topCat ((2 * p : Nat) : Int))] :
    forall (a : BettiQ X.topCat ((2 * p : Nat) : Int)),
      bettiToComplex X.topCat ((2 * p : Nat) : Int) a ∈ hodgeComponent X (2 * p) p p := 
  ordinaryConjecture_hypothesis_trivial_of_subsingleton X

/-- **The obligation this audit leaves open**: that some concrete variety has nontrivial rational
cohomology.  Without it the hypothesis is vacuous for that variety, and this port cannot rule that out.
Exposed as a first-class Prop so the gap is visible. -/
def clayHodgeFaithful_bettiNontrivial_obligation : Prop := 
  bettiQ_nontrivial_obligation

/-- Complexification is monotone at meets, one direction only.  The converse fails in general, which
is why the Hodge-coniveau condition cannot be pulled down to a subspace. -/
theorem clayHodgeFaithful_complexify_inf {N d : Nat} (X : SmoothProjectiveVariety N d) (k : Nat)
    (H1 H2 : Submodule Rat (BettiQ X.topCat k)) :
    complexify (H1 ⊓ H2) <= complexify H1 ⊓ complexify H2 := 
  complexify_inf_le X k H1 H2

/-- **Geometric coniveau is closed under meets**, a corollary of downward closure.  The Hodge side
has no such unconditional theorem; that is the asymmetry. -/
theorem clayHodgeFaithful_geometric_inf {N d : Nat} (X : SmoothProjectiveVariety N d) {k c : Nat}
    {H H' : Submodule Rat (BettiQ X.topCat k)} (h : HasGeometricConiveau X k c H) :
    HasGeometricConiveau X k c (H ⊓ H') := 
  hasGeometricConiveau_inf X h

/-- **Hodge components vanish outside the geometric range.**  For `p > d` the `(p,q)` component is
`bottom`, given the holomorphic Poincare lemma.  This is the geometric boundary on the Hodge diamond. -/
theorem clayHodgeFaithful_component_bot_of_gt {N d : Nat} (X : SmoothProjectiveVariety N d) (k : Nat)
    {p q : Nat} (hp : d < p) [QuasiIso (constToHolDeRham X)] :
    hodgeComponent X k p q = (⊥ : Submodule Complex (BettiC X.topCat (k : Int))) := 
  hodgeComponent_eq_bot_of_gt X k hp

/-- Every summand of the coniveau sup vanishes outside the range, so the sup is effectively finite.
Only indices with `k - d <= p <= d` can contribute. -/
theorem clayHodgeFaithful_summand_bot_of_out_of_range {N d : Nat}
    (X : SmoothProjectiveVariety N d) (k : Nat) (H : Submodule Rat (BettiQ X.topCat k))
    (p : Fin (k + 1)) (hout : d < p.1 ∨ d < k - p.1) [QuasiIso (constToHolDeRham X)] :
    complexify H ⊓ hodgeComponent X k p.1 (k - p.1) = ⊥ := 
  hasHodgeConiveau_summand_eq_bot_of_out_of_range X k H p hout

/-! ### The admissible cycle-class maps are closed under linear combinations -/

/-- **The two class properties cannot pin the map by any scalar argument.**  With the cycle types and
supports fixed, admissible maps are closed under addition and `ℚ`-scaling, and the zero map is
admissible.  So the admissible set is either `{0}` or contains a whole line -- and nothing of this shape
can select the geometric Gysin class. -/
theorem clayHodgeFaithful_admissible_closed {N d : Nat} (X : SmoothProjectiveVariety N d)
    (Cycle : Nat -> Type) (support : forall p : Nat, Cycle p -> Set (CP N))
    (hclosed : forall p (Z : Cycle p), @IsClosed (CP N) (zariskiTopology N) (support p Z))
    (cl1 cl2 : forall p : Nat, Cycle p -> BettiQ X.topCat ((2 * p : Nat) : Int))
    (h1 : IsAdmissibleCycleClassMap Cycle support hclosed cl1)
    (h2 : IsAdmissibleCycleClassMap Cycle support hclosed cl2) :
    IsAdmissibleCycleClassMap Cycle support hclosed (fun p Z => cl1 p Z + cl2 p Z) := 
  isAdmissible_add (X := X) Cycle support hclosed h1 h2

theorem clayHodgeFaithful_admissible_smul {N d : Nat} (X : SmoothProjectiveVariety N d)
    (Cycle : Nat -> Type) (support : forall p : Nat, Cycle p -> Set (CP N))
    (hclosed : forall p (Z : Cycle p), @IsClosed (CP N) (zariskiTopology N) (support p Z))
    (q : Rat) (cl : forall p : Nat, Cycle p -> BettiQ X.topCat ((2 * p : Nat) : Int))
    (h : IsAdmissibleCycleClassMap (X := X) Cycle support hclosed cl) :
    IsAdmissibleCycleClassMap (X := X) Cycle support hclosed (fun p Z => q • cl p Z) := 
  isAdmissible_smul (X := X) Cycle support hclosed q h

theorem clayHodgeFaithful_admissible_zero {N d : Nat} (X : SmoothProjectiveVariety N d)
    (Cycle : Nat -> Type) (support : forall p : Nat, Cycle p -> Set (CP N))
    (hclosed : forall p (Z : Cycle p), @IsClosed (CP N) (zariskiTopology N) (support p Z)) :
    IsAdmissibleCycleClassMap (X := X) Cycle support hclosed (fun _ _ => 0) := 
  isAdmissible_zero (X := X) Cycle support hclosed

/-- **A vanishing complexification buys every coniveau.**  If `complexify H = bottom` then `H` satisfies
the generalized conjecture's hypothesis at EVERY coniveau, with no other hypothesis. -/
theorem clayHodgeFaithful_coniveau_of_complexify_bot {N d : Nat} (X : SmoothProjectiveVariety N d)
    {k : Nat} {H : Submodule Rat (BettiQ X.topCat k)} (hbot : complexify H = ⊥) (c : Nat) :
    HasHodgeConiveau X k c H := 
  hasHodgeConiveau_of_complexify_eq_bot X hbot c

/-- The contrapositive, which says where the content lives: a failed coniveau forces a nonzero
complexification. -/
theorem clayHodgeFaithful_complexify_ne_bot_of_not {N d : Nat} (X : SmoothProjectiveVariety N d)
    {k c : Nat} {H : Submodule Rat (BettiQ X.topCat k)}
    (h : ¬ HasHodgeConiveau X k c H) : complexify H ≠ ⊥ := 
  complexify_ne_bot_of_not_hasHodgeConiveau X h

/-! ### The coniveau-zero gap, reduced to canonical form -/

/-- The complement of the whole variety is the empty open. -/
theorem clayHodgeFaithful_complOpen_carrier {N d : Nat} (X : SmoothProjectiveVariety N d) :
    X.complOpen X.carrier X.isClosed_zariski = (⊥ : TopologicalSpace.Opens X.topCat) := 
  complOpen_carrier_eq_bot X

/-- **The remaining gap for coniveau zero**, in canonical form: the restriction out of the empty
open is zero.  This is not `True`-valued: `bettiQRestrict` is `singleFunctor.map (freeZMap h) ≫ ·`, so
zero would have to come from `freeZ X ⊥` being a zero object. -/
def clayHodgeFaithful_emptyRestriction_obligation : Prop := 
  restriction_from_empty_is_zero_obligation

/-- The original coniveau-zero obligation follows from the canonical one. -/
theorem clayHodgeFaithful_emptyComplement_of_empty
    (h : clayHodgeFaithful_emptyRestriction_obligation) :
    empty_complement_restriction_is_zero := 
  empty_complement_restriction_of_empty_restriction h

/-- **One class in a Hodge component bounds the line it spans.**  If `bettiToComplex a` lies in
`H^{p,q}`, then the complexification of the line `Rat . a` is contained in `H^{p,q}`.  This makes the
single-class and subspace readings of the conclusion interchangeable. -/
theorem clayHodgeFaithful_span_singleton_le {N d k p q : Nat} (X : SmoothProjectiveVariety N d)
    (a : BettiQ X.topCat k)
    (h : bettiToComplex X.topCat k a ∈ hodgeComponent X k p q) :
    complexify (Submodule.span Rat {a}) ≤ hodgeComponent X k p q := 
  complexify_span_singleton_le X a h

/-- **Coefficient extension is injective, so a rational subspace vanishes iff its
complexification does.**  Previously this direction was a named obligation in this repository;
it is now a theorem, so the `k < c` case of the coniveau comparison carries no hypothesis. -/
theorem clayHodgeFaithful_complexify_eq_bot_iff {N d : Nat} (X : SmoothProjectiveVariety N d)
    (k : Nat) (H : Submodule Rat (BettiQ X.topCat k)) :
    complexify H = ⊥ ↔ H = ⊥ := 
  complexify_eq_bot_iff H

/-- **Beyond the cohomological degree the conjecture holds, with no remaining hypothesis.** -/
theorem clayHodgeFaithful_out_of_degree {N d : Nat} (X : SmoothProjectiveVariety N d) {k c : Nat}
    (hc : k < c) (H : Submodule Rat (BettiQ X.topCat k))
    (h : HasHodgeConiveau X k c H) : HasGeometricConiveau X k c H := 
  generalizedHodgeConjecture_of_lt_unconditional X hc H h

/-- **For one class, the coniveau hypothesis and Hodge-component membership are the same condition.**

`HasHodgeConiveau X (2p) p (Q·a)` iff `bettiToComplex a ∈ H^{p,p}`.  This closes the last degree of
freedom in the ordinary conjecture's hypothesis: whether a reader thinks of the hypothesis as
"a class lies in a Hodge component" or as "its line has Hodge coniveau >= p", the two are provably
equal here rather than merely intended to agree. -/
theorem clayHodgeFaithful_single_class_iff {N d p : Nat} (X : SmoothProjectiveVariety N d)
    (a : BettiQ X.topCat (2 * p)) :
    HasHodgeConiveau X (2 * p) p (Submodule.span Rat {a}) ↔
      bettiToComplex X.topCat ((2 * p : Nat) : Int) a ∈ hodgeComponent X (2 * p) p p := 
  hasHodgeConiveau_span_singleton_iff_component X a

/-- The single-class equivalence is vacuous exactly when the cohomology of that degree is: with trivial
cohomology the class is `0`, the spanned line is `⊥`, and the hypothesis holds.  Stated so the
equivalence is not mistaken for a statement that settles anything about cohomology. -/
theorem clayHodgeFaithful_single_class_vacuous {N d p : Nat} (X : SmoothProjectiveVariety N d)
    [Subsingleton (BettiQ X.topCat ((2 * p : Nat) : Int))]
    (a : BettiQ X.topCat ((2 * p : Nat) : Int)) :
    HasHodgeConiveau X (2 * p) p (Submodule.span Rat {a}) := 
  hasHodgeConiveau_span_singleton_of_subsingleton X a

/-- The `(2p,p)` bridge obligation, discharged: what used to be a named obligation is a theorem. -/
theorem clayHodgeFaithful_coniveau_bridge_holds :
    hodgeConiveau_to_component_obligation := 
  hodgeConiveau_to_component_obligation_holds

/-- **The statement's domain is inhabited**: `CP 0` is a genuine smooth projective variety, so both
conjectures range over at least one object rather than quantifying over nothing.  This is the
empty-domain question that PR #9's defect class consists of, answered for this statement. -/
theorem clayHodgeFaithful_domain_inhabited : Nonempty (SmoothProjectiveVariety 0 0) := 
  smoothProjectiveVariety_zero_zero_inhabited

end Problems.Hodge