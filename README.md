# Millennium Prize Problems in Lean 4

This repository contains Lean 4 formulations of the seven Millennium Prize Problems described by
the Clay Mathematics Institute. It focuses on the problem statements and the mathematics needed to
express them, not on claiming solutions.

<p align="center">
  <img src="millennium_problems.png" alt="The seven Millennium Prize Problems">
</p>

## Getting started

```bash
lake exe cache get   # Mathlib build cache
lake build           # builds the statements (`Problems`) and the checks (`Tests`)
python3 scripts/clay_refs.py verify
```

The second command checks the Lean development. The third verifies the local copies of the official
Clay PDFs. The same three steps run in CI on every push and pull request.

## The seven problems

| Problem | Lean file | Propositions that count as a solution | Status |
|---|---|---|---|
| P versus NP | `Problems/PVersusNP/Millennium.lean` | `Millennium.ClayPVersusNP` (P = NP) or `Millennium.ClayPVersusNP.Formulations.NegativeBranch` (P ≠ NP) | Open |
| Riemann Hypothesis | `Problems/RiemannHypothesis/Millennium.lean` | `Millennium.ClayRiemannHypothesis` | Open |
| Navier–Stokes | `Problems/NavierStokes/Millennium.lean` | any one of `MillenniumNavierStokes.FeffermanA`, `FeffermanB`, `FeffermanC`, `FeffermanD` | Open |
| Birch and Swinnerton-Dyer | `Problems/BirchSwinnertonDyer/Millennium.lean` | `MillenniumBirchSwinnertonDyer.ClayBirchSwinnertonDyer` | Open |
| Poincaré Conjecture | `Problems/Poincare/Millennium.lean` | `MillenniumPoincare.ClayPoincareConjecture` | Solved by Perelman; Lean proof not included |
| Hodge Conjecture (axiomatic interface) | `Problems/Hodge/Millennium.lean` | `MillenniumHodge.ClayHodge` | Open; repaired interface, not a faithful statement (see below) |
| Hodge Conjecture (faithful statement) | `Problems/Hodge/FaithfulStatement.lean` | `Problems.Hodge.clayHodgeFaithful` | Open; construction-based statement (see below) |
| Yang–Mills existence and mass gap | `Problems/YangMills/Millennium.lean` | none | Statement incomplete, not a valid target (see below) |

`Problems/Registry.lean` records the same information as checked Lean metadata, including the
status of each statement.

## How to claim a solution

A solution is a `sorry`-free proof of one of the propositions in the table, using only the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`; check with `#print axioms`).

- **Riemann, Birch and Swinnerton-Dyer, Poincaré.** Each file ends with a placeholder theorem
  `clay_prize_*` whose body is `sorry`. Replace the body.
- **P versus NP and Navier–Stokes.** These problems ask *which* of several alternatives holds, so
  the alternatives are exposed as separate propositions and there is no placeholder. There is
  deliberately no aggregate declaration either: the disjunction of the alternatives is a classical
  tautology, and an inductive type with one constructor per alternative is inhabited by classical
  case analysis. Both facts are compiled in `Tests/AggregateTargets.lean`, and the Navier–Stokes
  disjunction is proved outright in `Tests/NavierStokes/AggregateIsTrivial.lean` (zero force plus
  the scaling symmetry of the equations, no fluid dynamics).
- **Yang–Mills.** Not a valid target until the statement is rewritten; see the next section.
- **Hodge — two registered statements, both open.**

  `MillenniumHodge.ClayHodge` (`Problems/Hodge/Millennium.lean`) is the axiomatic interface the
  September 2026 review found defective.  Three of its defects are repaired below, but it remains
  an interface: complex cohomology, the Hodge summands, the cycle-class map and the rational-complex
  comparison are *fields* of a data record, and seven `IsCanonical` axioms pin them partly.  The
  interface is now provably **stronger** than the conjecture
  (`Tests/Hodge/ClayOverstrength.lean`, `clayHodge_iff_full_span_all`), so it is not a faithful
  target.  It is retained because 257 theorems in `Tests/Hodge/` constrain it and deleting it would
  orphan them without disproving anything.

  `Problems.Hodge.clayHodgeFaithful` (`Problems/Hodge/FaithfulStatement.lean`) is the
  **construction-based** statement: derived-sheaf cohomology of the constant sheaf `ℚ_{X^an}`,
  Hodge components `F^p ∩ conj F^q` for the filtration built from the holomorphic de Rham complex,
  varieties as closed subvarieties of `ℂℙ^N`, and algebraicity by Grothendieck's excision condition.
  It is ported from the Apache-2.0 formalization `hodge-computer/statement` (commit `f65f5af`) and
  re-based onto this repository's Mathlib `v4.31.0` in twenty-seven modules under `Vendored/`, all of which
  build with zero errors and zero `sorry`.  Faithfulness to that upstream baseline is machine-checked
  in `docs/FAITHFULNESS_AUDIT.md`: declarations extracted from both trees and diffed, 0 missing and
  0 signature differences across 190 shared declarations, every added declaration listed.

  The classical statement is derived inside Lean from Grothendieck's generalized one
  (`Problems.Hodge.clayHodgeFaithful_of_grothendieck`), and non-vacuity is machine-checked
  (`clayHodgeFaithful_filtration_antitone`, `..._filtration_zero`, `..._cp0_dim`, standard axioms
  only).  The two registry entries are deliberately **not linked**;
  `Tests/Hodge/FaithfulRegistry.lean` pins that separation so a future edit cannot merge them
  silently, and `Tests/Hodge/FaithfulRegistryNegControl.lean` shows the separation check is
  refutable in form rather than a restatement.

  ### What is proved about the faithful statement

  Beyond its being well-formed, four structural facts are machine-checked (all with standard axioms
  only, no `sorryAx`):

  - `hasHodgeConiveau_two_mul_iff`: at `(k, c) = (2p, p)` the hypothesis is **equivalent** to
    `complexify H ≤ H^{p,p}`, the textbook condition on a rational Hodge class.  Both directions.
  - `ordinaryHodgeConjecture_iff_coniveauForm`: the ordinary conjecture with the textbook hypothesis
    and the one with the coniveau hypothesis are equivalent, so the wording does not depend on which
    description of a Hodge class is used.
  - `hasHodgeConiveau_antitone`, `hasHodgeConiveau_sup`, `hasGeometricConiveau_of_le`,
    `hasHodgeConiveau_max_degree`: the Hodge side is antitone in `c`, closed under joins, and at
    maximal coniveau forces purity; the geometric side is downward closed in the subspace.  These are
    what make a coniveau filtration definable at all.
  - `hodgeConjecture_holds_for_cycleClasses`: **the easy direction of the Hodge conjecture, proved.**
    For a codimension-`p` cycle whose class satisfies the two defining properties of a cycle class
    (it lies in `H^{p,p}`, and restricts to zero away from its support), both the hypothesis and the
    conclusion of the generalized conjecture hold, with the cycle's own support as witness.  This is
    verified, not assumed, on algebraic classes.

  What is **not** established, stated as machine-checked fact rather than prose:

  - The cycle-class map is pinned only as far as the conjecture's statements need.  It is **not**
    pinned geometrically, and that is `zero_satisfies_class_properties`: the zero class satisfies both
    properties, so nothing on their strength can claim the map is determined.  A Gysin class would
    need a cup-product pairing, proper pushforward and a cycle-class construction on Betti
    cohomology, none of which this repository has.
  - The `k < c` case of the generalized conjecture is closed **unconditionally**
    (`generalizedHodgeConjecture_of_lt_unconditional`).  Earlier versions of this repository
    recorded it as conditional on `bettiToComplex_injective_obligation`, on the reasoning that
    splitting `ℚ → ℂ` would need a ring homomorphism `ℂ → ℚ`.  That reasoning was wrong: what the
    argument needs is a `ℚ`-**linear** left inverse, and `ℚ` being a division ring supplies one
    (`LinearMap.exists_leftInverse_of_injective`).  The retraction only has to be additive, so it
    makes `ℚ → ℂ` a split monomorphism of abelian groups; the sheaf-to-cohomology chain preserves
    split monos, hence injectivity (`bettiToComplex_injective`, `complexify_eq_bot_iff`).
    The corrected argument follows `hodge-computer/statement` PR #1, which proves it on 4.36.
  - The hypothesis is **vacuous when the cohomology of that degree is trivial**
    (`ordinaryConjecture_hypothesis_trivial_of_subsingleton`): if `BettiQ X (2p)` is a subsingleton then
    every class satisfies it.  So the statement's content rests on `BettiQ` being nontrivial, which is
    infrastructure, not phrasing.  No theorem here exhibits a nonzero cohomology class, so non-vacuity
    is **not** certified; the gap is `bettiQ_nontrivial_obligation`.  It is not vacuous-*true* either:
    the conclusion still demands a closed `Z` of codimension `p`, which trivial cohomology does not
    supply.
  - Hodge components are `⊥` outside the geometric range (`hodgeComponent_eq_bot_of_gt`), **given**
    the holomorphic Poincaré lemma, which this repository does not prove.  So that statement is
    conditional too, and the condition is named in its signature rather than assumed.

  Neither statement is proved.

## Known incomplete statements and repaired ones

A review in September 2026 (with an independent contribution by Kevin Buzzard, PR #9) found that
two of the formal statements are interface sketches whose data are not pinned down by the stated
properties.

- **Hodge — repaired.** Three Hodge defects are fixed:
  (i) `points` was required to be in bijection with the whole `Scheme` hom-set `Spec ℂ ⟶ X`, which
  has more than continuum many elements whenever it is nonempty, while also injecting into a finite
  projective space; hence every variety was point-free and `ClayHodge` was vacuously true. It is now
  in bijection with the **sections** of the structure morphism, i.e. the rational points
  (`Tests/Hodge/StatementIsVacuous.lean`).
  (ii) `cycle_class` was free data, so replacing it by zero preserved every "canonical" anchor and
  made `ClayHodge` force all even-degree rational cohomology to vanish. `IsCanonical` now carries
  `cycle_class_nontrivial`, which excludes the zero map
  (`Tests/Hodge/CycleClassUnconstrained.lean`), **and** `fundamental_class_nontrivial`: a variety
  with a complex point has a nonzero degree-`0` cycle class, its fundamental class. The second
  constraint is degree-specific rather than "nonzero somewhere"
  (`Tests/Hodge/FundamentalClassSharpening.lean`, which also shows the degree-`0` constraints do not
  themselves forbid such a class).
  (iii) The Hodge summands were free up to inflation: replacing every in-degree summand by `⊤` kept
  the data coherent and made every even-degree class a Hodge class, so `ClayHodge` at that data
  demanded far more than the conjecture. `IsCanonical` now carries `hodge_summands_disjoint`, so
  distinct summands of a degree must meet only in `0`
  (`Tests/Hodge/MaximalHodgeBlocked.lean`).
  `Probes/Hodge/OldVacuityRoute.lean` records that the previous vacuity argument's first step no longer
  type-checks. The statement is still an axiomatic interface: a fully faithful version needs
  the analytic topology on `X(ℂ)`, singular cohomology with a defined Hodge decomposition, a defined
  cycle-class map, and the rational–complex comparison isomorphism, none of which exist in Mathlib.
    **Degree zero: settled by ANCHOR, not by proof.**  Geometrically, a codimension-`0` closed
  subscheme of an irreducible variety is the variety itself, so degree-zero cycles span
  `H^0(X,ℚ) ≌ ℚ`.  That reasoning is *why the anchor is plausible*; it is not formalized.
  `IsCanonical` records the conclusion as the field `degree_zero_cycles_span`, and that field
  **is** the `p = 0` instance of the Clay containment (`algebraic_cohomology 0 = ⊤` makes
  `hodge_class 0 ≤ algebraic_cohomology 0` hold trivially).  So
  `Tests/Hodge/DegreeZeroProvable.lean` (`canonical_hodgeConjecture_degree_zero`) is
  `rw [hR.degree_zero_cycles_span X]; exact le_top`: it discharges `p = 0` **by instantiating the
  hypothesis**, and must not be counted as a proved fragment or as progress on `ClayHodge`.

  (An earlier version of this paragraph called it a "Proved fragment" and said it was "proved rather
  than assumed".  That was wrong and is corrected here.)
  `Tests/Hodge/AnchorConsistency.lean` shows the degree-zero anchors are jointly consistent:
  `degree_zero_anchors_force_nontrivial` proves the pair forces `H^0` to be nontrivial, while
  `zero_model_span_shape` shows the span anchor alone is vacuous on a trivial group.

  **Open gap (over-strength).**  `ClayHodge` is not merely the Hodge conjecture on this interface:
  `Tests/Hodge/ClayOverstrength.lean` proves `clayHodge_iff_full_span_all`, i.e. `ClayHodge` holds
  exactly when **every** canonical realization has its cycle classes spanning the **whole** rational
  cohomology group in every even degree.  The proof replaces each realization's Hodge decomposition by
  a one-summand-per-degree family (`inflateRealization`), which is still canonical -- every anchor reads
  fields that inflation does not touch -- but whose Hodge class spaces are all of `H^2p`, so the Clay
  containment there demands full span.  A faithful Hodge theory has transcendental classes, so that
  demand is false; accordingly the missing numerical anchor (`dim H^{p,p} = h^{p,p}`) is *necessary*.
  `SummandSizeGap.lean` isolates the same obstruction locally, and `Probes/Hodge/SingleSummandInflation.lean`
  exhibits a coherent, disjoint, spanning model with a full `H^{p,p}`.  The consequence is stronger
  than "too strong": `clayHodge_forbids_transcendental` shows `ClayHodge` **denies the existence of
  any rational class outside the cycle span**, i.e. denies transcendental classes in every canonical
  realization.  Real Hodge theory has them (a K3 surface has `b₂ = 22` and Picard rank 20), so the
  anchored statement contradicts geometry rather than merely overstating the conjecture.  Such a class
  can only live in degree `≥ 1` (`transcendental_degree_pos`), matching the reduction to positive
  degrees.
  **What a repair has to look like.**  Two rounds of negative results narrow the shape sharply.
  `InflationInvariance.lean` proves a meta-theorem: any anchor satisfied by every inflated package
  cannot repair the interface, so the anchor must fail on at least one inflation. And
  `PropernessNotEnough.lean` proves that an *existence*-style numerical anchor ("some positive degree
  is proper") does not suffice either -- `mixedData` satisfies it in degree 1 while being full in
  degree 2, and the conjecture fails there (`mixedData_not_hodgeConjecture`, with an explicit witness
  vector). `Tests/Hodge/DimensionAnchor.lean` states the positive shape that remains:

      NumProper d p  :=  dim H^{p,p} < dim H^{2p}

  a **numerical**, **per-degree**, **universal** bound (`h^{p,p} < b_{2p}` in geometric terms).
  `dimension_anchor_blocks_inflation` shows it fails at every inflation (so it can separate the
  over-strength packages); `mixedData_numProper_one` and `mixedData_not_numProper_two` show the
  quantifier is the operative part; `dimension_anchor_admits_ordinary_packages` shows it is
  satisfiable, so it is not a contradiction. But it is **not sufficient**, and the same file proves
  that too: `complex_dimension_does_not_bound_rational_classes` exhibits an injective rational
  embedding of `ℚ` into a two-dimensional complex space whose image lies in a **one-dimensional**
  complex line, so the complex summand is proper while the rational Hodge class space is *all* of the
  rational cohomology. The interface only requires `extension_of_scalars_qc` to be injective; nothing
  ties the rational and complex dimension scales together. A sufficient anchor must therefore also
  bound the rational Hodge classes and force the two scales to agree.

  So the honest summary is: the anchor must be **numerical, per-degree, universal** -- and, in
  addition, **rational-side**. The first three properties rule out the structural and existence-style
  candidates; the fourth is what the complex-side bound alone cannot supply.

  The corrected form is stated and checked in the same file:

      RatProper d p  :=  dim_ℚ (hodge_class p) < dim_ℚ (cohomology_q (2p))

  `ratProper_implies_class_ne_top` proves it supplies the implication the complex-side bound cannot --
  a strictly smaller rational class space is not the whole space, so the Clay containment stops being
  the trivial `⊤ ≤ ·`. `ratAnchor_blocks_inflation` shows it separates every inflated package,
  `ratAnchor_admits_ordinary_packages` shows it is satisfiable. It is **one necessary condition,
  not a completed repair**: the summand can still be a proper subspace of the wrong size, and nothing
  in these files forces `dim H^{p,p} = h^{p,p}`.

  **A degree-zero caveat on the rational form.**  Applying `RatProper` at `p = 0` is wrong, and
  `Tests/Hodge/RepairDegreeZeroFix.lean` proves it: a faithful Hodge decomposition has
  `H^{0,0} = H^0`, so `hodge_class 0` is the whole rational cohomology and the strict inequality reads
  `dim = dim < dim`.  `repair_all_degrees_incompatible_with_full_h_zero` shows an anchor quantified
  over all degrees is then satisfied by nothing -- a repair conjoined over every degree is empty on
  exactly the geometry it is meant to describe.  The corrected repair predicate exempts `p = 0`
  (`RepairedQuantifier.IsRepaired`), and degree zero is not conjectural content anyway: degree-zero
  cycles are proved to span `H^0` for every canonical realization.

  **The repaired statement.**  `Tests/Hodge/RepairedQuantifier.lean` applies the corrected anchor at
  the quantified level, where the defect lives:

      IsRepaired R  :=  R.IsCanonical  ∧  (∀ X p ≠ 0, RatProper (R.data X) p)

  `clayHodge_implies_repaired` shows the repair preserves the forward implication (a repair that lost
  it would be a different conjecture); `not_repaired_all_inflations` shows it still excludes every
  inflated package, so `ClayOverstrength`'s derivation step is blocked
  (`inflation_escape_blocked`).  And `repaired_vacuous_if_empty` states the limit plainly: the repair
  **adds** an inhabitance obligation rather than discharging it.

  **Open gap (inhabitance).** `ClayHodge` quantifies over `IsCanonical` realizations; an empty class
  would make it vacuously true again. `Tests/Hodge/VacuityAudit.lean` proves the conditional
  (`clay_hodge_vacuous_of_no_canonical`) and `Tests/Hodge/VacuityObstruction.lean` proves a canonical
  realization must have a nontrivial Betti cohomology group (`canonical_needs_nontrivial_betti`).

  The Betti *object* is not the obstacle: this library defines `bettiCohomology` as the linear dual of
  Mathlib's singular homology, and the module structures a `HodgeData` needs on it all exist
  (`Tests/Hodge/InhabitanceLedger.lean`).  What blocks inhabitance is that the anchors are *uniform* --
  one realization must satisfy them for every variety and every degree at once -- and that a Hodge
  decomposition of `bettiCohomology`, a geometric cycle-class map, and a codimension for
  `IdealSheafData` are all still missing for every `X`.  The statement is therefore no longer
  point-free and no longer satisfiable by arbitrary data substitution, but its inhabitance is **not**
  established.
- **Yang–Mills.** The quantum-field-theory data are not tied to Yang–Mills theory or to
  relativity: the gauge field stores connection and curvature independently, the Lie algebra has
  no bracket, the Poincaré group is an arbitrary group unrelated to the Hamiltonian, and the
  "unbounded" physical Hamiltonian is tied to the spectrum of a bounded operator. The existence
  statement can therefore be satisfied by a two-dimensional toy model. (Until September 2026 the
  vacuum-uniqueness axiom was also contradictory, which made the theory structure uninhabited;
  that slip is fixed.)

Contributions that replace these sketches with faithful statements are very welcome; they are
substantial projects, not patches.

## Formalization scope

The statements follow the Clay PDFs included in this repository. Some subjects require explicit
interfaces for mathematics that is not yet available directly in Mathlib:

- Navier–Stokes represents Fefferman's four cases (A)–(D) directly. Fields are smooth on the closed
  half-space `ℝ³ × [0,∞)`; the equations and the derivative bounds are imposed on the open
  half-space `t > 0`, because the ambient derivative used in the equations is not meaningful on the
  boundary. The pressure-periodicity erratum is included.
- P versus NP uses a concrete finite-alphabet Turing-machine model and Cook's verifier definition,
  with certificates that are strings over a finite alphabet.
- Birch and Swinnerton-Dyer packages the analytic continuation of the L-series as explicit data;
  the target is existential in that data, so a proof must also supply the continuation and a finite
  rank.
- Riemann is equivalent to Mathlib's `RiemannHypothesis`; Poincaré is equivalent to the shape of
  Mathlib's `proof_wanted` statement.
- Hodge and Yang–Mills are axiomatic sketches, see above.

The detailed choices and related declarations are listed in `Problems/Registry.lean` and documented
inside the corresponding Lean files.

## Tests

The `Tests` library is built by `lake build` and holds compiled facts about the statements:
sanity checks that must keep holding (equivalences with Mathlib statements, axiom audits,
inhabitation of data types), and regression witnesses that show why certain formulations are not
targets. A regression witness is expected to stop compiling when the statement it exposes is fixed.

## Repository layout

| Path | Contents |
|---|---|
| `Problems/` | The seven statements and their supporting definitions |
| `Problems/Common/` | Definitions shared by several problems |
| `Problems/Registry.lean` | A checked index of the problems, their status, and related declarations |
| `Problems/*/references/clay/` | Local copies of the official Clay PDFs |
| `Tests/` | Compiled sanity checks and regression witnesses |
| `scripts/clay_refs.py` | Downloads or verifies the Clay PDFs |
| `.github/workflows/ci.yml` | Continuous integration: build and PDF verification |

## History of statement fixes

- 2026-04: Navier–Stokes vacuous-domain loophole closed after issue #4.
- 2026-06: Navier–Stokes aggregate disjunction removed after issue #5 (it was reintroduced in
  July and removed again in September).
- 2026-09: independent review. Smoothness order fixed to `C^∞` (PR #7); Yang–Mills locality
  direction fixed (PR #8); Navier–Stokes equations moved to the open half-space; P versus NP
  certificate encoding fixed (every language was in NP); Yang–Mills vacuum-uniqueness axiom fixed;
  Birch–Swinnerton-Dyer auxiliary formulations with empty data types removed or weakened; Hodge
  and Yang–Mills demoted to `statement_incomplete`; `Tests` library and CI added.

## References

- [Clay Mathematics Institute: Millennium Problems](https://www.claymath.org/millennium-problems/)
- [Lean 4](https://leanprover.github.io/)
- [Mathlib documentation](https://leanprover-community.github.io/mathlib4_docs/)

## Contributing

Contributions that improve the accuracy of the statements, replace temporary mathematical
interfaces with native Mathlib constructions, add tests, or provide formal proofs are welcome.
Statement changes should come with a test in `Tests/` showing that the new statement is not
trivially provable or refutable.