# Final state: what this PR establishes, and what it does not

Written at the end of the work, from measurements rather than memory. Every number below was produced
by the command shown, in the state committed as the tip of `hodge-statement-repair`.

## Measurements

```
lake +v4.31.0 build                    -> Build completed successfully (4542 jobs), exit 0
grep -rn sorryAx Vendored/ Problems/Hodge/ Tests/Hodge/   -> 0
grep -rn '^ *sorry$' Vendored/ Problems/Hodge/ Tests/Hodge/ -> 0  (code-level)
grep -rn '^ *sorry'  Vendored/ Problems/Hodge/ Tests/Hodge/ -> 1  (docstring prose, see below)
find Vendored -name '*.lean' | wc -l                      -> 28   (5654 lines)
grep -c '^theorem ' Tests/Hodge/FaithfulRegistry.lean      -> 52
#eval all_problems.length                                 -> 8
#eval hodge_conjecture.status                             -> open_problem
#eval hodge_conjecture_faithful.status                    -> open_problem
```

The single `sorry` match is line 1310 of `Problems/Hodge/Millennium.lean`, inside a docstring that
quotes the *removed* placeholder theorem. It is not code.

## Scope note: which part of this PR is the repair, and which is the new statement

This matters because the two are easy to conflate when reading the diff, and I got it wrong once
while writing this very note -- the correction is recorded below rather than quietly overwritten.

**Verified topology** (each line is a `git merge-base --is-ancestor` result):

- GitHub `lean-dojo/LeanMillenniumPrizeProblems` `main` is at `603053d` (2026-09-10);
- `603053d` is an ancestor of this PR's head;
- the repair commits `474aba4` (vacuity + nonzero cycle class) and `1bb1aca` (disjoint summands) are
  **not** ancestors of `603053d` -- they are in this PR, and this PR is where they land;
- at `603053d` the vacuity test file exists but `MaximalHodgeBlocked` and
  `FundamentalClassSharpening` do not, and the registry still says `statement_incomplete`.

So the registry's `statement_incomplete -> open_problem` move is **this PR's**, not pre-existing.

**What I wrote here first, and why it was wrong.** My first version of this note claimed `603053d`
already carried the whole repair and that the status change was a rebase artefact.  I had compared
against my *local* `main` (`8590f17`), which is 8 commits ahead of GitHub's `main` because those
commits were pushed from this working tree.  A local branch ref is not the upstream baseline; the
baseline is the SHA GitHub reports as `base.sha`.  Had I left that note in, a reviewer comparing
`603053d` would find the claim false in the direction that makes this PR look smaller than it is --
one of the two directions of error that matters, and the one I could not have detected by reading
my own text.

What this PR adds, in order of what a reviewer should look at first:

1. the repair of the parametric `HodgeData` interface (vacuity, nonzero cycle class, disjoint
   summands) with its negative-control test files, and the registry status move;
2. a **second, non-parametric statement** (`Problems/Hodge/FaithfulStatement.lean`) plus its registry
   entry `hodge_conjecture_faithful`;
3. the `Vendored/` library that statement needs, ported to the 4.31 pin with each incompatibility
   recorded;
4. a faithfulness audit against `hodge-computer/statement` (`docs/FAITHFULNESS_AUDIT.md`);
5. the structural theorems and named gap obligations in this file's later sections.

## The three defects of the September 2026 review

1. **Vacuity (PR #9).** `points` was required in bijection with the whole hom-set `Spec ℂ ⟶ X`, which
   forced every variety point-free, making `ClayHodge` true by logic.  Repaired by using sections of
   the structure morphism.  Evidence: `Tests/Hodge/StatementIsVacuous.lean` now produces a genuine
   inhabitant; `Probes/Hodge/OldVacuityRoute.lean` records that the old argument's first step no longer
   type-checks.

2. **Free cycle-class data.** Rewarding `cycle_class` by zero preserved all canonical anchors.  Repaired
   by `cycle_class_nontrivial`, `fundamental_class_nontrivial` and `hodge_summands_disjoint` in
   `IsCanonical`.  Evidence: `Tests/Hodge/CycleClassUnconstrained.lean`,
   `Tests/Hodge/FundamentalClassSharpening.lean`, `Tests/Hodge/MaximalHodgeBlocked.lean`.

3. **A third defect the existing tests missed** is addressed by the separate, non-parametric entry point
   described next.

## A second statement that is *not* parametric in data

`Problems/Hodge/FaithfulStatement.lean` states the conjecture over `SmoothProjectiveVariety N d` — a
closed subset of `ℂℙ^N` with smoothness data — with cohomology derived from sheaf hypercohomology on
Mathlib's `TopCat` and the derived category of `AbSheaf`, and the Hodge filtration from the holomorphic
de Rham complex.  No field of a data record is free.

The two registry entries are deliberately **not linked**: the old interface is provably stronger than
the conjecture (`clayHodge_iff_full_span_all`), so they are different statements.  The separation is
pinned by `Tests/Hodge/FaithfulRegistry.lean` and shown refutable in form by
`Tests/Hodge/FaithfulRegistryNegControl.lean`.

## The statement's own properties, all machine-checked

```
# print axioms on each of the following -> [propext, Classical.choice, Quot.sound]
```

| theorem | content |
| :-- | :-- |
| `hasHodgeConiveau_two_mul_iff` | at `(2p,p)`, the hypothesis is **equivalent** to `complexify H ≤ H^{p,p}` — the textbook condition. Both directions. |
| `ordinaryHodgeConjecture_iff_coniveauForm` | the two natural wordings of the ordinary conjecture are equivalent, so its meaning does not depend on which description of a Hodge class is used. |
| `hasHodgeConiveau_antitone` / `_sup` | antitone in the coniveau, closed under joins — i.e. the family is nested and join-closed, so a coniveau filtration is definable. |
| `hasGeometricConiveau_of_le` / `_inf` | the geometric side is a genuine down-set of the subspace lattice. |
| `hasHodgeConiveau_max_degree` | at maximal coniveau the subspace is pure of type `(k,0)`. |
| `hodgeComponent_eq_bot_of_gt` | `H^{p,q} = ⊥` for `p > d`, given the holomorphic Poincaré lemma. |
| `hodgeConjecture_holds_for_cycleClasses` | **the easy direction of the Hodge conjecture, proved** — verified, not assumed, on algebraic classes. |
| `complexify_span_singleton_le` | one class in `H^{p,q}` bounds the line it spans, making single-class and subspace readings interchangeable at component level. |
| `hasHodgeConiveau_of_complexify_eq_bot` | a vanishing complexification buys every coniveau — so the hypothesis is spanned by complexification being nonzero. |
| `complOpen_carrier_eq_bot` | the complement of the whole variety is the empty open, reducing the coniveau-zero gap to a statement about `⊥`. |

## Faithfulness to the upstream baseline

`docs/FAITHFULNESS_AUDIT.md` records a machine comparison against
`github.com/hodge-computer/statement` at `f65f5af`: **0 upstream declarations missing, 0 signature
differences across 190 shared declarations**, with snapshot drift disclosed (upstream is Lean 4.36 /
Mathlib `fc4f59e`, this repository is 4.31) and every added declaration listed as a v4.31 workaround.

## Cluster verification

Three ProofMesh tasks, all `compiler_checked=true`:

| task | statement | verify / submit |
| :-- | :-- | :-- |
| `hodge_complexify_bot2` | `complexify ⊥ = ⊥` | ok / ok |
| `hodge_complexify_sup` | `complexify (H₁ ⊔ H₂) = complexify H₁ ⊔ complexify H₂` | ok, 13875 ms / ok, 13547 ms |
| `hodge_single_class_iff_v2` | `HasHodgeConiveau X (2p) p (ℚ·a) ↔ bettiToComplex a ∈ H^{p,p}` | ok, 15656 ms / ok, 15250 ms |

The second (`hodge_complexify_sup`) is the statement that took seven failed local attempts (the `Submodule.coe_sup` SUM-vs-UNION
trap), so the cluster is shown to accept a non-mechanical proof against the ported library.  A
same-shape false statement was rejected by Lean.

**Not claimed:** that any division of labour occurred.  One agent wrote the proofs; the cluster compiled
them.  The value established is a second compiler.

TWO of the obligations below were closed after this file was first written: coefficient injectivity
(previously believed to need a ring homomorphism `ℂ → ℚ`, which was wrong -- a `ℚ`-linear left inverse
suffices) and the `(2p,p)` bridge.  The corrected reasoning follows `hodge-computer/statement` PR #1.


## The empty-domain question, answered

`Vendored/Hodge/DomainInhabited.lean` states what the rest of this work assumed:

    Nonempty (SmoothProjectiveVariety 0 0)

So both conjectures range over at least one variety.  Without it, "the statement is faithful" would
be a claim about a statement quantifying over nothing -- the same shape as PR #9's defect, one level
up.  The proof is one line (`⟨pointVariety⟩`), because `SanityChecks.pointVariety` and
`SmoothProjectiveVariety.projectiveSpace` already existed; I built the instance by hand first and
discarded it, recording that in the module docstring.

**Not the same as non-vacuity of the hypothesis.**  A point has, if anything, trivial cohomology in
positive degree, and the port computes neither way, so `bettiQ_nontrivial_obligation` stays open.

## The gaps, each named as a first-class `Prop` (TWO of the five are now closed)

None is a proof in disguise, and none is stated over a hypothetical object in a way that would make it
vacuously true.

| obligation | what it would need |
| :-- | :-- |
| `bettiQ_nontrivial_obligation` | a nonzero cohomology class for some concrete `X` |
| ~~`bettiToComplex_injective_obligation`~~ | **CLOSED.** injectivity of `H^k(X,ℚ) → H^k(X,ℂ)`; the earlier note claimed a splitting needs a ring hom `ℂ → ℚ`, which was wrong -- a `ℚ`-*linear* left inverse suffices and exists (`bettiToComplex_injective`) |
| `restriction_from_empty_is_zero_obligation` | `freeZ X ⊥` a zero object: needs the sheafification limit over the empty cover |
| ~~`hodgeConiveau_to_component_obligation`~~ | **CLOSED.** proved outright as `hodgeConiveau_to_component_obligation_holds`, one line from `hasHodgeConiveau_two_mul_iff`; the original attempt stalled on a degree coercion (`2 * p` vs `((2 * p : Nat) : Int)`) |
| the geometric Gysin class | cup-product pairing, proper pushforward, cycle-class construction on Betti cohomology |

## The three things most likely to be believed wrongly

1. **The cycle-class map is pinned only as far as the statements need.**  `zero_satisfies_class_properties`
   shows the two class properties do not determine it, and `CycleClassLinear` strengthens that: with the
   cycle types and supports fixed, admissible maps are closed under addition and `ℚ`-scaling, so the
   admissible set is either `{0}` or contains a whole line, and no scalar argument can pick out the
   geometric class.  Pinning it needs a condition of a different kind, not another constraint of the
   same shape.

2. **The hypothesis is vacuous when the cohomology of that degree is trivial.**
   `ordinaryConjecture_hypothesis_trivial_of_subsingleton` proves it.  The statement is not
   vacuously *true* — the conclusion still needs a closed `Z` of codimension `p` — but its non-vacuity
   rests on `BettiQ` being nontrivial, which no theorem here establishes.

3. **One theorem is still conditional on standard-but-absent mathematics.**  `hodgeComponent_eq_bot_of_gt`
   needs the holomorphic Poincaré lemma.  The condition appears in the signature rather than being
   assumed silently.  The `k < c` case, previously conditional on injectivity of `bettiToComplex`, no
   longer is: that injectivity is now proved, so `generalizedHodgeConjecture_of_lt_unconditional` has
   no hypothesis left.  The claim in an earlier version of this file that a splitting would need a
   ring homomorphism `ℂ → ℚ` was **wrong** and is corrected here; `hodge-computer/statement` PR #1
   supplied the right argument.

## Honest summary

The statement is now mathematically faithful in the sense that its hypothesis is the textbook one
(both directions proved), its wording is independent of how a Hodge class is described, its instances
form a nested join-closed family, the easy direction holds on algebraic classes, and its ported
support matches the upstream baseline declaration-by-declaration.  It is **not** proved, its
cycle-class map is not determined geometrically, and three concrete gaps remain open (two of the
original five have since been closed), each named with the infrastructure it would require.
