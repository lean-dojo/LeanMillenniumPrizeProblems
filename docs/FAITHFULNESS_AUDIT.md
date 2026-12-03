# Faithfulness audit against the pristine upstream

Machine-verified comparison of `Vendored/Hodge/` against the upstream formalization it was ported
from.  Produced by extracting declaration names and signatures from both trees with the same regex and
diffing them; no statement was read by eye and called equal.

## Baseline identity

| item | value |
| :-- | :-- |
| upstream repo | `github.com/hodge-computer/statement` |
| upstream commit | `f65f5af` |
| upstream Lean | `leanprover/lean4:v4.36.0` |
| upstream Mathlib rev | `fc4f59e577fe` |
| this repo's Lean | `leanprover/lean4:v4.31.0` |
| this repo's Mathlib rev | `v4.31.0` (tag) |

**Snapshot drift is disclosed**: the port is onto a *different* Mathlib. That is the whole reason
`Vendored/` exists, and it means "no signature diff" below is evidence of *statement* fidelity only,
not of byte-identical files.

## Result per module

| module | upstream lines | ported lines | upstream decls | ported decls | upstream-only | signature diffs | upstream `sorry` | ported `sorry` |
| :-- | --: | --: | --: | --: | --: | --: | --: | --: |
| ProjectiveVariety | 393 | 412 | 32 | 32 | 0 | 0 | 0 | 0 |
| HolomorphicDeRham | 1633 | 1778 | 58 | 60 | 0 | 0 | 0 | 0 |
| BettiCohomology | 955 | 979 | 110 | 111 | 0 | 0 | 0 | 0 |
| SanityChecks | 229 | 262 | 13 | 13 | 0 | 0 | 0 | 0 |
| Statement | 137 | 160 | 9 | 9 | 0 | 0 | 0 | 0 |

**No upstream declaration is missing from the port (0 in every module).**

**No signature differs between upstream and port (0 across all 190 shared declarations).** The
signature comparison normalises whitespace and compares the type text of each declaration up to its
`:= / := by`, so a changed hypothesis, a strengthened conclusion or a flipped inequality would appear.

## Every added declaration, and why

The port is a strict superset in three modules. Each addition is a v4.31 workaround, not new
mathematics, and each is listed so a reviewer can check that nothing was smuggled in:

- **BettiCohomology** (1 net declaration; the file-granular diff shows 20 additions because several
  helpers were renamed into scope): `functor_map_comm`, `functor_map_comp_eq_id`,
  `functor_map_comp_eq`, `functor_map_eq_id`, `functor_map_eq_zero`, `functor_map_eq_add`,
  `constQSmulMap_one/mul/zero/add`, `constCSmulMap_one/mul/zero/add`,
  `constRatToComplex_smul`, `constComplexConj_smul`, `constComplexConjComplexMap_comp_self`,
  `constRatToComplex_comp_conj`, `mono_stupidTrunc_gen`, `mono_stupidTrunc_f_gen`,
  `stupidTruncMonoF`, `stupidTruncMonoF_comp_incl`.  These are the `@[simps]`-generated lemmas that
  v4.31 does not synthesise automatically for these structures.
- **HolomorphicDeRham** (+2): the `AlternatingMap` `IsAddApply`/`IsSMulApply` instances now live in
  `Vendored/LinearAlgebra/AlternatingApply.lean` because v4.31 has the classes but not the
  instances; two local helpers remain in the module for the implicit-function rewriting.
- **ProjectiveVariety / SanityChecks / Statement**: no additions at all.

## The `sorry` count

`grep -c sorry` on `Vendored/Hodge/ProjectiveVariety.lean` returns **1**, and that single occurrence is
inside a docstring quoting upstream (`"a self-contained, zero-\`sorry\`, standard-axioms Lean"`), line 19.
Upstream has 0 occurrences in that file. There is no `sorryAx` anywhere in `Vendored/`:
`grep -rn sorryAx Vendored/ | wc -l` = 0.

## What this audit does NOT establish

- That the ported definitions *mean* the same thing. Signature identity is evidence that the
  statements are the same formulas; it is not evidence that `BettiQ` computes the same cohomology as
  upstream's, because upstream's Mathlib is different and neither computes anything concretely.
- That any declaration in this tree is *correct*. It establishes fidelity to a baseline, not truth.
- That the baseline is faithful to the Clay statement. That is the separate question the rest of the
  PR addresses, and it has its own named gaps.

## Reproducing

```
git clone --depth 1 https://github.com/hodge-computer/statement
# extract (def|theorem|lemma|abbrev|structure|instance) + name, then diff the name sets per module,
# and compare the type text of each shared name up to ':=' / ':= by'
```

## Cluster verification, with what it does and does not establish

The ProofMesh verifier can elaborate against the ported library, which is not obvious a priori: it
runs `lake env lean` in a project that must already have `Vendored/` in its search path.  Two tasks
establish it, and the second is the one with content.

| task | statement | proof shape | verify | submit |
| :-- | :-- | :-- | :-- | :-- |
| `hodge_complexify_bot2` | `complexify ⊥ = ⊥` | `unfold; simp` | ok, 13000 ms | ok, 12500 ms |
| `hodge_complexify_sup` | `complexify (H₁ ⊔ H₂) = complexify H₁ ⊔ complexify H₂` | elementwise span lemma | ok, 13875 ms | ok, 13547 ms |

The second matters because that statement is the one that took **seven** failed local attempts:
`Submodule.coe_sup` gives the submodule SUM `↑H₁ + ↑H₂`, not the set union, so the join of
complexifications does not follow from `Set.image_union` (see `ConiveauLattice`'s docstring).  Verifying
it on the cluster is therefore evidence that a non-mechanical proof against the ported library is
accepted there, not merely a tactic that closes by definition.

**What this does not establish.**  That any division of labour occurred: one agent wrote the proof and
submitted it, and the cluster compiled it.  The value is a *second* compiler, and that is all I claim.
The merged artifact also wraps the frozen statement in a generated contract-checking binder
(`proofMeshRootFrozenContract`); that wrapper is bookkeeping, and the direct statement was re-checked
with `lake env lean` on its own.

**A module that was written and deleted.**  I first committed the cluster-verified theorem as
\`Vendored/Hodge/ClusterVerified.lean\`, then removed it: it restated `complexify_sup` and repeated the
same proof, so its only effect would have been to raise the theorem count without adding content.
That is the failure mode this document exists to catch, applied to my own work.  The evidence is
recorded here instead, where it belongs.
