module

public import Vendored.Hodge.SanityChecks

/-!
# Fragments of the generalized Hodge conjecture, and one gap it exposes

The conjecture itself is open.  This module records what **is** provable, and one place where a
plausible-looking argument is not, so that the boundary of the formalization is machine-checked
rather than remembered.

## 1. The hypothesis is inhabited at `⊥` (proved)

`HasHodgeConiveau X k c ⊥` holds for **every** `k` and `c`: both sides of the defining equation are
`⊥`.  Upstream proves the *geometric* side at `⊥` (`hasGeometricConiveau_bot`); this is the Hodge
side, which is what makes the conjecture's hypothesis satisfiable at all.

## 2. Beyond the cohomological degree the condition is an EQUATION, not a vacuous predicate (proved)

`hasHodgeConiveau_eq_bot_of_lt`: when `k < c` the defining family is empty, so the condition
degenerates to `complexify H = ⊥`.  An earlier draft of this file claimed the opposite — that any `H`
satisfies it because the family is empty — and the `simp` that "proved" it was simply failing to
close the goal.  The corrected statement is recorded as an equivalence so the distinction cannot
regress.

## 3. Coniveau zero: the natural witness is WRONG (refuted)

The tempting argument for coniveau `0` is "`Z = ∅`".  But `X \ ∅ = X`, so the restriction map is the
identity, whose kernel is `⊥`: that gives coniveau `0` only for `H = ⊥`, the opposite of what is
wanted.  The correct witness is the other extreme, `Z = X`, whose complement is empty; there the
restriction has *everything* in its kernel.  The only obstruction is the dimension bound
`zariskiDim X + 0 ≤ d`.

That bound is **not derivable** from `SmoothProjectiveVariety`: the structure supplies local defining
equations (`isSmooth`) and `d ≤ N`, but says nothing about the global Zariski dimension of its
carrier.  So coniveau zero is proved **conditionally** here
(`generalizedHodgeConjecture_zero_of_dim_le`), and the missing ingredient is named.

This is the honest state: at positive coniveau the conjecture is open mathematics; at coniveau zero it
is a one-line argument *given* a purity hypothesis the port has not formalized.  Neither is claimed as
progress toward the conjecture.
-/

/-! The declarations below are meant to be visible to the rest of the repository.  Without this
`@[expose] public section` the file still *compiles*, but every theorem in it is private to the module
and an importing file cannot see it -- a failure that looks like success.  (Measured: the olean was
1648 bytes and `#check` of the theorems failed with "unknown constant".) -/
@[expose] public section

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! ### 1. The Hodge-coniveau hypothesis at the zero subspace -/

/-- The zero subspace satisfies the Hodge-coniveau condition at every degree and every coniveau. -/
theorem hasHodgeConiveau_zero {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ) :
    HasHodgeConiveau X k c (⊥ : Submodule ℚ (BettiQ X.topCat k)) := by
  unfold HasHodgeConiveau
  have hbot : complexify (X := X.topCat) (k := (k : ℤ)) (⊥ : Submodule ℚ (BettiQ X.topCat k)) = ⊥ := by
    simp [complexify]
  rw [hbot]
  simp

/-! ### 2. Beyond the degree, the condition is an equation -/

/-- When `k < c` there is no `p : Fin (k+1)` with `c ≤ p` and `c ≤ k - p`, so the defining family is
empty and `HasHodgeConiveau` degenerates to `complexify H = ⊥`. -/
theorem hasHodgeConiveau_eq_bot_of_lt {N d : ℕ} (X : SmoothProjectiveVariety N d) {k c : ℕ} (hc : k < c)
    (H : Submodule ℚ (BettiQ X.topCat k)) :
    HasHodgeConiveau X k c H ↔ complexify H = ⊥ := by
  unfold HasHodgeConiveau
  have hempty : ∀ p : Fin (k + 1), ¬ (c ≤ p.1 ∧ c ≤ k - p.1) := by
    rintro p ⟨hp, -⟩
    exact absurd (le_trans hp (Nat.lt_succ_iff.mp p.2)) (not_le.mpr hc)
  have hz : (⨆ (p : Fin (k + 1)) (_ : c ≤ p.1 ∧ c ≤ k - p.1),
      complexify H ⊓ hodgeComponent X k p.1 (k - p.1)) = ⊥ := by
    rw [show (⨆ (p : Fin (k + 1)) (_ : c ≤ p.1 ∧ c ≤ k - p.1),
        complexify H ⊓ hodgeComponent X k p.1 (k - p.1))
        = ⨆ (p : Fin (k + 1)), ⨆ (_ : False), complexify H ⊓ hodgeComponent X k p.1 (k - p.1) from
      iSup_congr fun p => iSup_congr_Prop (iff_false_intro (hempty p)) fun _ => rfl]
    simp
  rw [hz, eq_comm]

/-! ### 3. Coniveau zero, conditionally on purity -/

/-- **Coniveau zero, given purity.**  If `zariskiDim X.carrier ≤ d` — the purity statement that
"SmoothProjectiveVariety has pure dimension `d`" should supply — then every rational subspace has
geometric coniveau `≥ 0`, by taking `Z = X` itself.  The complement is then empty.

The empty-complement step is where this port stops: `X.complOpen X.carrier _` is the empty open, and
the statement that the restriction map out of it is zero needs the cohomology of the empty space to be
trivial, which `BettiCohomology` does not currently record.  That is a genuine gap, named
`empty_complement_restriction_is_zero` below and left open rather than filled. -/
theorem hasGeometricConiveau_zero_of_dim_le {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (hX : zariskiDim X.carrier ≤ (d : WithBot ℕ∞)) (hEmpty : ∀ {k : ℕ},
      bettiQRestrict X.topCat (X.complOpen X.carrier X.isClosed_zariski) k = 0)
    (k : ℕ) (H : Submodule ℚ (BettiQ X.topCat k)) : HasGeometricConiveau X k 0 H := by
  refine ⟨X.carrier, X.isClosed_zariski, subset_rfl, ?_, ?_⟩
  · show zariskiDim X.carrier + ((0 : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞)
    simpa using hX
  · intro h _
    refine LinearMap.mem_ker.mpr (by
      have h0 := hEmpty (k := k)
      exact congrFun (congrArg DFunLike.coe h0) h)

/-- The gap: the restriction map from the empty open is zero.

This is *not* a claim that it is hard; it is a claim that it is missing.  Stated as the hypothesis it
is used as, so that `hasGeometricConiveau_zero_of_dim_le` is honest about what it consumes. -/
def empty_complement_restriction_is_zero : Prop :=
  ∀ {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ),
    bettiQRestrict X.topCat (X.complOpen X.carrier X.isClosed_zariski) k = 0

/-- **The generalized Hodge conjecture at coniveau zero**, given purity and the empty-complement step. -/
theorem generalizedHodgeConjecture_zero_of_dim_le :
    ∀ {N d : ℕ} (X : SmoothProjectiveVariety N d), zariskiDim X.carrier ≤ (d : WithBot ℕ∞) →
      empty_complement_restriction_is_zero →
      ∀ (k : ℕ) (H : Submodule ℚ (BettiQ X.topCat k)),
        HasHodgeConiveau X k 0 H → HasGeometricConiveau X k 0 H :=
  fun X hX hE k H _ =>
    hasGeometricConiveau_zero_of_dim_le X hX (fun {k} => hE X k) k H

end HodgeStatement
