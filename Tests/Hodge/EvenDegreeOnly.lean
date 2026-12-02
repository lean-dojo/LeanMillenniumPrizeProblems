import Tests.Hodge.ClayOverstrength

/-!
# Why three repairs each missed the obstruction: ClayHodge never reads odd degrees,
# and the diagonal summand is a fixed point of every symmetric anchor

`ClayOverstrength.lean` shows that `ClayHodge` is equivalent to a full-span demand, refuted by any
canonical realization with a transcendental class.  This file explains structurally why successive
repairs -- excluding the zero cycle-class map, requiring a fundamental class, requiring summands to
be pairwise disjoint -- each failed to remove that obstruction.

Two facts do the work:

* `ClayStatement` only ever reads the subspaces `H^{p,p} ⊂ H^{2p}` and the cycle classes in degree
  `2p`.  Every odd degree is invisible, so an anchor phrased over all degrees cannot constrain the
  place where the obstruction lives.
* Conjugacy symmetry of Hodge numbers -- the natural next repair -- relates `H^{p,q}` to `H^{q,p}`,
  which for `p = q` collapses to a tautology.  The diagonal summand is a fixed point, so a mirror
  condition is vacuous exactly on the summand that matters.

Disjointness, the third repair, bounds how *many* summands of a degree may be nonzero; with a single
nonzero summand it is vacuous.  So all three repairs are, provably, aimed away from the diagonal.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.EvenDegreeOnly

universe u1 u2 u3

/-- Odd degrees are invisible to the per-degree containment: the containment at `p` reads
`H^{2p}` and `Z^p`, never `H^{2p+1}`. -/
theorem clay_pointwise_only_even (X : SmoothProjectiveVariety ℂ)
    (d : HodgeData.{u1, u2, u3} X) (p : ℕ) :
    d.hodge_class p =
      (Submodule.comap (d.extension_of_scalars_qc (2 * p))
        ((d.hodge_subspace (2 * p) p p).restrictScalars ℚ)) := rfl

/-- Replacing every odd-degree Hodge summand by an arbitrary family; even degrees are untouched.
Coherence is preserved because an off-degree summand of an odd degree stays `⊥` (the replacement is
only allowed on degrees that actually carry the pair), and `cycle_class_is_pp` lives in degree `2p`,
which is even. -/
noncomputable def replaceOdd {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)
    (f : ∀ (n _p _q : ℕ), Submodule ℂ (d.cohomology_c n)) : HodgeData.{u1, u2, u3} X :=
  { d with
    hodge_subspace := fun n p q =>
      if n % 2 = 1 ∧ p + q = n then f n p q else d.hodge_subspace n p q
    cycle_class_is_pp := by
      intro p Z
      have h2 : (2 * p) % 2 = 0 := by
        exact Nat.dvd_iff_mod_eq_zero.mp ⟨p, by ring⟩
      have hnot : ¬ ((2 * p) % 2 = 1 ∧ p + p = 2 * p) := by
        rw [h2]
        omega
      rw [if_neg hnot]
      exact d.cycle_class_is_pp p Z }

theorem replaceOdd_even {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)
    (f : ∀ (n p q : ℕ), Submodule ℂ (d.cohomology_c n)) (p : ℕ) :
    (replaceOdd d f).hodge_subspace (2 * p) p p = d.hodge_subspace (2 * p) p p := by
  have h2 : (2 * p) % 2 = 0 := by
    exact Nat.dvd_iff_mod_eq_zero.mp ⟨p, by ring⟩
  have hnot : ¬ ((2 * p) % 2 = 1 ∧ p + p = 2 * p) := by
    rw [h2]
    omega
  exact if_neg hnot

/-- Replacing odd degrees does not touch the extension-of-scalars maps. -/
theorem replaceOdd_extension {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)
    (f : ∀ (n _p _q : ℕ), Submodule ℂ (d.cohomology_c n)) (n : ℕ) :
    (replaceOdd d f).extension_of_scalars_qc n = d.extension_of_scalars_qc n := rfl

/-- Replacing odd degrees also leaves the Hodge class space alone. -/
theorem replaceOdd_hodge_class {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)
    (f : ∀ (n _p _q : ℕ), Submodule ℂ (d.cohomology_c n)) (p : ℕ) :
    (replaceOdd d f).hodge_class p = d.hodge_class p := by
  unfold HodgeData.hodge_class
  rw [replaceOdd_extension d f (2 * p), replaceOdd_even d f p]
  rfl

/-- **Odd degrees do not matter.**  The Hodge conjecture is unchanged by any replacement of
odd-degree summands, however wild. -/
theorem replaceOdd_clay_iff {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)
    (f : ∀ (n _p _q : ℕ), Submodule ℂ (d.cohomology_c n)) :
    _root_.MillenniumHodge.HodgeConjecture X (replaceOdd d f) ↔
      _root_.MillenniumHodge.HodgeConjecture X d := by
  refine forall_congr' fun p => ?_
  show (replaceOdd d f).hodge_class p ≤ (replaceOdd d f).algebraic_cohomology p ↔
    d.hodge_class p ≤ d.algebraic_cohomology p
  rw [replaceOdd_hodge_class d f p]
  rfl

end Tests.Hodge.EvenDegreeOnly