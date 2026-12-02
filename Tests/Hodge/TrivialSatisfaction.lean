import Problems.Hodge.Millennium

/-!
# Where the Clay statement is automatically true

The Hodge conjecture is open, but the containment `hodge_class p ≤ algebraic_cohomology p` holds
*trivially* in two structural situations, independently of any deep geometry:

1. when `hodge_class p = ⊥` -- there is nothing to represent;
2. when `algebraic_cohomology p = ⊤` -- every class is already a cycle combination.

Recording these makes the boundary of the open problem explicit: the conjecture only bites in
degrees where the Hodge class space is nontrivial *and* the cycle span is proper.  The degree-zero
anchor from `Tests.Hodge.DegreeZeroProvable` is an instance of case 2.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.TrivialSatisfaction

universe u1 u2 u3

/-- **Case 1.**  A vanishing Hodge class space satisfies the Clay containment vacuously. -/
theorem clay_of_hodge_class_bot {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)
    (p : ℕ) (hbot : d.hodge_class p = ⊥) :
    d.hodge_class p ≤ d.algebraic_cohomology p := by
  rw [hbot]
  exact bot_le

/-- **Case 2.**  A full algebraic cohomology subspace satisfies the containment outright. -/
theorem clay_of_algebraic_top {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)
    (p : ℕ) (htop : d.algebraic_cohomology p = ⊤) :
    d.hodge_class p ≤ d.algebraic_cohomology p := by
  rw [htop]
  exact le_top

/-- Case 1 in the explicit cycle-combination wording the Clay PDF uses. -/
theorem cycleSpan_of_hodge_class_bot {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) (p : ℕ) (hbot : d.hodge_class p = ⊥) :
    ∀ x : d.cohomology_q (2 * p), x ∈ d.hodge_class p →
      ∃ coefficients : d.algebraic_cycle p →₀ ℚ, d.cycle_class_combination p coefficients = x := by
  intro x hx
  rw [hbot] at hx
  have hx0 : x = 0 := (Submodule.mem_bot ℚ).mp hx
  rw [hx0]
  exact ⟨0, LinearMap.map_zero _⟩

/-! ### The top-summand route needs injectivity

One might expect that a vanishing `H^{p,p}` summand makes `hodge_class p` vanish too, putting the
degree in case 1.  That is *not* automatic: `hodge_class p` is the preimage of the summand along
`extension_of_scalars_qc`, so it vanishes only if that map is injective.  Injectivity is one of the
`IsCanonical` anchors, not a property of arbitrary `HodgeData`, so the unconditional version of the
statement is false.
-/

/-- With injective complexification, a vanishing top summand puts the degree in case 1. -/
theorem clay_of_top_summand_bot {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)
    (p : ℕ) (hinj : Function.Injective (d.extension_of_scalars_qc (2 * p)))
    (hsub : d.hodge_subspace (2 * p) p p = ⊥) :
    d.hodge_class p ≤ d.algebraic_cohomology p := by
  have hclass : d.hodge_class p = ⊥ := by
    rw [HodgeData.hodge_class, hsub, Submodule.restrictScalars_bot, Submodule.comap_bot,
      (LinearMap.ker_eq_bot (f := (d.extension_of_scalars_qc (2 * p)))).mpr hinj]
  exact clay_of_hodge_class_bot d p hclass

/-! ### Case 3: a trivial cohomology group

A degree whose rational cohomology group is a subsingleton carries only the zero class, so the
containment holds for the same reason as case 1.  This covers the degrees above the dimension of a
variety, where `H^{2p}` vanishes. -/

/-- **Case 3.**  A trivial cohomology group satisfies the containment outright. -/
theorem clay_of_subsingleton {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)
    (p : ℕ) [Subsingleton (d.cohomology_q (2 * p))] :
    d.hodge_class p ≤ d.algebraic_cohomology p := by
  have hbot : d.hodge_class p = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    exact Submodule.mem_bot ℚ |>.mpr (Subsingleton.elim x 0)
  exact clay_of_hodge_class_bot d p hbot

end Tests.Hodge.TrivialSatisfaction