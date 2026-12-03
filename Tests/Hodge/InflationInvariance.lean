import Tests.Hodge.ClayOverstrength

/-!
# Which extra anchors can possibly repair the interface -- and which provably cannot

`ClayOverstrength.lean` shows the anchored `ClayHodge` is a full-span demand, hence false for a
faithful Hodge theory.  This file answers the design question: what kind of extra anchor would fix
that?

The answer is sharp.  The inflated package `inflateData d` satisfies, **from scratch and for every
input `d`**, all three structural anchors the interface already uses -- coherence, the spanning
condition, and pairwise disjointness -- while having `hodge_class p = ⊤` in every degree.  Hence:

* any extra anchor that is satisfied by `inflateData d` for every `d` (as all three structural ones
  are) **cannot** repair the statement -- the metatheorem
  `inflation_admissible_anchor_cannot_repair` says so;
* any anchor that *does* repair it must **fail at the inflated package** for every input, i.e. it
  must be a size/numerical condition on `H^{p,p}` rather than a structural one
  (`repairing_anchor_fails_at_inflation`).

Note also the diagonal's special role: a symmetry condition `H^{p,q} = H^{q,p}` -- the natural mirror
condition from complex conjugation -- is *literally true on the diagonal* `p = q`, so it is vacuous
exactly where the obstruction lives.  That is why the three repairs so far all aimed away from it.

So the repair cannot be another incidence of the same shape as the three already applied.  It needs
`dim H^{p,p} = h^{p,p}`, which requires a genuine Hodge decomposition -- absent from Mathlib 4.31.0.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.InflationInvariance

universe u1 u2 u3

/-- **The structural anchors are erased by inflation.**  For every data package, the inflated
replacement satisfies coherence, spans every degree, and has pairwise-disjoint summands -- at once. -/
theorem inflation_satisfies_structural_anchors {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) :
    HodgeDataCoherence (ClayOverstrength.inflateData d) ∧
    (∀ n : ℕ, (⨆ p : ℕ, ⨆ q : ℕ, ⨆ (_h : p + q = n),
      (ClayOverstrength.inflateData d).hodge_subspace n p q) = ⊤) ∧
    (∀ (n p q p' q' : ℕ), p + q = n → p' + q' = n → (p, q) ≠ (p', q') →
      (ClayOverstrength.inflateData d).hodge_subspace n p q ⊓
        (ClayOverstrength.inflateData d).hodge_subspace n p' q' = ⊥) ∧
    (∀ p : ℕ, (ClayOverstrength.inflateData d).hodge_class p = ⊤) :=
  ⟨ClayOverstrength.inflateData_coherent d,
    ClayOverstrength.inflateData_decomposition_spans d,
    ClayOverstrength.inflateData_summands_disjoint d,
    ClayOverstrength.inflateData_hodge_class_eq_top d⟩

/-- **A repair of the same structural shape is impossible.**  If an extra anchor `P` holds at the
inflated package for every input -- exactly what the three structural anchors do -- then it cannot
remove the over-strength: there is always a package satisfying `P` whose Hodge class space is the
whole group in every degree. -/
theorem inflation_admissible_anchor_cannot_repair
    (P : ∀ {X : SmoothProjectiveVariety ℂ}, HodgeData.{u1, u2, u3} X → Prop)
    (hP : ∀ {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X),
      P (ClayOverstrength.inflateData d)) :
    ∀ {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X) (p : ℕ),
      P (ClayOverstrength.inflateData d) ∧
        (ClayOverstrength.inflateData d).hodge_class p = ⊤ :=
  fun d p => ⟨hP d, ClayOverstrength.inflateData_hodge_class_eq_top d p⟩

/-- **A genuine repair must see the size.**  Any anchor strong enough to rule out a full Hodge class
space must fail at every inflated package.  So the added condition has to be numerical, not
structural. -/
theorem repairing_anchor_fails_at_inflation
    (P : ∀ {X : SmoothProjectiveVariety ℂ}, HodgeData.{u1, u2, u3} X → Prop)
    (hfix : ∀ {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X) (p : ℕ),
      P d → d.hodge_class p ≠ ⊤) :
    ∀ {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X),
      ¬ P (ClayOverstrength.inflateData d) := by
  intro X d hP
  exact (hfix (ClayOverstrength.inflateData d) 0 hP)
    (ClayOverstrength.inflateData_hodge_class_eq_top d 0)

/-- The three structural anchors are instances of the admissible-but-useless kind: each is
satisfied by the inflated package regardless of the input.  This is why no combination of them
removed the obstruction. -/
theorem structural_anchors_are_admissible :
    (∀ {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X),
      HodgeDataCoherence (ClayOverstrength.inflateData d)) ∧
    (∀ {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X) (n : ℕ),
      (⨆ p : ℕ, ⨆ q : ℕ, ⨆ (_h : p + q = n),
        (ClayOverstrength.inflateData d).hodge_subspace n p q) = ⊤) ∧
    (∀ {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X) (n p q p' q' : ℕ),
      p + q = n → p' + q' = n → (p, q) ≠ (p', q') →
        (ClayOverstrength.inflateData d).hodge_subspace n p q ⊓
          (ClayOverstrength.inflateData d).hodge_subspace n p' q' = ⊥) :=
  ⟨fun d => ClayOverstrength.inflateData_coherent d,
    fun d n => ClayOverstrength.inflateData_decomposition_spans d n,
    fun d n p q p' q' hpq hpq' hne =>
      ClayOverstrength.inflateData_summands_disjoint d n p q p' q' hpq hpq' hne⟩

/-! ### A candidate repair that provably defeats the mechanism

`inflation_admissible_anchor_cannot_repair` says structural anchors cannot help.  Here is the
opposite side: a *numerical* candidate that does.  Require that some positive degree has a proper
Hodge class space,

`∃ X p, 1 ≤ p ∧ hodge_class p ≠ ⊤`,

which is the formal shadow of "some rational class is transcendental".  Geometrically true (K3:
`b₂ = 22`, Picard rank 20), and degree-restricted to `p ≥ 1` so it cannot clash with the degree-zero
anchors.

The key point is that **every** inflated realization violates it: inflation makes `hodge_class p`
equal `⊤` in every degree, so the `∃X p` witness can never be found.  Hence adding this anchor
removes the very witnesses `clayHodge_forces_full_span` runs on, and the over-strength argument
stops.  Whether the anchor is *jointly satisfiable* with the others is a separate question this file
does not settle.
-/

/-- The properness candidate, as a predicate on realizations. -/
def HasProperHodgeClass (R : HodgeTheoryRealization.{u1, u2, u3}) : Prop :=
  ∃ (X : SmoothProjectiveVariety ℂ) (p : ℕ), 1 ≤ p ∧
    (R.assignment.data X).hodge_class p ≠ ⊤

/-- **Inflation destroys properness.**  In every degree the inflated realization has the whole group
as its Hodge class space, so no positive-degree witness exists. -/
theorem inflateRealization_not_proper (R : HodgeTheoryRealization.{u1, u2, u3}) :
    ¬ HasProperHodgeClass (ClayOverstrength.inflateRealization R) := by
  rintro ⟨X, p, _hp, hne⟩
  exact hne (ClayOverstrength.inflateData_hodge_class_eq_top (R.assignment.data X) p)

/-- Consequently the over-strength theorem does not transfer once properness is an anchor: the
implication `canonical R → canonical (inflateRealization R)` fails. -/
theorem inflation_blocked_by_properness (R : HodgeTheoryRealization.{u1, u2, u3})
    (hproper : HasProperHodgeClass (ClayOverstrength.inflateRealization R)) : False :=
  inflateRealization_not_proper R hproper

end Tests.Hodge.InflationInvariance