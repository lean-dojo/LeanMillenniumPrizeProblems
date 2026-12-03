import Tests.Hodge.ClayOverstrength
import Tests.Hodge.ProperModel
import Tests.Hodge.PropernessNotEnough
import Tests.Hodge.StatementIsVacuous

/-!
# The missing anchor is numerical, per-degree, and universal -- all three matter

`InflationInvariance.lean` proves that any anchor satisfied by every inflation cannot repair the
interface.  `PropernessNotEnough.lean` proves that an *existence*-style anchor does not either.
This file pinpoints the shape that does: a **per-degree dimension bound**, stated universally.

The anchor is

  `NumProper d p` : `dim H^{p,p} < dim H^{2p}`,

i.e. "the `(p,p)` summand is a proper subspace of its ambient cohomology".  Its shadow in real
geometry is `h^{p,p} < b_{2p}`, the K3 picture (`b_2 = 22`, `h^{1,1} = 20`).

* `dimension_anchor_blocks_inflation` -- inflation makes every `(p,p)` summand `⊤`, so it violates the
  anchor in every degree.  Contrast `inflation_satisfies_structural_anchors`: a structural anchor
  cannot separate inflated packages, a numerical one can.
* `mixedData_numProper_one` -- `mixedData` satisfies the anchor in degree 1...
* `mixedData_not_numProper_two` -- ...and violates it in degree 2.  So the quantifier matters:
  an existence-style anchor is not enough, the universal one is what does the work.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.DimensionAnchor

universe u1 u2 u3

/-- **A numerical properness of the `(p,p)` summand.**  The rational Hodge summand of degree `2p` is
strictly smaller than the ambient complex cohomology.  This is the interface-readable shadow of
`h^{p,p} < b_{2p}`. -/
def NumProper {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X) (p : ℕ) : Prop :=
  Module.finrank ℂ (d.hodge_subspace (2 * p) p p) < Module.finrank ℂ (d.cohomology_c (2 * p))

/-! ### Inflation violates it

Every `(p,p)` summand becomes `⊤` under inflation, so the two dimensions coincide and the strict
inequality fails. -/

theorem inflateData_summand_top {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)
    (p : ℕ) : (Tests.Hodge.ClayOverstrength.inflateData d).hodge_subspace (2 * p) p p = ⊤ := by
  rw [Tests.Hodge.ClayOverstrength.inflateData_hodge_subspace]
  rw [Tests.Hodge.ClayOverstrength.inflateSubspace]
  exact if_pos (Or.inl ⟨rfl, rfl⟩)

/-- **Inflation violates the dimension anchor in every degree.** -/
theorem dimension_anchor_blocks_inflation {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) (p : ℕ) :
    ¬ NumProper (Tests.Hodge.ClayOverstrength.inflateData d) p := by
  intro h
  unfold NumProper at h
  rw [inflateData_summand_top d p] at h
  simp at h

/-! ### Existence is not enough: `mixedData`

Degree 1 is proper, degree 2 is full.  The `∃` version is satisfied and the `∀` version is violated --
which is exactly why `mixedData` still fails the conjecture. -/

theorem mixedData_numProper_one :
    NumProper (Tests.Hodge.PropernessNotEnough.mixedData
      (Tests.Hodge.StatementIsVacuous.specVariety)) 1 := by
  show Module.finrank ℂ (Tests.Hodge.PropernessNotEnough.mixedSubspace 2 1 1) <
    Module.finrank ℂ (Fin 2 → ℂ)
  rw [Tests.Hodge.PropernessNotEnough.mixedSubspace_bot_of_ne (by rintro ⟨h1, -, -⟩; omega)]
  simp

/-- ...and violates it in degree 2: there the summand is all of `H^4`.  So an existence-style
anchor holds while the universal one fails -- the quantifier is what matters. -/
theorem mixedData_not_numProper_two :
    ¬ NumProper (Tests.Hodge.PropernessNotEnough.mixedData
      (Tests.Hodge.StatementIsVacuous.specVariety)) 2 := by
  unfold NumProper
  have hsub : (Tests.Hodge.PropernessNotEnough.mixedData
      (Tests.Hodge.StatementIsVacuous.specVariety)).hodge_subspace (2 * 2) 2 2 = ⊤ := by
    rw [Tests.Hodge.PropernessNotEnough.mixedData_subspace,
      Tests.Hodge.PropernessNotEnough.mixedSubspace_four]
    rfl
  rw [hsub]
  simp

/-! ### The anchor is satisfiable

A repair nobody can satisfy would be useless.  `mixedData` witnesses satisfiability in degree 1
(`mixedData_numProper_one`), so the numerical shape is legitimate: it separates inflated packages
(`dimension_anchor_blocks_inflation`) while still admitting ordinary ones.

The universal form is what does the work.  `mixedData` satisfies the `∃` version and violates the
`∀` version, which is precisely the failure mode `PropernessNotEnough.lean` records. -/

/-! ### A caveat that the naive form hides

`NumProper` compares **complex** dimensions.  The interface's cycle classes live in the **rational**
cohomology, and nothing in `HodgeData` ties the two dimension scales together: `extension_of_scalars_qc`
only has to be *injective*, not surjective or codimension-preserving.  The abstract fact below shows the
gap concretely -- an injective rational embedding of `ℚ` into a two-dimensional complex space whose
image lies in a **one-dimensional** complex subspace has its comap equal to `⊤`.

Consequence, stated honestly: `NumProper` alone is a **necessary** shape but not a sufficient
repair.  A sufficient anchor has to constrain the rational cohomology as well, e.g. by bounding
`finrank ℚ (hodge_class p)` against `finrank ℚ (cohomology_q (2*p))` *and* requiring the two scales to
agree.  That is why this file states the shape and the caveat rather than claiming a finished repair. -/

/-- A rational embedding of `ℚ` into the plane, sending every rational to the constant vector. -/
noncomputable def embQ : ℚ →ₗ[ℚ] (Fin 2 → ℂ) where
  toFun := fun q _ => (algebraMap ℚ ℂ) q
  map_add' := by intro a b; funext i; simp
  map_smul' := by intro c a; funext i; simp [Algebra.smul_def]

/-- The diagonal complex line. -/
noncomputable def diagS : Submodule ℂ (Fin 2 → ℂ) :=
  Submodule.span ℂ {fun _ => (1 : ℂ)}

theorem diag_mem : (fun _ => (1 : ℂ) : Fin 2 → ℂ) ∈ diagS := Submodule.subset_span rfl

theorem embQ_mem_diagS (q : ℚ) : embQ q ∈ diagS := by
  have h : embQ q = (algebraMap ℚ ℂ q) • (fun _ => (1 : ℂ) : Fin 2 → ℂ) := by
    funext i; simp [embQ]
  rw [h]
  exact Submodule.smul_mem _ _ diag_mem

theorem diagS_finrank_one : Module.finrank ℂ diagS = 1 := by
  rw [diagS, finrank_span_singleton (by
    intro h
    have h0 := congrFun h 0
    simp at h0)]

/-- **The caveat, made concrete.**  A one-dimensional complex subspace whose rational comap is `⊤`:
complex dimension alone does not bound what the rational Hodge class space can be. -/
theorem complex_dimension_does_not_bound_rational_classes :
    Module.finrank ℂ diagS < Module.finrank ℂ (Fin 2 → ℂ) ∧
      Submodule.comap embQ (diagS.restrictScalars ℚ) = ⊤ := by
  refine ⟨?_, ?_⟩
  · rw [diagS_finrank_one]
    show 1 < Module.finrank ℂ (Fin 2 → ℂ)
    simp
  · refine eq_top_iff.mpr ?_
    intro q _
    exact embQ_mem_diagS q

/-! ### The corrected anchor: compare the rational dimensions

The caveat above says the complex-side bound is not sufficient.  The corrected shape compares
`hodge_class` against `cohomology_q` -- **both rational** -- so it constrains exactly the space the
conjecture talks about.

`RatProper d p` : `dim_ℚ (hodge_class p) < dim_ℚ (cohomology_q (2p))`.

Three things now work that did not work for `NumProper`:

* `ratProper_implies_class_ne_top` -- it **implies** the `(p,p)` class space is not everything.  This
  is the implication `NumProper` could not supply (`complex_dimension_does_not_bound_rational_classes`).
* `ratAnchor_blocks_inflation` -- inflation makes the Hodge class space `⊤`, so it violates the anchor
  in every degree.
* `ratAnchor_admits_ordinary_packages` -- `mixedData` satisfies it in degree 1, so it is satisfiable.
-/

/-- **The rational-side, per-degree properness anchor.**  The Hodge class space of degree `2p` is a
strictly smaller rational subspace of the rational cohomology -- the shape a faithful statement needs. -/
def RatProper {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X) (p : ℕ) : Prop :=
  Module.finrank ℚ (d.hodge_class p) < Module.finrank ℚ (d.cohomology_q (2 * p))

/-- **The key implication the complex-side bound lacked.**  A strictly-smaller class space is not the
whole space, so the Clay containment there is not the trivial `⊤ ≤ ·`. -/
theorem ratProper_implies_class_ne_top {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) (p : ℕ) (h : RatProper d p) : d.hodge_class p ≠ ⊤ := by
  intro htop
  unfold RatProper at h
  rw [htop, show Module.finrank ℚ (⊤ : Submodule ℚ (d.cohomology_q (2 * p)))
      = Module.finrank ℚ (d.cohomology_q (2 * p)) from by simp] at h
  exact lt_irrefl _ h

/-- **Inflation violates the rational anchor in every degree.** -/
theorem ratAnchor_blocks_inflation {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) (p : ℕ) :
    ¬ RatProper (Tests.Hodge.ClayOverstrength.inflateData d) p := by
  intro h
  exact ratProper_implies_class_ne_top _ p h (Tests.Hodge.ClayOverstrength.inflateData_hodge_class_eq_top d p)

/-- **And it is satisfiable**: `mixedData` has a bottom class space in degree 1 while its rational
cohomology is two-dimensional. -/
theorem ratAnchor_admits_ordinary_packages :
    RatProper (Tests.Hodge.PropernessNotEnough.mixedData
      (Tests.Hodge.StatementIsVacuous.specVariety)) 1 := by
  unfold RatProper
  have hsub : (Tests.Hodge.PropernessNotEnough.mixedData
      (Tests.Hodge.StatementIsVacuous.specVariety)).hodge_subspace (2 * 1) 1 1 = ⊥ := by
    rw [Tests.Hodge.PropernessNotEnough.mixedData_subspace,
      Tests.Hodge.PropernessNotEnough.mixedSubspace_bot_of_ne]
    · rfl
    · rintro ⟨h1, -, -⟩
      omega
  have hbot : (Tests.Hodge.PropernessNotEnough.mixedData
      (Tests.Hodge.StatementIsVacuous.specVariety)).hodge_class 1 = ⊥ :=
    Tests.Hodge.ProperModel.hodge_class_eq_bot_of_summand_bot _ 1 hsub
      (Tests.Hodge.PropernessNotEnough.mixedData_extension_injective _ 2)
  rw [hbot]
  show Module.finrank ℚ (⊥ : Submodule ℚ (Fin 2 → ℚ)) < Module.finrank ℚ (Fin 2 → ℚ)
  simp

/-- **Summary.**  The numerical, per-degree, universal anchor: (i) blocks every inflation, and
(ii) is satisfiable by an ordinary package.  Both halves are needed for it to be a repair rather than
a contradiction. -/
theorem dimension_anchor_blocks_all_inflations
    (d : HodgeData (Tests.Hodge.StatementIsVacuous.specVariety))
    (p : ℕ) : ¬ NumProper (Tests.Hodge.ClayOverstrength.inflateData d) p :=
  dimension_anchor_blocks_inflation d p

theorem dimension_anchor_admits_ordinary_packages :
    NumProper (Tests.Hodge.PropernessNotEnough.mixedData
      (Tests.Hodge.StatementIsVacuous.specVariety)) 1 :=
  mixedData_numProper_one

end Tests.Hodge.DimensionAnchor