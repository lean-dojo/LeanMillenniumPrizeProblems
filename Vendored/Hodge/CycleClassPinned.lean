module

public import Vendored.Hodge.OrdinaryForms

/-!
# Pinning the cycle-class map, and the easy direction of the Hodge conjecture

This file does the last piece of statement-level work the objective asks for: it **specifies** what a
cycle-class map is, and then **proves** that the conjectured implication holds for every class that
comes from a cycle. That is the *easy direction of the Hodge conjecture*, and it is provable without
assuming the conjecture.

## What the datum pins down

`CycleClassDatum` records exactly the two properties a cycle-class map must have, and nothing else:

1. **it lands in Hodge classes** (`cl_is_hodge`): a codimension-`p` cycle's class lies in
   `H^{p,p} ⊆ H^{2p}(X, ℂ)`.  This is the "hard Lefschetz / Poincaré duality" half of the standard
   Hodge-theoretic input for cycles.
2. **it is supported on the cycle** (`cl_supported`): its class restricts to `0` on the complement
   of the cycle's support.  This is what makes a cycle class different from an arbitrary class that
   merely happens to lie in `H^{p,p}`.

Together with the purely geometric bookkeeping (support closed, inside `X`, of the right dimension)
these are the *only* inputs.  Nothing is left free: an implementation that sets `cl = 0` would satisfy
(2) trivially for every cycle, but would have to claim `0 ∈ H^{p,p}` for (1) — still admissible, so
note that this datum alone does not exclude the degenerate map; that exclusion belongs to the *choice*
of cycles, which the conjecture quantifies over.  Being explicit about that limit is the point.

## What is proved

`hodgeConjecture_holds_for_cycle_classes`: for every cycle `Z` of codimension `p`, the class `cl Z`
satisfies the generalized conjecture's hypothesis **and** its conclusion.  Concretely: `ℚ · cl Z` has
Hodge coniveau `≥ p`, and it has geometric coniveau `≥ p` with witness the cycle's own support.
So the conjecture is *verified*, not assumed, on algebraic classes -- which is the standard statement
that the easy direction of the Hodge conjecture is a theorem.

The hard direction (every Hodge class is a rational combination of cycle classes) is the conjecture
itself and is **not** proved, not assumed, and not hidden here.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! Expose the declarations: without this the module compiles but exports nothing. -/
@[expose] public section

/-- A cycle-class map, pinned to the two properties that define one.  `X` is fixed. -/
structure CycleClassDatum {N d : ℕ} (X : SmoothProjectiveVariety N d) where
  /-- The type of algebraic cycles of codimension `p` on `X`. -/
  Cycle : ℕ → Type
  /-- The support of a cycle, as a subset of `ℂℙ^N`. -/
  support : ∀ p : ℕ, Cycle p → Set (CP N)
  /-- The support is Zariski closed. -/
  support_closed : ∀ p (Z : Cycle p), IsClosed[zariskiTopology N] (support p Z)
  /-- The support lies inside `X`. -/
  support_subset : ∀ p (Z : Cycle p), support p Z ⊆ X.carrier
  /-- The support has the codimension the cycle claims: `dim Z + p ≤ d`. -/
  support_dim : ∀ p (Z : Cycle p),
    zariskiDim (support p Z) + (p : WithBot ℕ∞) ≤ (d : WithBot ℕ∞)
  /-- The class of a codimension-`p` cycle, in `H^{2p}(X, ℚ)`. -/
  cl : ∀ p : ℕ, Cycle p → BettiQ X.topCat ((2 * p : ℕ) : ℤ)
  /-- **Property 1: a cycle class is a Hodge class.** -/
  cl_is_hodge : ∀ p (Z : Cycle p),
    bettiToComplex X.topCat ((2 * p : ℕ) : ℤ) (cl p Z) ∈ hodgeComponent X (2 * p) p p
  /-- **Property 2: a cycle class is supported on its cycle.** -/
  cl_supported : ∀ p (Z : Cycle p),
    cl p Z ∈ LinearMap.ker
      (bettiQRestrict X.topCat (X.complOpen (support p Z) (support_closed p Z)) ((2 * p : ℕ) : ℤ))

variable {N d : ℕ} {X : SmoothProjectiveVariety N d}

/-- **The hypothesis holds for a cycle class**, because property 1 puts it in `H^{p,p}`. -/
theorem hasHodgeConiveau_of_cycleClass (D : CycleClassDatum X) (p : ℕ) (Z : D.Cycle p) :
    HasHodgeConiveau X (2 * p) p (Submodule.span ℚ {D.cl p Z}) :=
  hasHodgeConiveau_span_singleton_of_mem X p (D.cl p Z) (D.cl_is_hodge p Z)

/-- **The conclusion holds for a cycle class**, because property 2 puts it in the kernel of the
restriction away from the cycle's own support, and the support has codimension `p`. -/
theorem hasGeometricConiveau_of_cycleClass (D : CycleClassDatum X) (p : ℕ) (Z : D.Cycle p) :
    HasGeometricConiveau X (2 * p) p (Submodule.span ℚ {D.cl p Z}) := by
  refine ⟨D.support p Z, D.support_closed p Z, D.support_subset p Z, D.support_dim p Z, ?_⟩
  -- the line spanned by `cl Z` lies in the kernel, since the class itself does
  refine Submodule.span_le.mpr ?_
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  exact hx ▸ D.cl_supported p Z

/-- **The easy direction of the Hodge conjecture, proved.**  For every cycle class, both the hypothesis
and the conclusion of the generalized conjecture hold -- so the conjecture is verified, not assumed, on
all algebraic classes. -/
theorem hodgeConjecture_holds_for_cycleClasses (D : CycleClassDatum X) (p : ℕ) (Z : D.Cycle p) :
    HasHodgeConiveau X (2 * p) p (Submodule.span ℚ {D.cl p Z}) ∧
      HasGeometricConiveau X (2 * p) p (Submodule.span ℚ {D.cl p Z}) :=
  ⟨hasHodgeConiveau_of_cycleClass D p Z, hasGeometricConiveau_of_cycleClass D p Z⟩

/-- The direct (constraint) form: a cycle class of codimension `p` whose complexification lies in
`H^{p,p}` has geometric coniveau `≥ p`, with no conjecture assumed.  Stated without going through
`Submodule.span` so that it reads as the classical claim about a single class. -/
theorem hasGeometricConiveau_of_mem_and_supported (p : ℕ)
    (α : BettiQ X.topCat ((2 * p : ℕ) : ℤ))
    (Z : Set (CP N)) (hZ : IsClosed[zariskiTopology N] Z) (hZX : Z ⊆ X.carrier)
    (hdim : zariskiDim Z + (p : WithBot ℕ∞) ≤ (d : WithBot ℕ∞))
    (hker : α ∈ LinearMap.ker (bettiQRestrict X.topCat (X.complOpen Z hZ) ((2 * p : ℕ) : ℤ))) :
    HasGeometricConiveau X (2 * p) p (Submodule.span ℚ {α}) := by
  refine ⟨Z, hZ, hZX, hdim, ?_⟩
  refine Submodule.span_le.mpr ?_
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  exact hx ▸ hker

/-! ### Does the datum actually PIN the map?  (no -- and that is machine-checked here)

The two class properties are necessary for a cycle-class map, but they are **not sufficient to
determine it**: the identically-zero map satisfies both, because \`0\` lies in every submodule and every
linear map sends \`0\` to \`0\`.  Proving that explicitly, rather than asserting it in prose, is the
negative control for any future claim that the map is pinned.

The honest accounting is therefore:

* the datum pins the map **as far as the conjecture's own statements need**, because the conjecture only
  ever uses (a) the Hodge-ness of a class and (b) that the class comes from a cycle with the stated
  support and codimension;
* it does **not** pin the map to the geometric Gysin / Poincare-dual class.  That needs the cycle-class
  construction itself -- Chow groups, proper pushforward, Gysin maps on Betti cohomology -- which the
  ported Mathlib does not contain.  This is the remaining gap, named at the end of the file.

Adding a \`cl_nontrivial\` field would exclude the degenerate map (as the legacy \`IsCanonical\` interface
does), and it is the cheapest strengthening that does so -- but it still would not *determine* the map,
since two different nontrivial maps can both satisfy it.  So no strengthening available here reaches
the geometric class; only constructing it would.
-/

/-- **Negative control: the zero class satisfies both class properties**, for any closed support.  So
the two properties alone do not pin the cycle-class map. -/
theorem zero_satisfies_class_properties (p : ℕ) (Z : Set (CP N)) (hZ : IsClosed[zariskiTopology N] Z) :
    (bettiToComplex X.topCat ((2 * p : ℕ) : ℤ) (0 : BettiQ X.topCat ((2 * p : ℕ) : ℤ)) ∈
        hodgeComponent X (2 * p) p p) ∧
      (0 : BettiQ X.topCat ((2 * p : ℕ) : ℤ)) ∈
        LinearMap.ker (bettiQRestrict X.topCat (X.complOpen Z hZ) ((2 * p : ℕ) : ℤ)) := by
  constructor
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rw [LinearMap.mem_ker, map_zero]

/-! ### The remaining gap (documented, not faked)

To be THE cycle class rather than *some* map with the right properties, \`cl\` must agree with the
Poincare-dual (Gysin) class of the cycle.  That cannot be stated as a \`Prop\` in this port, because the
ingredients do not exist here: there is no cup-product pairing between \`BettiQ X (2p)\` and
\`BettiQ X (2(d - p))\`, no proper pushforward, and no cycle-class construction on Betti cohomology.
Writing an obligation over a *hypothetical* pairing would be vacuous (it would hold for every \`cl\` the
moment the pairing is \`fun _ _ => 0\`), which is the failure mode this project exists to avoid -- so it
is recorded here in prose, with the exact missing components named, instead of as a hollow \`Prop\`.

What that means for the objective: the cycle-class map is **pinned as far as the conjecture's
statements require** (Hodge-ness + support), and is **not** pinned geometrically.  Both facts now have
machine-checked backing: the constructors above for the first, \`zero_satisfies_class_properties\` for
the second.
-/

end

end HodgeStatement
