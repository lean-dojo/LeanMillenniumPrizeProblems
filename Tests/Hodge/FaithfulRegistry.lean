import Problems.Registry
import Problems.Hodge.FaithfulStatement

/-!
# The faithful Hodge statement is registered, and is not the axiomatic one

`Problems/Registry.lean` now carries two Hodge entries:

* `hodge_conjecture` — the axiomatic interface `MillenniumHodge.ClayHodge`, constrained by the
  257 theorems in `Tests/Hodge/*.lean`;
* `hodge_conjecture_faithful` — `Problems.Hodge.clayHodgeFaithful`, i.e.
  `HodgeStatement.OrdinaryHodgeConjecture`.

The two are **not linked**: a proof of one says nothing about the other.  This file records that
separation as machine-checked facts rather than as prose, so that a future change which silently
merges them fails the build.

Note the counting method: `ClayProblem` carries a `Prop` field, so it has no `DecidableEq` and
`decide` cannot run on it directly.  Membership and distinctness are therefore checked through
`ClayProblem.short_name`, which is a `String`; the bridge from the short-name list to the entry list
is the `rfl` equality `registry_short_names` below.

Nothing here proves the Hodge conjecture.  What is checked is that the registered faithful statement
is a genuine proposition with no free data, that its non-vacuity witnesses are available, and that the
registry lists both entries with the counts it claims.
-/

namespace Tests.Hodge.FaithfulRegistry

open MillenniumProblems

/-! ### The registry lists both entries -/

/-- The registry's short names, computed definitionally.  This is the bridge that lets the
`String`-valued checks below speak about the `ClayProblem` entries. -/
theorem registry_short_names :
    (all_problems.map ClayProblem.short_name) =
      ["P vs NP", "Riemann", "Navier-Stokes", "Hodge", "Hodge (faithful)",
        "Birch-Swinnerton-Dyer", "Yang-Mills", "Poincare"] := rfl

theorem faithful_entry_is_registered :
    "Hodge (faithful)" ∈ all_problems.map ClayProblem.short_name := by
  rw [registry_short_names]
  decide

theorem axiomatic_entry_is_registered :
    "Hodge" ∈ all_problems.map ClayProblem.short_name := by
  rw [registry_short_names]
  decide

/-- The two Hodge entries are separate: their short names differ, and the short name is a field of
the structure, so the entries themselves differ. -/
theorem the_two_entries_have_different_short_names :
    hodge_conjecture_faithful.short_name ≠ hodge_conjecture.short_name := by
  rw [show hodge_conjecture_faithful.short_name = "Hodge (faithful)" from rfl,
      show hodge_conjecture.short_name = "Hodge" from rfl]
  decide

theorem the_two_entries_are_distinct :
    hodge_conjecture_faithful ≠ hodge_conjecture := by
  intro h
  exact the_two_entries_have_different_short_names (congrArg ClayProblem.short_name h)

theorem registry_lists_eight_entries : all_problems.length = 8 :=
  all_problems.length_eq

/-! ### The faithful entry tracks the construction-based statement -/

theorem faithful_entry_status :
    hodge_conjecture_faithful.status = ProblemStatus.open_problem := rfl

/-- The faithful entry's statement **is** the construction-based proposition, definitionally, not a
copy of it. -/
theorem faithful_entry_statement_is_the_construction :
    hodge_conjecture_faithful.statement = Problems.Hodge.clayHodgeFaithful := rfl

/-- And `Problems.Hodge.clayHodgeFaithful` is `HodgeStatement.OrdinaryHodgeConjecture` by
definition. -/
theorem faithful_statement_is_the_classical_one :
    (Problems.Hodge.clayHodgeFaithful : Prop) = HodgeStatement.OrdinaryHodgeConjecture := rfl

/-- The generalized form, of which the classical one is a specialization. -/
theorem faithful_generalized_form :
    (Problems.Hodge.grothendieckHodgeFaithful : Prop) =
      HodgeStatement.GeneralizedHodgeConjecture := rfl

/-! ### The faithful statement is non-vacuous

These are the upstream non-vacuity checks, re-exported.  They are what distinguishes the faithful
entry from the axiomatic one: the axiomatic statement's non-vacuity is still an open question
(`Tests/Hodge/VacuityAudit.lean`), whereas here the filtration structure is proved. -/

theorem faithful_filtration_is_decreasing :
    ∀ {N d : ℕ} (X : HodgeStatement.SmoothProjectiveVariety N d) (k p q : ℕ), p ≤ q →
      HodgeStatement.hodgeFiltration X k q ≤ HodgeStatement.hodgeFiltration X k p :=
  fun X k p q hpq => Problems.Hodge.clayHodgeFaithful_filtration_antitone X k p q hpq

theorem faithful_filtration_starts_at_top :
    ∀ {N d : ℕ} (X : HodgeStatement.SmoothProjectiveVariety N d) (k : ℕ),
      HodgeStatement.hodgeFiltration X k 0 = ⊤ :=
  fun X k => Problems.Hodge.clayHodgeFaithful_filtration_zero X k

theorem faithful_variety_hierarchy_inhabited :
    HodgeStatement.zariskiDim (Set.univ : Set (HodgeStatement.CP 0)) = 0 :=
  Problems.Hodge.clayHodgeFaithful_cp0_dim

/-! ### The fragments, reachable from the production entry point -/

/-- The conjecture's hypothesis is inhabited at the zero subspace. -/
theorem faithful_hypothesis_inhabited {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    (k c : Nat) :
    HodgeStatement.HasHodgeConiveau X k c (Bot.bot : Submodule Rat (HodgeStatement.BettiQ X.topCat k)) := 
  Problems.Hodge.clayHodgeFaithful_hypothesis_inhabited X k c

/-- Beyond the degree the Hodge-coniveau condition is an equality. -/
theorem faithful_coniveau_is_equation {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    {k c : Nat} (hc : k < c) (H : Submodule Rat (HodgeStatement.BettiQ X.topCat k)) :
    HodgeStatement.HasHodgeConiveau X k c H <-> HodgeStatement.complexify H = Bot.bot := 
  Problems.Hodge.clayHodgeFaithful_coniveau_is_equation X hc H

/-- The coniveau-zero case is conditional on two named obligations, not proved outright. -/
theorem faithful_zero_is_conditional :
    (Problems.Hodge.clayHodgeFaithful_empty_complement_obligation ->
      forall {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d),
        HodgeStatement.zariskiDim X.carrier <= (d : WithBot ENat) ->
        forall (k : Nat) (H : Submodule Rat (HodgeStatement.BettiQ X.topCat k)),
          HodgeStatement.HasHodgeConiveau X k 0 H ->
          HodgeStatement.HasGeometricConiveau X k 0 H) := 
  fun hE => fun {N d} X hX k H hh => Problems.Hodge.clayHodgeFaithful_zero_of_dim_le X hX hE k H hh

/-! ### Monotonicity, consumed from an importing module -/

theorem faithful_coniveau_antitone {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    {k c c' : Nat} (hcc : c' <= c) {H : Submodule Rat (HodgeStatement.BettiQ X.topCat k)}
    (h : HodgeStatement.HasHodgeConiveau X k c H) : HodgeStatement.HasHodgeConiveau X k c' H := 
  Problems.Hodge.clayHodgeFaithful_coniveau_antitone X hcc h

theorem faithful_geometric_antitone {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    {k c c' : Nat} (hcc : c' <= c) {H : Submodule Rat (HodgeStatement.BettiQ X.topCat k)}
    (h : HodgeStatement.HasGeometricConiveau X k c H) : HodgeStatement.HasGeometricConiveau X k c' H := 
  Problems.Hodge.clayHodgeFaithful_geometric_antitone X hcc h

/-- **The ported hypothesis is the textbook one** at `(2p, p)`, both directions, consumed from an
importing module: `complexify H <= H^{p,p}` if and only if `H` has Hodge coniveau `>= p`.  This is
what makes the connection to the Clay wording non-vacuous, and it is asserted as an iff rather than one
implication so it cannot be satisfied by a weaker reading. -/
theorem faithful_component_iff {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d) (p : Nat)
    (H : Submodule Rat (HodgeStatement.BettiQ X.topCat ((2 * p : Nat) : Int))) :
    HodgeStatement.HasHodgeConiveau X (2 * p) p H ↔
      HodgeStatement.complexify H <= HodgeStatement.hodgeComponent X (2 * p) p p := 
  Problems.Hodge.clayHodgeFaithful_component_iff X p H

/-- The forward direction alone, so a caller that only needs `Hodge coniveau => component` does not
have to unpack the iff. -/
theorem faithful_component_of_coniveau {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    (p : Nat) (H : Submodule Rat (HodgeStatement.BettiQ X.topCat ((2 * p : Nat) : Int)))
    (h : HodgeStatement.HasHodgeConiveau X (2 * p) p H) :
    HodgeStatement.complexify H <= HodgeStatement.hodgeComponent X (2 * p) p p := 
  (Problems.Hodge.clayHodgeFaithful_component_iff X p H).1 h

/-! ### The two wordings of the ordinary conjecture agree, checked from an importing module -/

/-- The Clay statement's meaning does not depend on how a Hodge class is described. -/
theorem faithful_forms_agree :
    Problems.Hodge.clayHodgeFaithful ↔ Problems.Hodge.clayHodgeFaithful_coniveauForm := 
  Problems.Hodge.clayHodgeFaithful_forms_agree

/-- Each direction of the agreement, separately, so a regression in one direction is locatable. -/
theorem faithful_forms_agree_forward :
    Problems.Hodge.clayHodgeFaithful → Problems.Hodge.clayHodgeFaithful_coniveauForm := 
  Problems.Hodge.clayHodgeFaithful_forms_agree.1

theorem faithful_forms_agree_backward :
    Problems.Hodge.clayHodgeFaithful_coniveauForm → Problems.Hodge.clayHodgeFaithful := 
  Problems.Hodge.clayHodgeFaithful_forms_agree.2

/-! ### Cycle classes: the easy direction, and the negative control -/

/-- **The easy direction of the Hodge conjecture is a theorem here**, not an assumption: for every
codimension-`p` cycle, its class satisfies both the hypothesis and the conclusion of the generalized
conjecture. -/
theorem faithful_easy_direction {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d) (p : Nat)
    (D : HodgeStatement.CycleClassDatum X) (Z : D.Cycle p) :
    HodgeStatement.HasHodgeConiveau X (2 * p) p (Submodule.span Rat {D.cl p Z}) ∧
      HodgeStatement.HasGeometricConiveau X (2 * p) p (Submodule.span Rat {D.cl p Z}) := 
  Problems.Hodge.clayHodgeFaithful_easyDirection X p D Z

/-- **Negative control**: the two class properties do not pin the map, because the zero class
satisfies both.  Asserted so that a future strengthening claimed to "pin" the cycle class must come
with more than these two properties. -/
theorem faithful_cycle_not_pinned {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    (p : Nat) (Z : Set (HodgeStatement.CP N))
    (hZ : @IsClosed (HodgeStatement.CP N) (HodgeStatement.zariskiTopology N) Z) :
    (HodgeStatement.bettiToComplex X.topCat ((2 * p : Nat) : Int)
        (0 : HodgeStatement.BettiQ X.topCat ((2 * p : Nat) : Int)) ∈
      HodgeStatement.hodgeComponent X (2 * p) p p) ∧
      (0 : HodgeStatement.BettiQ X.topCat ((2 * p : Nat) : Int)) ∈
        LinearMap.ker (HodgeStatement.bettiQRestrict X.topCat
          (X.complOpen Z hZ) ((2 * p : Nat) : Int)) := 
  Problems.Hodge.clayHodgeFaithful_cycleNotPinned X p Z hZ

/-! ### The coniveau family is closed under joins -/

/-- The family of "Hodge coniveau >= c" subspaces is closed under joins, consumed from an importing
module.  This is the lattice property the coniveau filtration needs. -/
theorem faithful_coniveau_sup {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    {k c : Nat} {H1 H2 : Submodule Rat (HodgeStatement.BettiQ X.topCat k)}
    (h1 : HodgeStatement.HasHodgeConiveau X k c H1)
    (h2 : HodgeStatement.HasHodgeConiveau X k c H2) :
    HodgeStatement.HasHodgeConiveau X k c (H1 ⊔ H2) := 
  Problems.Hodge.clayHodgeFaithful_coniveau_sup X h1 h2

/-- Complexification sends joins to joins; recorded separately because it is the technical step the
above relies on and a regression there should be locatable. -/
theorem faithful_complexify_sup {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    (k : Nat) (H1 H2 : Submodule Rat (HodgeStatement.BettiQ X.topCat k)) :
    HodgeStatement.complexify (H1 ⊔ H2) =
      HodgeStatement.complexify H1 ⊔ HodgeStatement.complexify H2 := 
  HodgeStatement.complexify_sup X k H1 H2

/-! ### Hodge components and maximal coniveau -/

theorem faithful_component_le_filtration {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    (k p q : Nat) :
    HodgeStatement.hodgeComponent X k p q <= HodgeStatement.hodgeFiltration X k p := 
  Problems.Hodge.clayHodgeFaithful_component_le_filtration X k p q

theorem faithful_component_le_conj {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    (k p q : Nat) :
    HodgeStatement.hodgeComponent X k p q <=
      HodgeStatement.conjSubmodule (HodgeStatement.hodgeFiltration X k q) := 
  Problems.Hodge.clayHodgeFaithful_component_le_conj X k p q

theorem faithful_max_coniveau_pure {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    (k : Nat) (H : Submodule Rat (HodgeStatement.BettiQ X.topCat k))
    (h : HodgeStatement.HasHodgeConiveau X k k H) :
    HodgeStatement.complexify H <= HodgeStatement.hodgeComponent X k k 0 := 
  Problems.Hodge.clayHodgeFaithful_max_coniveau_pure X k H h

/-! ### Geometric coniveau is downward closed -/

theorem faithful_geometric_of_le {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    {k c : Nat} {H H' : Submodule Rat (HodgeStatement.BettiQ X.topCat k)} (hle : H' <= H)
    (h : HodgeStatement.HasGeometricConiveau X k c H) :
    HodgeStatement.HasGeometricConiveau X k c H' := 
  Problems.Hodge.clayHodgeFaithful_geometric_of_le X hle h

theorem faithful_geometric_sup {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    {k c : Nat} {H H' : Submodule Rat (HodgeStatement.BettiQ X.topCat k)}
    (Z : Set (HodgeStatement.CP N))
    (hZ : @IsClosed (HodgeStatement.CP N) (HodgeStatement.zariskiTopology N) Z)
    (hZX : Z <= X.carrier)
    (hdim : HodgeStatement.zariskiDim Z + (c : WithBot ENat) <= (d : WithBot ENat))
    (hH : H <= LinearMap.ker (HodgeStatement.bettiQRestrict X.topCat (X.complOpen Z hZ) k))
    (hH' : H' <= LinearMap.ker (HodgeStatement.bettiQRestrict X.topCat (X.complOpen Z hZ) k)) :
    HodgeStatement.HasGeometricConiveau X k c (H ⊔ H') := 
  Problems.Hodge.clayHodgeFaithful_geometric_sup X Z hZ hZX hdim hH hH'

theorem faithful_substructure_sup {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    (k : Nat) {H H' : Submodule Rat (HodgeStatement.BettiQ X.topCat k)}
    (h : HodgeStatement.IsHodgeSubstructure X k H)
    (h' : HodgeStatement.IsHodgeSubstructure X k H') :
    HodgeStatement.IsHodgeSubstructure X k (H ⊔ H') := 
  Problems.Hodge.clayHodgeFaithful_substructure_sup X k h h'

/-- The `k < c` case is closed, conditionally on the injectivity obligation, and the obligation is a
real statement (not `True`) so its absence is visible. -/
theorem faithful_of_lt {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d) {k c : Nat}
    (hc : k < c) (hinj : Problems.Hodge.clayHodgeFaithful_injectivity_obligation)
    (H : Submodule Rat (HodgeStatement.BettiQ X.topCat k))
    (h : HodgeStatement.HasHodgeConiveau X k c H) :
    HodgeStatement.HasGeometricConiveau X k c H := 
  Problems.Hodge.clayHodgeFaithful_of_lt X hc hinj H h

/-! ### Vacuity audit: where the statement's content comes from -/

/-- If rational cohomology in degree `2p` is trivial, the hypothesis holds for every class.  Proved so
that the statement's non-vacuity is seen to rest on nontriviality of `BettiQ`, which this port does
NOT establish. -/
theorem faithful_hypothesis_vacuous_of_subsingleton {N d p : Nat}
    (X : HodgeStatement.SmoothProjectiveVariety N d)
    [Subsingleton (HodgeStatement.BettiQ X.topCat ((2 * p : Nat) : Int))] :
    forall (a : HodgeStatement.BettiQ X.topCat ((2 * p : Nat) : Int)),
      HodgeStatement.bettiToComplex X.topCat ((2 * p : Nat) : Int) a ∈
        HodgeStatement.hodgeComponent X (2 * p) p p := 
  Problems.Hodge.clayHodgeFaithful_hypothesis_vacuous_of_subsingleton X

/-! ### What survives at meets -/

theorem faithful_complexify_inf {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d) (k : Nat)
    (H1 H2 : Submodule Rat (HodgeStatement.BettiQ X.topCat k)) :
    HodgeStatement.complexify (H1 ⊓ H2) <=
      HodgeStatement.complexify H1 ⊓ HodgeStatement.complexify H2 := 
  Problems.Hodge.clayHodgeFaithful_complexify_inf X k H1 H2

theorem faithful_geometric_inf {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    {k c : Nat} {H H' : Submodule Rat (HodgeStatement.BettiQ X.topCat k)}
    (h : HodgeStatement.HasGeometricConiveau X k c H) :
    HodgeStatement.HasGeometricConiveau X k c (H ⊓ H') := 
  Problems.Hodge.clayHodgeFaithful_geometric_inf X h

/-! ### Hodge components vanish outside the geometric range -/

/-- The geometric boundary on the Hodge diamond: `H^{p,q} = bottom` for `p > d`. -/
theorem faithful_component_bot_of_gt {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    (k : Nat) {p q : Nat} (hp : d < p) [QuasiIso (HodgeStatement.constToHolDeRham X)] :
    HodgeStatement.hodgeComponent X k p q =
      (⊥ : Submodule Complex (HodgeStatement.BettiC X.topCat (k : Int))) := 
  Problems.Hodge.clayHodgeFaithful_component_bot_of_gt X k hp

/-- The coniveau sup is effectively finite: summands vanish outside `k - d <= p <= d`. -/
theorem faithful_summand_bot_of_out_of_range {N d : Nat}
    (X : HodgeStatement.SmoothProjectiveVariety N d) (k : Nat)
    (H : Submodule Rat (HodgeStatement.BettiQ X.topCat k)) (p : Fin (k + 1))
    (hout : d < p.1 ∨ d < k - p.1) [QuasiIso (HodgeStatement.constToHolDeRham X)] :
    HodgeStatement.complexify H ⊓ HodgeStatement.hodgeComponent X k p.1 (k - p.1) = ⊥ := 
  Problems.Hodge.clayHodgeFaithful_summand_bot_of_out_of_range X k H p hout

/-! ### Admissible cycle-class maps are closed under linear combinations -/

/-- The zero map is admissible: the two class properties do not exclude it. -/
theorem faithful_admissible_zero {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    (Cycle : Nat -> Type) (support : forall p : Nat, Cycle p -> Set (HodgeStatement.CP N))
    (hclosed : forall p (Z : Cycle p),
      @IsClosed (HodgeStatement.CP N) (HodgeStatement.zariskiTopology N) (support p Z)) :
    HodgeStatement.IsAdmissibleCycleClassMap (X := X) Cycle support hclosed (fun _ _ => 0) := 
  Problems.Hodge.clayHodgeFaithful_admissible_zero X Cycle support hclosed

/-- The admissible set is closed under addition, so it is not a set of isolated points. -/
theorem faithful_admissible_add {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    (Cycle : Nat -> Type) (support : forall p : Nat, Cycle p -> Set (HodgeStatement.CP N))
    (hclosed : forall p (Z : Cycle p),
      @IsClosed (HodgeStatement.CP N) (HodgeStatement.zariskiTopology N) (support p Z))
    (cl1 cl2 : forall p : Nat,
      Cycle p -> HodgeStatement.BettiQ X.topCat ((2 * p : Nat) : Int))
    (h1 : HodgeStatement.IsAdmissibleCycleClassMap (X := X) Cycle support hclosed cl1)
    (h2 : HodgeStatement.IsAdmissibleCycleClassMap (X := X) Cycle support hclosed cl2) :
    HodgeStatement.IsAdmissibleCycleClassMap (X := X) Cycle support hclosed
      (fun p Z => cl1 p Z + cl2 p Z) := 
  Problems.Hodge.clayHodgeFaithful_admissible_closed X Cycle support hclosed cl1 cl2 h1 h2

/-- And under `ℚ`-scaling: so the set is either `{0}` or contains a whole line. -/
theorem faithful_admissible_smul {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d)
    (Cycle : Nat -> Type) (support : forall p : Nat, Cycle p -> Set (HodgeStatement.CP N))
    (hclosed : forall p (Z : Cycle p),
      @IsClosed (HodgeStatement.CP N) (HodgeStatement.zariskiTopology N) (support p Z))
    (q : Rat) (cl : forall p : Nat,
      Cycle p -> HodgeStatement.BettiQ X.topCat ((2 * p : Nat) : Int))
    (h : HodgeStatement.IsAdmissibleCycleClassMap (X := X) Cycle support hclosed cl) :
    HodgeStatement.IsAdmissibleCycleClassMap (X := X) Cycle support hclosed
      (fun p Z => q • cl p Z) := 
  Problems.Hodge.clayHodgeFaithful_admissible_smul X Cycle support hclosed q cl h

/-! ### A vanishing complexification buys every coniveau -/

theorem faithful_coniveau_of_complexify_bot {N d : Nat}
    (X : HodgeStatement.SmoothProjectiveVariety N d) {k : Nat}
    {H : Submodule Rat (HodgeStatement.BettiQ X.topCat k)}
    (hbot : HodgeStatement.complexify H = ⊥) (c : Nat) :
    HodgeStatement.HasHodgeConiveau X k c H := 
  Problems.Hodge.clayHodgeFaithful_coniveau_of_complexify_bot X hbot c

theorem faithful_complexify_ne_bot_of_not {N d : Nat}
    (X : HodgeStatement.SmoothProjectiveVariety N d) {k c : Nat}
    {H : Submodule Rat (HodgeStatement.BettiQ X.topCat k)}
    (h : ¬ HodgeStatement.HasHodgeConiveau X k c H) :
    HodgeStatement.complexify H ≠ ⊥ := 
  Problems.Hodge.clayHodgeFaithful_complexify_ne_bot_of_not X h

/-! ### The coniveau-zero gap, reduced -/

theorem faithful_complOpen_carrier {N d : Nat} (X : HodgeStatement.SmoothProjectiveVariety N d) :
    X.complOpen X.carrier X.isClosed_zariski = (⊥ : TopologicalSpace.Opens X.topCat) := 
  Problems.Hodge.clayHodgeFaithful_complOpen_carrier X

/-- The canonical empty-restriction obligation implies the one `ConiveauTrivial` names. -/
theorem faithful_emptyComplement_of_empty
    (h : Problems.Hodge.clayHodgeFaithful_emptyRestriction_obligation) :
    HodgeStatement.empty_complement_restriction_is_zero := 
  Problems.Hodge.clayHodgeFaithful_emptyComplement_of_empty h

/-! ### One class in a Hodge component bounds its line -/

theorem faithful_span_singleton_le {N d k p q : Nat}
    (X : HodgeStatement.SmoothProjectiveVariety N d)
    (a : HodgeStatement.BettiQ X.topCat k)
    (h : HodgeStatement.bettiToComplex X.topCat k a ∈
      HodgeStatement.hodgeComponent X k p q) :
    HodgeStatement.complexify (Submodule.span Rat {a}) ≤
      HodgeStatement.hodgeComponent X k p q := 
  Problems.Hodge.clayHodgeFaithful_span_singleton_le X a h

/-! ### Coefficient injectivity, and the now-unconditional out-of-degree case -/

theorem faithful_bettiToComplex_injective {N d : Nat}
    (X : HodgeStatement.SmoothProjectiveVariety N d) (k : Nat) :
    Function.Injective (HodgeStatement.bettiToComplex X.topCat (k : Int)) := 
  HodgeStatement.bettiToComplex_injective X.topCat (k : Int)

theorem faithful_complexify_eq_bot_iff {N d : Nat}
    (X : HodgeStatement.SmoothProjectiveVariety N d) (k : Nat)
    (H : Submodule Rat (HodgeStatement.BettiQ X.topCat k)) :
    HodgeStatement.complexify H = ⊥ ↔ H = ⊥ := 
  Problems.Hodge.clayHodgeFaithful_complexify_eq_bot_iff X k H

theorem faithful_out_of_degree {N d k c : Nat}
    (X : HodgeStatement.SmoothProjectiveVariety N d) (hc : k < c)
    (H : Submodule Rat (HodgeStatement.BettiQ X.topCat k))
    (h : HodgeStatement.HasHodgeConiveau X k c H) :
    HodgeStatement.HasGeometricConiveau X k c H := 
  Problems.Hodge.clayHodgeFaithful_out_of_degree X hc H h

theorem faithful_single_class_iff {N d p : Nat}
    (X : HodgeStatement.SmoothProjectiveVariety N d)
    (a : HodgeStatement.BettiQ X.topCat (2 * p)) :
    HodgeStatement.HasHodgeConiveau X (2 * p) p (Submodule.span Rat {a}) ↔
      HodgeStatement.bettiToComplex X.topCat ((2 * p : Nat) : Int) a ∈
        HodgeStatement.hodgeComponent X (2 * p) p p := 
  Problems.Hodge.clayHodgeFaithful_single_class_iff X a

theorem faithful_coniveau_bridge_holds :
    HodgeStatement.hodgeConiveau_to_component_obligation := 
  Problems.Hodge.clayHodgeFaithful_coniveau_bridge_holds

end Tests.Hodge.FaithfulRegistry
