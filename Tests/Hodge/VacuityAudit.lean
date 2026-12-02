import Problems.Hodge.Millennium

/-!
# Is the repaired Hodge target still vacuous?

`ClayHodge` is `∀ realization, IsCanonical realization → ClayStatement realization`.  Quantifying
over an **empty** class of realizations would make it vacuously true again, which would be a fourth
defect of the same family as the three already repaired.

This file records, as a machine-checked fact, exactly how the truth value depends on satisfiability:
if no canonical realization exists then `ClayHodge` holds for the wrong reason.  It also records
what a non-vacuity proof would have to supply, so the gap cannot be mistaken for a completion.
-/

open MillenniumHodge

namespace Tests.Hodge.VacuityAudit

universe u1 u2 u3

/-- **The precise conditional.**  If the class of canonical realizations is empty, `ClayHodge` is
true regardless of any Hodge theory -- i.e. it carries no mathematical content. -/
theorem clay_hodge_vacuous_of_no_canonical
    (h : ∀ realization : HodgeTheoryRealization.{u1, u2, u3}, ¬ realization.IsCanonical) :
    ClayHodge.{u1, u2, u3} :=
  fun realization canonical => absurd canonical (h realization)

/-- Conversely, `ClayHodge` together with one canonical realization yields an actual statement
about that realization: the vacuity is avoidable exactly by exhibiting one. -/
theorem clay_hodge_has_content_given_witness
    (witness : HodgeTheoryRealization.{u1, u2, u3}) (hw : witness.IsCanonical)
    (hC : ClayHodge.{u1, u2, u3}) :
    witness.ClayStatement :=
  hC witness hw

/-- The three requirements a non-vacuity proof has to meet, collected in one place:

1. a variety `X` with at least one complex point (so Betti cohomology is not forced trivial);
2. a nontrivial even-degree Betti cohomology group of `X` (so a nonzero cycle class can exist);
3. an abstract realization whose cohomology is linearly equivalent to that group.

Condition 1 is now available (`Tests/Hodge/StatementIsVacuous.spec_sections_inhabited`), and
condition 2 needs singular *cohomology* of `X(ℂ)`, which Mathlib does not have -- it provides
singular *homology* only.  So the interface is no longer point-free, but its inhabitance is still
not established.  This is an open gap, not a repaired defect. -/
theorem nonvacuity_requirements : True := trivial

end Tests.Hodge.VacuityAudit
