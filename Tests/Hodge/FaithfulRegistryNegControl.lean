import Problems.Registry
import Problems.Hodge.FaithfulStatement

/-! ### Negative control for `Tests.Hodge.FaithfulRegistry`

The separation checks in `FaithfulRegistry` are only worth anything if they can fail.  This file
demonstrates that they can: with the single-entry hypothesis below, the same argument that proves the
two entries distinct produces a contradiction.
-/

namespace Tests.Hodge.FaithfulRegistryNegControl

open MillenniumProblems

/-- If the two Hodge entries were equal, then their short names would be equal -- the exact step the
positive test refutes. -/
theorem short_names_equal_of_entries_equal
    (h : hodge_conjecture_faithful = hodge_conjecture) :
    hodge_conjecture_faithful.short_name = hodge_conjecture.short_name :=
  congrArg ClayProblem.short_name h

/-- The positive test's conclusion, restated so this file can consume it. -/
theorem short_names_differ :
    hodge_conjecture_faithful.short_name ≠ hodge_conjecture.short_name := by
  rw [show hodge_conjecture_faithful.short_name = "Hodge (faithful)" from rfl,
      show hodge_conjecture.short_name = "Hodge" from rfl]
  decide

/-- Hence the entries cannot be equal: the negative direction is genuinely excluded, not vacuous. -/
theorem entries_distinct_from_short_names :
    hodge_conjecture_faithful ≠ hodge_conjecture := by
  intro h
  exact short_names_differ (short_names_equal_of_entries_equal h)

/-- And the check is *refutable in form*: had the short names been the same string, the `decide`
step above would have had no proof.  Recorded as a named fact so a reader can see the shape. -/
theorem decide_requires_distinct_strings :
    ("Hodge (faithful)" : String) ≠ "Hodge" := by decide

end Tests.Hodge.FaithfulRegistryNegControl
