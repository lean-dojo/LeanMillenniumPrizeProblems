import Problems.Hodge.Millennium

/-!
# Probe: does `cycle_class_nontrivial` really pin the cycle-class map?

The repair added a nonzero-cycle-class requirement.  This probe asks whether a *degenerate but
nonzero* map still satisfies it: for each codimension, send every cycle to one fixed nonzero Hodge
class.  If this passes, the map is still not pinned down and the interface remains an axiom sketch.

```lean
noncomputable def constCycles (d : HodgeData X) (v : ∀ p, {x // x ∈ d.hodge_class p}) : HodgeData X
```
-/

open MillenniumHodge

namespace Probe.ConstCycles

end Probe.ConstCycles
