/-!
Fixture for `lake exe checkAxioms --expect-sorry`.

Not part of the course. Nothing under `Solutions/` imports this module.
The self-test fails if `sorryAx` is not reported, so a checker that
scans nothing cannot go green.
-/

set_option autoImplicit false

namespace Scripts.SorryProbe

theorem probe_uses_sorry : True := sorry

end Scripts.SorryProbe
