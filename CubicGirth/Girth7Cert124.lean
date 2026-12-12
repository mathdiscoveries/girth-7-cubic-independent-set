module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard124_ok : checkG7Range 5140 14 = true := by
  have h0 : checkG7Range 5140 8 = true := by decide
  have h1 : checkG7Range 5148 6 = true := by decide
  rw [show (14 : ℕ) = 8 + 6 from rfl, checkG7Range_add, show 5140 + 8 = 5148 from rfl, h0, h1]
  rfl

end CubicGirth
