module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard126_ok : checkG7Range 5168 15 = true := by
  have h0 : checkG7Range 5168 8 = true := by decide
  have h1 : checkG7Range 5176 7 = true := by decide
  rw [show (15 : ℕ) = 8 + 7 from rfl, checkG7Range_add, show 5168 + 8 = 5176 from rfl, h0, h1]
  rfl

end CubicGirth
