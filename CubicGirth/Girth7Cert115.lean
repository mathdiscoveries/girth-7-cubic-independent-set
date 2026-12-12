module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard115_ok : checkG7Range 4980 16 = true := by
  have h0 : checkG7Range 4980 8 = true := by decide
  have h1 : checkG7Range 4988 8 = true := by decide
  rw [show (16 : ℕ) = 8 + 8 from rfl, checkG7Range_add, show 4980 + 8 = 4988 from rfl, h0, h1]
  rfl

end CubicGirth
