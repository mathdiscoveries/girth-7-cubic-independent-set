module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard117_ok : checkG7Range 5019 16 = true := by
  have h0 : checkG7Range 5019 8 = true := by decide
  have h1 : checkG7Range 5027 8 = true := by decide
  rw [show (16 : ℕ) = 8 + 8 from rfl, checkG7Range_add, show 5019 + 8 = 5027 from rfl, h0, h1]
  rfl

end CubicGirth
