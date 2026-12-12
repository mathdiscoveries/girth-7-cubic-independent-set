module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard127_ok : checkG7Range 5183 12 = true := by
  have h0 : checkG7Range 5183 8 = true := by decide
  have h1 : checkG7Range 5191 4 = true := by decide
  rw [show (12 : ℕ) = 8 + 4 from rfl, checkG7Range_add, show 5183 + 8 = 5191 from rfl, h0, h1]
  rfl

end CubicGirth
