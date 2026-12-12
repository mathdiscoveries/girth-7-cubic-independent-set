module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_ok : checkG7Range 4939 24 = true := by
  have h0 : checkG7Range 4939 8 = true := by decide
  have h1 : checkG7Range 4947 8 = true := by decide
  have h2 : checkG7Range 4955 8 = true := by decide
  have s1 : checkG7Range 4947 16 = true := by rw [show (16 : ℕ) = 8 + 8 from rfl, checkG7Range_add, show 4947 + 8 = 4955 from rfl, h1, h2]; rfl
  rw [show (24 : ℕ) = 8 + 16 from rfl, checkG7Range_add, show 4939 + 8 = 4947 from rfl, h0, s1]
  rfl

end CubicGirth
