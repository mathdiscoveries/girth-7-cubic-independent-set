module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_ok : checkG7Range 4996 23 = true := by
  have h0 : checkG7Range 4996 8 = true := by decide
  have h1 : checkG7Range 5004 8 = true := by decide
  have h2 : checkG7Range 5012 7 = true := by decide
  have s1 : checkG7Range 5004 15 = true := by rw [show (15 : ℕ) = 8 + 7 from rfl, checkG7Range_add, show 5004 + 8 = 5012 from rfl, h1, h2]; rfl
  rw [show (23 : ℕ) = 8 + 15 from rfl, checkG7Range_add, show 4996 + 8 = 5004 from rfl, h0, s1]
  rfl

end CubicGirth
