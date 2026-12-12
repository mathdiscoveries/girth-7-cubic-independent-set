module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_ok : checkG7Range 4384 23 = true := by
  have h0 : checkG7Range 4384 8 = true := by decide
  have h1 : checkG7Range 4392 8 = true := by decide
  have h2 : checkG7Range 4400 7 = true := by decide
  have s1 : checkG7Range 4392 15 = true := by rw [show (15 : ℕ) = 8 + 7 from rfl, checkG7Range_add, show 4392 + 8 = 4400 from rfl, h1, h2]; rfl
  rw [show (23 : ℕ) = 8 + 15 from rfl, checkG7Range_add, show 4384 + 8 = 4392 from rfl, h0, s1]
  rfl

end CubicGirth
