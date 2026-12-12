module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_ok : checkG7Range 4519 30 = true := by
  have h0 : checkG7Range 4519 8 = true := by decide
  have h1 : checkG7Range 4527 8 = true := by decide
  have h2 : checkG7Range 4535 8 = true := by decide
  have h3 : checkG7Range 4543 6 = true := by decide
  have s2 : checkG7Range 4535 14 = true := by rw [show (14 : ℕ) = 8 + 6 from rfl, checkG7Range_add, show 4535 + 8 = 4543 from rfl, h2, h3]; rfl
  have s1 : checkG7Range 4527 22 = true := by rw [show (22 : ℕ) = 8 + 14 from rfl, checkG7Range_add, show 4527 + 8 = 4535 from rfl, h1, s2]; rfl
  rw [show (30 : ℕ) = 8 + 22 from rfl, checkG7Range_add, show 4519 + 8 = 4527 from rfl, h0, s1]
  rfl

end CubicGirth
