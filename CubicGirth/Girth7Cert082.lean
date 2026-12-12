module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_ok : checkG7Range 4101 28 = true := by
  have h0 : checkG7Range 4101 8 = true := by decide
  have h1 : checkG7Range 4109 8 = true := by decide
  have h2 : checkG7Range 4117 8 = true := by decide
  have h3 : checkG7Range 4125 4 = true := by decide
  have s2 : checkG7Range 4117 12 = true := by rw [show (12 : ℕ) = 8 + 4 from rfl, checkG7Range_add, show 4117 + 8 = 4125 from rfl, h2, h3]; rfl
  have s1 : checkG7Range 4109 20 = true := by rw [show (20 : ℕ) = 8 + 12 from rfl, checkG7Range_add, show 4109 + 8 = 4117 from rfl, h1, s2]; rfl
  rw [show (28 : ℕ) = 8 + 20 from rfl, checkG7Range_add, show 4101 + 8 = 4109 from rfl, h0, s1]
  rfl

end CubicGirth
