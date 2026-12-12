module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_ok : checkG7Range 4129 28 = true := by
  have h0 : checkG7Range 4129 8 = true := by decide
  have h1 : checkG7Range 4137 8 = true := by decide
  have h2 : checkG7Range 4145 8 = true := by decide
  have h3 : checkG7Range 4153 4 = true := by decide
  have s2 : checkG7Range 4145 12 = true := by rw [show (12 : ℕ) = 8 + 4 from rfl, checkG7Range_add, show 4145 + 8 = 4153 from rfl, h2, h3]; rfl
  have s1 : checkG7Range 4137 20 = true := by rw [show (20 : ℕ) = 8 + 12 from rfl, checkG7Range_add, show 4137 + 8 = 4145 from rfl, h1, s2]; rfl
  rw [show (28 : ℕ) = 8 + 20 from rfl, checkG7Range_add, show 4129 + 8 = 4137 from rfl, h0, s1]
  rfl

end CubicGirth
