module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_ok : checkG7Range 4070 31 = true := by
  have h0 : checkG7Range 4070 8 = true := by decide
  have h1 : checkG7Range 4078 8 = true := by decide
  have h2 : checkG7Range 4086 8 = true := by decide
  have h3 : checkG7Range 4094 7 = true := by decide
  have s2 : checkG7Range 4086 15 = true := by rw [show (15 : ℕ) = 8 + 7 from rfl, checkG7Range_add, show 4086 + 8 = 4094 from rfl, h2, h3]; rfl
  have s1 : checkG7Range 4078 23 = true := by rw [show (23 : ℕ) = 8 + 15 from rfl, checkG7Range_add, show 4078 + 8 = 4086 from rfl, h1, s2]; rfl
  rw [show (31 : ℕ) = 8 + 23 from rfl, checkG7Range_add, show 4070 + 8 = 4078 from rfl, h0, s1]
  rfl

end CubicGirth
