module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_ok : checkG7Range 4575 26 = true := by
  have h0 : checkG7Range 4575 8 = true := by decide
  have h1 : checkG7Range 4583 8 = true := by decide
  have h2 : checkG7Range 4591 8 = true := by decide
  have h3 : checkG7Range 4599 2 = true := by decide
  have s2 : checkG7Range 4591 10 = true := by rw [show (10 : ℕ) = 8 + 2 from rfl, checkG7Range_add, show 4591 + 8 = 4599 from rfl, h2, h3]; rfl
  have s1 : checkG7Range 4583 18 = true := by rw [show (18 : ℕ) = 8 + 10 from rfl, checkG7Range_add, show 4583 + 8 = 4591 from rfl, h1, s2]; rfl
  rw [show (26 : ℕ) = 8 + 18 from rfl, checkG7Range_add, show 4575 + 8 = 4583 from rfl, h0, s1]
  rfl

end CubicGirth
