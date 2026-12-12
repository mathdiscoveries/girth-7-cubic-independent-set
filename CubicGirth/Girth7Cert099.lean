module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_ok : checkG7Range 4601 31 = true := by
  have h0 : checkG7Range 4601 8 = true := by decide
  have h1 : checkG7Range 4609 8 = true := by decide
  have h2 : checkG7Range 4617 8 = true := by decide
  have h3 : checkG7Range 4625 7 = true := by decide
  have s2 : checkG7Range 4617 15 = true := by rw [show (15 : ℕ) = 8 + 7 from rfl, checkG7Range_add, show 4617 + 8 = 4625 from rfl, h2, h3]; rfl
  have s1 : checkG7Range 4609 23 = true := by rw [show (23 : ℕ) = 8 + 15 from rfl, checkG7Range_add, show 4609 + 8 = 4617 from rfl, h1, s2]; rfl
  rw [show (31 : ℕ) = 8 + 23 from rfl, checkG7Range_add, show 4601 + 8 = 4609 from rfl, h0, s1]
  rfl

end CubicGirth
