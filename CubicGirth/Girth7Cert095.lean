module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_ok : checkG7Range 4494 25 = true := by
  have h0 : checkG7Range 4494 8 = true := by decide
  have h1 : checkG7Range 4502 8 = true := by decide
  have h2 : checkG7Range 4510 8 = true := by decide
  have h3 : checkG7Range 4518 1 = true := by decide
  have s2 : checkG7Range 4510 9 = true := by rw [show (9 : ℕ) = 8 + 1 from rfl, checkG7Range_add, show 4510 + 8 = 4518 from rfl, h2, h3]; rfl
  have s1 : checkG7Range 4502 17 = true := by rw [show (17 : ℕ) = 8 + 9 from rfl, checkG7Range_add, show 4502 + 8 = 4510 from rfl, h1, s2]; rfl
  rw [show (25 : ℕ) = 8 + 17 from rfl, checkG7Range_add, show 4494 + 8 = 4502 from rfl, h0, s1]
  rfl

end CubicGirth
