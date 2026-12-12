module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_ok : checkG7Range 4438 28 = true := by
  have h0 : checkG7Range 4438 8 = true := by decide
  have h1 : checkG7Range 4446 8 = true := by decide
  have h2 : checkG7Range 4454 8 = true := by decide
  have h3 : checkG7Range 4462 4 = true := by decide
  have s2 : checkG7Range 4454 12 = true := by rw [show (12 : ℕ) = 8 + 4 from rfl, checkG7Range_add, show 4454 + 8 = 4462 from rfl, h2, h3]; rfl
  have s1 : checkG7Range 4446 20 = true := by rw [show (20 : ℕ) = 8 + 12 from rfl, checkG7Range_add, show 4446 + 8 = 4454 from rfl, h1, s2]; rfl
  rw [show (28 : ℕ) = 8 + 20 from rfl, checkG7Range_add, show 4438 + 8 = 4446 from rfl, h0, s1]
  rfl

end CubicGirth
