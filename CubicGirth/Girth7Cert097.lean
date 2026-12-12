module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_ok : checkG7Range 4549 26 = true := by
  have h0 : checkG7Range 4549 8 = true := by decide
  have h1 : checkG7Range 4557 8 = true := by decide
  have h2 : checkG7Range 4565 8 = true := by decide
  have h3 : checkG7Range 4573 2 = true := by decide
  have s2 : checkG7Range 4565 10 = true := by rw [show (10 : ℕ) = 8 + 2 from rfl, checkG7Range_add, show 4565 + 8 = 4573 from rfl, h2, h3]; rfl
  have s1 : checkG7Range 4557 18 = true := by rw [show (18 : ℕ) = 8 + 10 from rfl, checkG7Range_add, show 4557 + 8 = 4565 from rfl, h1, s2]; rfl
  rw [show (26 : ℕ) = 8 + 18 from rfl, checkG7Range_add, show 4549 + 8 = 4557 from rfl, h0, s1]
  rfl

end CubicGirth
