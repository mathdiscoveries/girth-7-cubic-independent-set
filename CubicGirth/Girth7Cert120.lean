module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_ok : checkG7Range 5077 19 = true := by
  have h0 : checkG7Range 5077 8 = true := by decide
  have h1 : checkG7Range 5085 8 = true := by decide
  have h2 : checkG7Range 5093 3 = true := by decide
  have s1 : checkG7Range 5085 11 = true := by rw [show (11 : ℕ) = 8 + 3 from rfl, checkG7Range_add, show 5085 + 8 = 5093 from rfl, h1, h2]; rfl
  rw [show (19 : ℕ) = 8 + 11 from rfl, checkG7Range_add, show 5077 + 8 = 5085 from rfl, h0, s1]
  rfl

end CubicGirth
