module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard114_ok : checkG7Range 4963 17 = true := by
  have h0 : checkG7Range 4963 8 = true := by decide
  have h1 : checkG7Range 4971 8 = true := by decide
  have h2 : checkG7Range 4979 1 = true := by decide
  have s1 : checkG7Range 4971 9 = true := by rw [show (9 : ℕ) = 8 + 1 from rfl, checkG7Range_add, show 4971 + 8 = 4979 from rfl, h1, h2]; rfl
  rw [show (17 : ℕ) = 8 + 9 from rfl, checkG7Range_add, show 4963 + 8 = 4971 from rfl, h0, s1]
  rfl

end CubicGirth
