module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_ok : checkG7Range 4802 24 = true := by
  have h0 : checkG7Range 4802 8 = true := by decide
  have h1 : checkG7Range 4810 8 = true := by decide
  have h2 : checkG7Range 4818 8 = true := by decide
  have s1 : checkG7Range 4810 16 = true := by rw [show (16 : ℕ) = 8 + 8 from rfl, checkG7Range_add, show 4810 + 8 = 4818 from rfl, h1, h2]; rfl
  rw [show (24 : ℕ) = 8 + 16 from rfl, checkG7Range_add, show 4802 + 8 = 4810 from rfl, h0, s1]
  rfl

end CubicGirth
