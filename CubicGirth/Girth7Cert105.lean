module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_ok : checkG7Range 4756 24 = true := by
  have h0 : checkG7Range 4756 8 = true := by decide
  have h1 : checkG7Range 4764 8 = true := by decide
  have h2 : checkG7Range 4772 8 = true := by decide
  have s1 : checkG7Range 4764 16 = true := by rw [show (16 : ℕ) = 8 + 8 from rfl, checkG7Range_add, show 4764 + 8 = 4772 from rfl, h1, h2]; rfl
  rw [show (24 : ℕ) = 8 + 16 from rfl, checkG7Range_add, show 4756 + 8 = 4764 from rfl, h0, s1]
  rfl

end CubicGirth
