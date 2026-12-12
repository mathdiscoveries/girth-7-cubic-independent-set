module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_ok : checkG7Range 4877 21 = true := by
  have h0 : checkG7Range 4877 8 = true := by decide
  have h1 : checkG7Range 4885 8 = true := by decide
  have h2 : checkG7Range 4893 5 = true := by decide
  have s1 : checkG7Range 4885 13 = true := by rw [show (13 : ℕ) = 8 + 5 from rfl, checkG7Range_add, show 4885 + 8 = 4893 from rfl, h1, h2]; rfl
  rw [show (21 : ℕ) = 8 + 13 from rfl, checkG7Range_add, show 4877 + 8 = 4885 from rfl, h0, s1]
  rfl

end CubicGirth
