module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_ok : checkG7Range 4736 20 = true := by
  have h0 : checkG7Range 4736 8 = true := by decide
  have h1 : checkG7Range 4744 8 = true := by decide
  have h2 : checkG7Range 4752 4 = true := by decide
  have s1 : checkG7Range 4744 12 = true := by rw [show (12 : ℕ) = 8 + 4 from rfl, checkG7Range_add, show 4744 + 8 = 4752 from rfl, h1, h2]; rfl
  rw [show (20 : ℕ) = 8 + 12 from rfl, checkG7Range_add, show 4736 + 8 = 4744 from rfl, h0, s1]
  rfl

end CubicGirth
