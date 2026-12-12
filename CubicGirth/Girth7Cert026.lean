module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard026_ok : checkG7Range 1631 56 = true := by
  have h0 : checkG7Range 1631 8 = true := by decide
  have h1 : checkG7Range 1639 8 = true := by decide
  have h2 : checkG7Range 1647 8 = true := by decide
  have h3 : checkG7Range 1655 8 = true := by decide
  have h4 : checkG7Range 1663 8 = true := by decide
  have h5 : checkG7Range 1671 8 = true := by decide
  have h6 : checkG7Range 1679 8 = true := by decide
  have s5 : checkG7Range 1671 16 = true := by rw [show (16 : ℕ) = 8 + 8 from rfl, checkG7Range_add, show 1671 + 8 = 1679 from rfl, h5, h6]; rfl
  have s4 : checkG7Range 1663 24 = true := by rw [show (24 : ℕ) = 8 + 16 from rfl, checkG7Range_add, show 1663 + 8 = 1671 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 1655 32 = true := by rw [show (32 : ℕ) = 8 + 24 from rfl, checkG7Range_add, show 1655 + 8 = 1663 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 1647 40 = true := by rw [show (40 : ℕ) = 8 + 32 from rfl, checkG7Range_add, show 1647 + 8 = 1655 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 1639 48 = true := by rw [show (48 : ℕ) = 8 + 40 from rfl, checkG7Range_add, show 1639 + 8 = 1647 from rfl, h1, s2]; rfl
  rw [show (56 : ℕ) = 8 + 48 from rfl, checkG7Range_add, show 1631 + 8 = 1639 from rfl, h0, s1]
  rfl

end CubicGirth
