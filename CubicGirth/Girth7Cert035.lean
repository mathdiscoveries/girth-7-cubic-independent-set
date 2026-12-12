module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard035_ok : checkG7Range 2119 54 = true := by
  have h0 : checkG7Range 2119 8 = true := by decide
  have h1 : checkG7Range 2127 8 = true := by decide
  have h2 : checkG7Range 2135 8 = true := by decide
  have h3 : checkG7Range 2143 8 = true := by decide
  have h4 : checkG7Range 2151 8 = true := by decide
  have h5 : checkG7Range 2159 8 = true := by decide
  have h6 : checkG7Range 2167 6 = true := by decide
  have s5 : checkG7Range 2159 14 = true := by rw [show (14 : ℕ) = 8 + 6 from rfl, checkG7Range_add, show 2159 + 8 = 2167 from rfl, h5, h6]; rfl
  have s4 : checkG7Range 2151 22 = true := by rw [show (22 : ℕ) = 8 + 14 from rfl, checkG7Range_add, show 2151 + 8 = 2159 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 2143 30 = true := by rw [show (30 : ℕ) = 8 + 22 from rfl, checkG7Range_add, show 2143 + 8 = 2151 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 2135 38 = true := by rw [show (38 : ℕ) = 8 + 30 from rfl, checkG7Range_add, show 2135 + 8 = 2143 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 2127 46 = true := by rw [show (46 : ℕ) = 8 + 38 from rfl, checkG7Range_add, show 2127 + 8 = 2135 from rfl, h1, s2]; rfl
  rw [show (54 : ℕ) = 8 + 46 from rfl, checkG7Range_add, show 2119 + 8 = 2127 from rfl, h0, s1]
  rfl

end CubicGirth
