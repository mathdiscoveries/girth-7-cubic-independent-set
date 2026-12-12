module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard001_ok : checkG7Range 71 70 = true := by
  have h0 : checkG7Range 71 8 = true := by decide
  have h1 : checkG7Range 79 8 = true := by decide
  have h2 : checkG7Range 87 8 = true := by decide
  have h3 : checkG7Range 95 8 = true := by decide
  have h4 : checkG7Range 103 8 = true := by decide
  have h5 : checkG7Range 111 8 = true := by decide
  have h6 : checkG7Range 119 8 = true := by decide
  have h7 : checkG7Range 127 8 = true := by decide
  have h8 : checkG7Range 135 6 = true := by decide
  have s7 : checkG7Range 127 14 = true := by rw [show (14 : ℕ) = 8 + 6 from rfl, checkG7Range_add, show 127 + 8 = 135 from rfl, h7, h8]; rfl
  have s6 : checkG7Range 119 22 = true := by rw [show (22 : ℕ) = 8 + 14 from rfl, checkG7Range_add, show 119 + 8 = 127 from rfl, h6, s7]; rfl
  have s5 : checkG7Range 111 30 = true := by rw [show (30 : ℕ) = 8 + 22 from rfl, checkG7Range_add, show 111 + 8 = 119 from rfl, h5, s6]; rfl
  have s4 : checkG7Range 103 38 = true := by rw [show (38 : ℕ) = 8 + 30 from rfl, checkG7Range_add, show 103 + 8 = 111 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 95 46 = true := by rw [show (46 : ℕ) = 8 + 38 from rfl, checkG7Range_add, show 95 + 8 = 103 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 87 54 = true := by rw [show (54 : ℕ) = 8 + 46 from rfl, checkG7Range_add, show 87 + 8 = 95 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 79 62 = true := by rw [show (62 : ℕ) = 8 + 54 from rfl, checkG7Range_add, show 79 + 8 = 87 from rfl, h1, s2]; rfl
  rw [show (70 : ℕ) = 8 + 62 from rfl, checkG7Range_add, show 71 + 8 = 79 from rfl, h0, s1]
  rfl

end CubicGirth
