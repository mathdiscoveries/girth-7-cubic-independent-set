module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard012_ok : checkG7Range 802 62 = true := by
  have h0 : checkG7Range 802 8 = true := by decide
  have h1 : checkG7Range 810 8 = true := by decide
  have h2 : checkG7Range 818 8 = true := by decide
  have h3 : checkG7Range 826 8 = true := by decide
  have h4 : checkG7Range 834 8 = true := by decide
  have h5 : checkG7Range 842 8 = true := by decide
  have h6 : checkG7Range 850 8 = true := by decide
  have h7 : checkG7Range 858 6 = true := by decide
  have s6 : checkG7Range 850 14 = true := by rw [show (14 : ℕ) = 8 + 6 from rfl, checkG7Range_add, show 850 + 8 = 858 from rfl, h6, h7]; rfl
  have s5 : checkG7Range 842 22 = true := by rw [show (22 : ℕ) = 8 + 14 from rfl, checkG7Range_add, show 842 + 8 = 850 from rfl, h5, s6]; rfl
  have s4 : checkG7Range 834 30 = true := by rw [show (30 : ℕ) = 8 + 22 from rfl, checkG7Range_add, show 834 + 8 = 842 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 826 38 = true := by rw [show (38 : ℕ) = 8 + 30 from rfl, checkG7Range_add, show 826 + 8 = 834 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 818 46 = true := by rw [show (46 : ℕ) = 8 + 38 from rfl, checkG7Range_add, show 818 + 8 = 826 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 810 54 = true := by rw [show (54 : ℕ) = 8 + 46 from rfl, checkG7Range_add, show 810 + 8 = 818 from rfl, h1, s2]; rfl
  rw [show (62 : ℕ) = 8 + 54 from rfl, checkG7Range_add, show 802 + 8 = 810 from rfl, h0, s1]
  rfl

end CubicGirth
