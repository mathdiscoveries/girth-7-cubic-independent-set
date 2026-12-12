module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard074_ok : checkG7Range 3827 38 = true := by
  have h0 : checkG7Range 3827 8 = true := by decide
  have h1 : checkG7Range 3835 8 = true := by decide
  have h2 : checkG7Range 3843 8 = true := by decide
  have h3 : checkG7Range 3851 8 = true := by decide
  have h4 : checkG7Range 3859 6 = true := by decide
  have s3 : checkG7Range 3851 14 = true := by rw [show (14 : ℕ) = 8 + 6 from rfl, checkG7Range_add, show 3851 + 8 = 3859 from rfl, h3, h4]; rfl
  have s2 : checkG7Range 3843 22 = true := by rw [show (22 : ℕ) = 8 + 14 from rfl, checkG7Range_add, show 3843 + 8 = 3851 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 3835 30 = true := by rw [show (30 : ℕ) = 8 + 22 from rfl, checkG7Range_add, show 3835 + 8 = 3843 from rfl, h1, s2]; rfl
  rw [show (38 : ℕ) = 8 + 30 from rfl, checkG7Range_add, show 3827 + 8 = 3835 from rfl, h0, s1]
  rfl

end CubicGirth
