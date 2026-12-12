module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_ok : checkG7Range 4037 33 = true := by
  have h0 : checkG7Range 4037 8 = true := by decide
  have h1 : checkG7Range 4045 8 = true := by decide
  have h2 : checkG7Range 4053 8 = true := by decide
  have h3 : checkG7Range 4061 8 = true := by decide
  have h4 : checkG7Range 4069 1 = true := by decide
  have s3 : checkG7Range 4061 9 = true := by rw [show (9 : ℕ) = 8 + 1 from rfl, checkG7Range_add, show 4061 + 8 = 4069 from rfl, h3, h4]; rfl
  have s2 : checkG7Range 4053 17 = true := by rw [show (17 : ℕ) = 8 + 9 from rfl, checkG7Range_add, show 4053 + 8 = 4061 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 4045 25 = true := by rw [show (25 : ℕ) = 8 + 17 from rfl, checkG7Range_add, show 4045 + 8 = 4053 from rfl, h1, s2]; rfl
  rw [show (33 : ℕ) = 8 + 25 from rfl, checkG7Range_add, show 4037 + 8 = 4045 from rfl, h0, s1]
  rfl

end CubicGirth
