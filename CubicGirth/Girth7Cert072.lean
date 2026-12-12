module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard072_ok : checkG7Range 3752 40 = true := by
  have h0 : checkG7Range 3752 8 = true := by decide
  have h1 : checkG7Range 3760 8 = true := by decide
  have h2 : checkG7Range 3768 8 = true := by decide
  have h3 : checkG7Range 3776 8 = true := by decide
  have h4 : checkG7Range 3784 8 = true := by decide
  have s3 : checkG7Range 3776 16 = true := by rw [show (16 : ℕ) = 8 + 8 from rfl, checkG7Range_add, show 3776 + 8 = 3784 from rfl, h3, h4]; rfl
  have s2 : checkG7Range 3768 24 = true := by rw [show (24 : ℕ) = 8 + 16 from rfl, checkG7Range_add, show 3768 + 8 = 3776 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 3760 32 = true := by rw [show (32 : ℕ) = 8 + 24 from rfl, checkG7Range_add, show 3760 + 8 = 3768 from rfl, h1, s2]; rfl
  rw [show (40 : ℕ) = 8 + 32 from rfl, checkG7Range_add, show 3752 + 8 = 3760 from rfl, h0, s1]
  rfl

end CubicGirth
