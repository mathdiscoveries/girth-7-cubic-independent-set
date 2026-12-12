module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_ok : checkG7Range 3865 36 = true := by
  have h0 : checkG7Range 3865 8 = true := by decide
  have h1 : checkG7Range 3873 8 = true := by decide
  have h2 : checkG7Range 3881 8 = true := by decide
  have h3 : checkG7Range 3889 8 = true := by decide
  have h4 : checkG7Range 3897 4 = true := by decide
  have s3 : checkG7Range 3889 12 = true := by rw [show (12 : ℕ) = 8 + 4 from rfl, checkG7Range_add, show 3889 + 8 = 3897 from rfl, h3, h4]; rfl
  have s2 : checkG7Range 3881 20 = true := by rw [show (20 : ℕ) = 8 + 12 from rfl, checkG7Range_add, show 3881 + 8 = 3889 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 3873 28 = true := by rw [show (28 : ℕ) = 8 + 20 from rfl, checkG7Range_add, show 3873 + 8 = 3881 from rfl, h1, s2]; rfl
  rw [show (36 : ℕ) = 8 + 28 from rfl, checkG7Range_add, show 3865 + 8 = 3873 from rfl, h0, s1]
  rfl

end CubicGirth
