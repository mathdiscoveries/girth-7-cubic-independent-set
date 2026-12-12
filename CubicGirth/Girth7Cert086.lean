module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_ok : checkG7Range 4220 33 = true := by
  have h0 : checkG7Range 4220 8 = true := by decide
  have h1 : checkG7Range 4228 8 = true := by decide
  have h2 : checkG7Range 4236 8 = true := by decide
  have h3 : checkG7Range 4244 8 = true := by decide
  have h4 : checkG7Range 4252 1 = true := by decide
  have s3 : checkG7Range 4244 9 = true := by rw [show (9 : ℕ) = 8 + 1 from rfl, checkG7Range_add, show 4244 + 8 = 4252 from rfl, h3, h4]; rfl
  have s2 : checkG7Range 4236 17 = true := by rw [show (17 : ℕ) = 8 + 9 from rfl, checkG7Range_add, show 4236 + 8 = 4244 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 4228 25 = true := by rw [show (25 : ℕ) = 8 + 17 from rfl, checkG7Range_add, show 4228 + 8 = 4236 from rfl, h1, s2]; rfl
  rw [show (33 : ℕ) = 8 + 25 from rfl, checkG7Range_add, show 4220 + 8 = 4228 from rfl, h0, s1]
  rfl

end CubicGirth
