module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_ok : checkG7Range 4253 35 = true := by
  have h0 : checkG7Range 4253 8 = true := by decide
  have h1 : checkG7Range 4261 8 = true := by decide
  have h2 : checkG7Range 4269 8 = true := by decide
  have h3 : checkG7Range 4277 8 = true := by decide
  have h4 : checkG7Range 4285 3 = true := by decide
  have s3 : checkG7Range 4277 11 = true := by rw [show (11 : ℕ) = 8 + 3 from rfl, checkG7Range_add, show 4277 + 8 = 4285 from rfl, h3, h4]; rfl
  have s2 : checkG7Range 4269 19 = true := by rw [show (19 : ℕ) = 8 + 11 from rfl, checkG7Range_add, show 4269 + 8 = 4277 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 4261 27 = true := by rw [show (27 : ℕ) = 8 + 19 from rfl, checkG7Range_add, show 4261 + 8 = 4269 from rfl, h1, s2]; rfl
  rw [show (35 : ℕ) = 8 + 27 from rfl, checkG7Range_add, show 4253 + 8 = 4261 from rfl, h0, s1]
  rfl

end CubicGirth
