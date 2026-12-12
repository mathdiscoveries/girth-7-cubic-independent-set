module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_ok : checkG7Range 4288 37 = true := by
  have h0 : checkG7Range 4288 8 = true := by decide
  have h1 : checkG7Range 4296 8 = true := by decide
  have h2 : checkG7Range 4304 8 = true := by decide
  have h3 : checkG7Range 4312 8 = true := by decide
  have h4 : checkG7Range 4320 5 = true := by decide
  have s3 : checkG7Range 4312 13 = true := by rw [show (13 : ℕ) = 8 + 5 from rfl, checkG7Range_add, show 4312 + 8 = 4320 from rfl, h3, h4]; rfl
  have s2 : checkG7Range 4304 21 = true := by rw [show (21 : ℕ) = 8 + 13 from rfl, checkG7Range_add, show 4304 + 8 = 4312 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 4296 29 = true := by rw [show (29 : ℕ) = 8 + 21 from rfl, checkG7Range_add, show 4296 + 8 = 4304 from rfl, h1, s2]; rfl
  rw [show (37 : ℕ) = 8 + 29 from rfl, checkG7Range_add, show 4288 + 8 = 4296 from rfl, h0, s1]
  rfl

end CubicGirth
