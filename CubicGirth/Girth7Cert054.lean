module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard054_ok : checkG7Range 3029 43 = true := by
  have h0 : checkG7Range 3029 8 = true := by decide
  have h1 : checkG7Range 3037 8 = true := by decide
  have h2 : checkG7Range 3045 8 = true := by decide
  have h3 : checkG7Range 3053 8 = true := by decide
  have h4 : checkG7Range 3061 8 = true := by decide
  have h5 : checkG7Range 3069 3 = true := by decide
  have s4 : checkG7Range 3061 11 = true := by rw [show (11 : ℕ) = 8 + 3 from rfl, checkG7Range_add, show 3061 + 8 = 3069 from rfl, h4, h5]; rfl
  have s3 : checkG7Range 3053 19 = true := by rw [show (19 : ℕ) = 8 + 11 from rfl, checkG7Range_add, show 3053 + 8 = 3061 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 3045 27 = true := by rw [show (27 : ℕ) = 8 + 19 from rfl, checkG7Range_add, show 3045 + 8 = 3053 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 3037 35 = true := by rw [show (35 : ℕ) = 8 + 27 from rfl, checkG7Range_add, show 3037 + 8 = 3045 from rfl, h1, s2]; rfl
  rw [show (43 : ℕ) = 8 + 35 from rfl, checkG7Range_add, show 3029 + 8 = 3037 from rfl, h0, s1]
  rfl

end CubicGirth
