module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard058_ok : checkG7Range 3193 42 = true := by
  have h0 : checkG7Range 3193 8 = true := by decide
  have h1 : checkG7Range 3201 8 = true := by decide
  have h2 : checkG7Range 3209 8 = true := by decide
  have h3 : checkG7Range 3217 8 = true := by decide
  have h4 : checkG7Range 3225 8 = true := by decide
  have h5 : checkG7Range 3233 2 = true := by decide
  have s4 : checkG7Range 3225 10 = true := by rw [show (10 : ℕ) = 8 + 2 from rfl, checkG7Range_add, show 3225 + 8 = 3233 from rfl, h4, h5]; rfl
  have s3 : checkG7Range 3217 18 = true := by rw [show (18 : ℕ) = 8 + 10 from rfl, checkG7Range_add, show 3217 + 8 = 3225 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 3209 26 = true := by rw [show (26 : ℕ) = 8 + 18 from rfl, checkG7Range_add, show 3209 + 8 = 3217 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 3201 34 = true := by rw [show (34 : ℕ) = 8 + 26 from rfl, checkG7Range_add, show 3201 + 8 = 3209 from rfl, h1, s2]; rfl
  rw [show (42 : ℕ) = 8 + 34 from rfl, checkG7Range_add, show 3193 + 8 = 3201 from rfl, h0, s1]
  rfl

end CubicGirth
