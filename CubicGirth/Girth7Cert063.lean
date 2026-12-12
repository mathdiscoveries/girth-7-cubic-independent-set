module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard063_ok : checkG7Range 3409 42 = true := by
  have h0 : checkG7Range 3409 8 = true := by decide
  have h1 : checkG7Range 3417 8 = true := by decide
  have h2 : checkG7Range 3425 8 = true := by decide
  have h3 : checkG7Range 3433 8 = true := by decide
  have h4 : checkG7Range 3441 8 = true := by decide
  have h5 : checkG7Range 3449 2 = true := by decide
  have s4 : checkG7Range 3441 10 = true := by rw [show (10 : ℕ) = 8 + 2 from rfl, checkG7Range_add, show 3441 + 8 = 3449 from rfl, h4, h5]; rfl
  have s3 : checkG7Range 3433 18 = true := by rw [show (18 : ℕ) = 8 + 10 from rfl, checkG7Range_add, show 3433 + 8 = 3441 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 3425 26 = true := by rw [show (26 : ℕ) = 8 + 18 from rfl, checkG7Range_add, show 3425 + 8 = 3433 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 3417 34 = true := by rw [show (34 : ℕ) = 8 + 26 from rfl, checkG7Range_add, show 3417 + 8 = 3425 from rfl, h1, s2]; rfl
  rw [show (42 : ℕ) = 8 + 34 from rfl, checkG7Range_add, show 3409 + 8 = 3417 from rfl, h0, s1]
  rfl

end CubicGirth
