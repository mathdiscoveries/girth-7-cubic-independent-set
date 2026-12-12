module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard003_ok : checkG7Range 210 68 = true := by
  have h0 : checkG7Range 210 8 = true := by decide
  have h1 : checkG7Range 218 8 = true := by decide
  have h2 : checkG7Range 226 8 = true := by decide
  have h3 : checkG7Range 234 8 = true := by decide
  have h4 : checkG7Range 242 8 = true := by decide
  have h5 : checkG7Range 250 8 = true := by decide
  have h6 : checkG7Range 258 8 = true := by decide
  have h7 : checkG7Range 266 8 = true := by decide
  have h8 : checkG7Range 274 4 = true := by decide
  have s7 : checkG7Range 266 12 = true := by rw [show (12 : ℕ) = 8 + 4 from rfl, checkG7Range_add, show 266 + 8 = 274 from rfl, h7, h8]; rfl
  have s6 : checkG7Range 258 20 = true := by rw [show (20 : ℕ) = 8 + 12 from rfl, checkG7Range_add, show 258 + 8 = 266 from rfl, h6, s7]; rfl
  have s5 : checkG7Range 250 28 = true := by rw [show (28 : ℕ) = 8 + 20 from rfl, checkG7Range_add, show 250 + 8 = 258 from rfl, h5, s6]; rfl
  have s4 : checkG7Range 242 36 = true := by rw [show (36 : ℕ) = 8 + 28 from rfl, checkG7Range_add, show 242 + 8 = 250 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 234 44 = true := by rw [show (44 : ℕ) = 8 + 36 from rfl, checkG7Range_add, show 234 + 8 = 242 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 226 52 = true := by rw [show (52 : ℕ) = 8 + 44 from rfl, checkG7Range_add, show 226 + 8 = 234 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 218 60 = true := by rw [show (60 : ℕ) = 8 + 52 from rfl, checkG7Range_add, show 218 + 8 = 226 from rfl, h1, s2]; rfl
  rw [show (68 : ℕ) = 8 + 60 from rfl, checkG7Range_add, show 210 + 8 = 218 from rfl, h0, s1]
  rfl

end CubicGirth
