module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard019_ok : checkG7Range 1240 57 = true := by
  have h0 : checkG7Range 1240 8 = true := by decide
  have h1 : checkG7Range 1248 8 = true := by decide
  have h2 : checkG7Range 1256 8 = true := by decide
  have h3 : checkG7Range 1264 8 = true := by decide
  have h4 : checkG7Range 1272 8 = true := by decide
  have h5 : checkG7Range 1280 8 = true := by decide
  have h6 : checkG7Range 1288 8 = true := by decide
  have h7 : checkG7Range 1296 1 = true := by decide
  have s6 : checkG7Range 1288 9 = true := by rw [show (9 : ℕ) = 8 + 1 from rfl, checkG7Range_add, show 1288 + 8 = 1296 from rfl, h6, h7]; rfl
  have s5 : checkG7Range 1280 17 = true := by rw [show (17 : ℕ) = 8 + 9 from rfl, checkG7Range_add, show 1280 + 8 = 1288 from rfl, h5, s6]; rfl
  have s4 : checkG7Range 1272 25 = true := by rw [show (25 : ℕ) = 8 + 17 from rfl, checkG7Range_add, show 1272 + 8 = 1280 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 1264 33 = true := by rw [show (33 : ℕ) = 8 + 25 from rfl, checkG7Range_add, show 1264 + 8 = 1272 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 1256 41 = true := by rw [show (41 : ℕ) = 8 + 33 from rfl, checkG7Range_add, show 1256 + 8 = 1264 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 1248 49 = true := by rw [show (49 : ℕ) = 8 + 41 from rfl, checkG7Range_add, show 1248 + 8 = 1256 from rfl, h1, s2]; rfl
  rw [show (57 : ℕ) = 8 + 49 from rfl, checkG7Range_add, show 1240 + 8 = 1248 from rfl, h0, s1]
  rfl

end CubicGirth
