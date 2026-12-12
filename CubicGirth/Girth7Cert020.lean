module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard020_ok : checkG7Range 1297 57 = true := by
  have h0 : checkG7Range 1297 8 = true := by decide
  have h1 : checkG7Range 1305 8 = true := by decide
  have h2 : checkG7Range 1313 8 = true := by decide
  have h3 : checkG7Range 1321 8 = true := by decide
  have h4 : checkG7Range 1329 8 = true := by decide
  have h5 : checkG7Range 1337 8 = true := by decide
  have h6 : checkG7Range 1345 8 = true := by decide
  have h7 : checkG7Range 1353 1 = true := by decide
  have s6 : checkG7Range 1345 9 = true := by rw [show (9 : ℕ) = 8 + 1 from rfl, checkG7Range_add, show 1345 + 8 = 1353 from rfl, h6, h7]; rfl
  have s5 : checkG7Range 1337 17 = true := by rw [show (17 : ℕ) = 8 + 9 from rfl, checkG7Range_add, show 1337 + 8 = 1345 from rfl, h5, s6]; rfl
  have s4 : checkG7Range 1329 25 = true := by rw [show (25 : ℕ) = 8 + 17 from rfl, checkG7Range_add, show 1329 + 8 = 1337 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 1321 33 = true := by rw [show (33 : ℕ) = 8 + 25 from rfl, checkG7Range_add, show 1321 + 8 = 1329 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 1313 41 = true := by rw [show (41 : ℕ) = 8 + 33 from rfl, checkG7Range_add, show 1313 + 8 = 1321 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 1305 49 = true := by rw [show (49 : ℕ) = 8 + 41 from rfl, checkG7Range_add, show 1305 + 8 = 1313 from rfl, h1, s2]; rfl
  rw [show (57 : ℕ) = 8 + 49 from rfl, checkG7Range_add, show 1297 + 8 = 1305 from rfl, h0, s1]
  rfl

end CubicGirth
