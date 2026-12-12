module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard022_ok : checkG7Range 1409 56 = true := by
  have h0 : checkG7Range 1409 8 = true := by decide
  have h1 : checkG7Range 1417 8 = true := by decide
  have h2 : checkG7Range 1425 8 = true := by decide
  have h3 : checkG7Range 1433 8 = true := by decide
  have h4 : checkG7Range 1441 8 = true := by decide
  have h5 : checkG7Range 1449 8 = true := by decide
  have h6 : checkG7Range 1457 8 = true := by decide
  have s5 : checkG7Range 1449 16 = true := by rw [show (16 : ℕ) = 8 + 8 from rfl, checkG7Range_add, show 1449 + 8 = 1457 from rfl, h5, h6]; rfl
  have s4 : checkG7Range 1441 24 = true := by rw [show (24 : ℕ) = 8 + 16 from rfl, checkG7Range_add, show 1441 + 8 = 1449 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 1433 32 = true := by rw [show (32 : ℕ) = 8 + 24 from rfl, checkG7Range_add, show 1433 + 8 = 1441 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 1425 40 = true := by rw [show (40 : ℕ) = 8 + 32 from rfl, checkG7Range_add, show 1425 + 8 = 1433 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 1417 48 = true := by rw [show (48 : ℕ) = 8 + 40 from rfl, checkG7Range_add, show 1417 + 8 = 1425 from rfl, h1, s2]; rfl
  rw [show (56 : ℕ) = 8 + 48 from rfl, checkG7Range_add, show 1409 + 8 = 1417 from rfl, h0, s1]
  rfl

end CubicGirth
