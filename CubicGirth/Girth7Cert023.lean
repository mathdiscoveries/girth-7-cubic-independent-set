module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard023_ok : checkG7Range 1465 54 = true := by
  have h0 : checkG7Range 1465 8 = true := by decide
  have h1 : checkG7Range 1473 8 = true := by decide
  have h2 : checkG7Range 1481 8 = true := by decide
  have h3 : checkG7Range 1489 8 = true := by decide
  have h4 : checkG7Range 1497 8 = true := by decide
  have h5 : checkG7Range 1505 8 = true := by decide
  have h6 : checkG7Range 1513 6 = true := by decide
  have s5 : checkG7Range 1505 14 = true := by rw [show (14 : ℕ) = 8 + 6 from rfl, checkG7Range_add, show 1505 + 8 = 1513 from rfl, h5, h6]; rfl
  have s4 : checkG7Range 1497 22 = true := by rw [show (22 : ℕ) = 8 + 14 from rfl, checkG7Range_add, show 1497 + 8 = 1505 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 1489 30 = true := by rw [show (30 : ℕ) = 8 + 22 from rfl, checkG7Range_add, show 1489 + 8 = 1497 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 1481 38 = true := by rw [show (38 : ℕ) = 8 + 30 from rfl, checkG7Range_add, show 1481 + 8 = 1489 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 1473 46 = true := by rw [show (46 : ℕ) = 8 + 38 from rfl, checkG7Range_add, show 1473 + 8 = 1481 from rfl, h1, s2]; rfl
  rw [show (54 : ℕ) = 8 + 46 from rfl, checkG7Range_add, show 1465 + 8 = 1473 from rfl, h0, s1]
  rfl

end CubicGirth
