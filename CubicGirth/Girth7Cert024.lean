module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard024_ok : checkG7Range 1519 55 = true := by
  have h0 : checkG7Range 1519 8 = true := by decide
  have h1 : checkG7Range 1527 8 = true := by decide
  have h2 : checkG7Range 1535 8 = true := by decide
  have h3 : checkG7Range 1543 8 = true := by decide
  have h4 : checkG7Range 1551 8 = true := by decide
  have h5 : checkG7Range 1559 8 = true := by decide
  have h6 : checkG7Range 1567 7 = true := by decide
  have s5 : checkG7Range 1559 15 = true := by rw [show (15 : ℕ) = 8 + 7 from rfl, checkG7Range_add, show 1559 + 8 = 1567 from rfl, h5, h6]; rfl
  have s4 : checkG7Range 1551 23 = true := by rw [show (23 : ℕ) = 8 + 15 from rfl, checkG7Range_add, show 1551 + 8 = 1559 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 1543 31 = true := by rw [show (31 : ℕ) = 8 + 23 from rfl, checkG7Range_add, show 1543 + 8 = 1551 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 1535 39 = true := by rw [show (39 : ℕ) = 8 + 31 from rfl, checkG7Range_add, show 1535 + 8 = 1543 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 1527 47 = true := by rw [show (47 : ℕ) = 8 + 39 from rfl, checkG7Range_add, show 1527 + 8 = 1535 from rfl, h1, s2]; rfl
  rw [show (55 : ℕ) = 8 + 47 from rfl, checkG7Range_add, show 1519 + 8 = 1527 from rfl, h0, s1]
  rfl

end CubicGirth
