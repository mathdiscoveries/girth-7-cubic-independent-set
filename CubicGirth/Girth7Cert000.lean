module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard000_ok : checkG7Range 0 71 = true := by
  have h0 : checkG7Range 0 8 = true := by decide
  have h1 : checkG7Range 8 8 = true := by decide
  have h2 : checkG7Range 16 8 = true := by decide
  have h3 : checkG7Range 24 8 = true := by decide
  have h4 : checkG7Range 32 8 = true := by decide
  have h5 : checkG7Range 40 8 = true := by decide
  have h6 : checkG7Range 48 8 = true := by decide
  have h7 : checkG7Range 56 8 = true := by decide
  have h8 : checkG7Range 64 7 = true := by decide
  have s7 : checkG7Range 56 15 = true := by rw [show (15 : ℕ) = 8 + 7 from rfl, checkG7Range_add, show 56 + 8 = 64 from rfl, h7, h8]; rfl
  have s6 : checkG7Range 48 23 = true := by rw [show (23 : ℕ) = 8 + 15 from rfl, checkG7Range_add, show 48 + 8 = 56 from rfl, h6, s7]; rfl
  have s5 : checkG7Range 40 31 = true := by rw [show (31 : ℕ) = 8 + 23 from rfl, checkG7Range_add, show 40 + 8 = 48 from rfl, h5, s6]; rfl
  have s4 : checkG7Range 32 39 = true := by rw [show (39 : ℕ) = 8 + 31 from rfl, checkG7Range_add, show 32 + 8 = 40 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 24 47 = true := by rw [show (47 : ℕ) = 8 + 39 from rfl, checkG7Range_add, show 24 + 8 = 32 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 16 55 = true := by rw [show (55 : ℕ) = 8 + 47 from rfl, checkG7Range_add, show 16 + 8 = 24 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 8 63 = true := by rw [show (63 : ℕ) = 8 + 55 from rfl, checkG7Range_add, show 8 + 8 = 16 from rfl, h1, s2]; rfl
  rw [show (71 : ℕ) = 8 + 63 from rfl, checkG7Range_add, show 0 + 8 = 8 from rfl, h0, s1]
  rfl

end CubicGirth
