module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard069_ok : checkG7Range 3636 44 = true := by
  have h0 : checkG7Range 3636 8 = true := by decide
  have h1 : checkG7Range 3644 8 = true := by decide
  have h2 : checkG7Range 3652 8 = true := by decide
  have h3 : checkG7Range 3660 8 = true := by decide
  have h4 : checkG7Range 3668 8 = true := by decide
  have h5 : checkG7Range 3676 4 = true := by decide
  have s4 : checkG7Range 3668 12 = true := by rw [show (12 : ℕ) = 8 + 4 from rfl, checkG7Range_add, show 3668 + 8 = 3676 from rfl, h4, h5]; rfl
  have s3 : checkG7Range 3660 20 = true := by rw [show (20 : ℕ) = 8 + 12 from rfl, checkG7Range_add, show 3660 + 8 = 3668 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 3652 28 = true := by rw [show (28 : ℕ) = 8 + 20 from rfl, checkG7Range_add, show 3652 + 8 = 3660 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 3644 36 = true := by rw [show (36 : ℕ) = 8 + 28 from rfl, checkG7Range_add, show 3644 + 8 = 3652 from rfl, h1, s2]; rfl
  rw [show (44 : ℕ) = 8 + 36 from rfl, checkG7Range_add, show 3636 + 8 = 3644 from rfl, h0, s1]
  rfl

end CubicGirth
