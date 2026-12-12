module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_ok : checkG7Range 3901 35 = true := by
  have h0 : checkG7Range 3901 8 = true := by decide
  have h1 : checkG7Range 3909 8 = true := by decide
  have h2 : checkG7Range 3917 8 = true := by decide
  have h3 : checkG7Range 3925 8 = true := by decide
  have h4 : checkG7Range 3933 3 = true := by decide
  have s3 : checkG7Range 3925 11 = true := by rw [show (11 : ℕ) = 8 + 3 from rfl, checkG7Range_add, show 3925 + 8 = 3933 from rfl, h3, h4]; rfl
  have s2 : checkG7Range 3917 19 = true := by rw [show (19 : ℕ) = 8 + 11 from rfl, checkG7Range_add, show 3917 + 8 = 3925 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 3909 27 = true := by rw [show (27 : ℕ) = 8 + 19 from rfl, checkG7Range_add, show 3909 + 8 = 3917 from rfl, h1, s2]; rfl
  rw [show (35 : ℕ) = 8 + 27 from rfl, checkG7Range_add, show 3901 + 8 = 3909 from rfl, h0, s1]
  rfl

end CubicGirth
