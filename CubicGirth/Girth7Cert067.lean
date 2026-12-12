module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_ok : checkG7Range 3566 35 = true := by
  have h0 : checkG7Range 3566 8 = true := by decide
  have h1 : checkG7Range 3574 8 = true := by decide
  have h2 : checkG7Range 3582 8 = true := by decide
  have h3 : checkG7Range 3590 8 = true := by decide
  have h4 : checkG7Range 3598 3 = true := by decide
  have s3 : checkG7Range 3590 11 = true := by rw [show (11 : ℕ) = 8 + 3 from rfl, checkG7Range_add, show 3590 + 8 = 3598 from rfl, h3, h4]; rfl
  have s2 : checkG7Range 3582 19 = true := by rw [show (19 : ℕ) = 8 + 11 from rfl, checkG7Range_add, show 3582 + 8 = 3590 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 3574 27 = true := by rw [show (27 : ℕ) = 8 + 19 from rfl, checkG7Range_add, show 3574 + 8 = 3582 from rfl, h1, s2]; rfl
  rw [show (35 : ℕ) = 8 + 27 from rfl, checkG7Range_add, show 3566 + 8 = 3574 from rfl, h0, s1]
  rfl

end CubicGirth
