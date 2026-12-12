module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_ok : checkG7Range 3112 39 = true := by
  have h0 : checkG7Range 3112 8 = true := by decide
  have h1 : checkG7Range 3120 8 = true := by decide
  have h2 : checkG7Range 3128 8 = true := by decide
  have h3 : checkG7Range 3136 8 = true := by decide
  have h4 : checkG7Range 3144 7 = true := by decide
  have s3 : checkG7Range 3136 15 = true := by rw [show (15 : ℕ) = 8 + 7 from rfl, checkG7Range_add, show 3136 + 8 = 3144 from rfl, h3, h4]; rfl
  have s2 : checkG7Range 3128 23 = true := by rw [show (23 : ℕ) = 8 + 15 from rfl, checkG7Range_add, show 3128 + 8 = 3136 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 3120 31 = true := by rw [show (31 : ℕ) = 8 + 23 from rfl, checkG7Range_add, show 3120 + 8 = 3128 from rfl, h1, s2]; rfl
  rw [show (39 : ℕ) = 8 + 31 from rfl, checkG7Range_add, show 3112 + 8 = 3120 from rfl, h0, s1]
  rfl

end CubicGirth
