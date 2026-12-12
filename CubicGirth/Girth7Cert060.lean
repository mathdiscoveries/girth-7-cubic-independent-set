module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard060_ok : checkG7Range 3277 44 = true := by
  have h0 : checkG7Range 3277 8 = true := by decide
  have h1 : checkG7Range 3285 8 = true := by decide
  have h2 : checkG7Range 3293 8 = true := by decide
  have h3 : checkG7Range 3301 8 = true := by decide
  have h4 : checkG7Range 3309 8 = true := by decide
  have h5 : checkG7Range 3317 4 = true := by decide
  have s4 : checkG7Range 3309 12 = true := by rw [show (12 : ℕ) = 8 + 4 from rfl, checkG7Range_add, show 3309 + 8 = 3317 from rfl, h4, h5]; rfl
  have s3 : checkG7Range 3301 20 = true := by rw [show (20 : ℕ) = 8 + 12 from rfl, checkG7Range_add, show 3301 + 8 = 3309 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 3293 28 = true := by rw [show (28 : ℕ) = 8 + 20 from rfl, checkG7Range_add, show 3293 + 8 = 3301 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 3285 36 = true := by rw [show (36 : ℕ) = 8 + 28 from rfl, checkG7Range_add, show 3285 + 8 = 3293 from rfl, h1, s2]; rfl
  rw [show (44 : ℕ) = 8 + 36 from rfl, checkG7Range_add, show 3277 + 8 = 3285 from rfl, h0, s1]
  rfl

end CubicGirth
