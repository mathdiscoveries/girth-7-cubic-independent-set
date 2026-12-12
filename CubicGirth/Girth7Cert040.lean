module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard040_ok : checkG7Range 2382 48 = true := by
  have h0 : checkG7Range 2382 8 = true := by decide
  have h1 : checkG7Range 2390 8 = true := by decide
  have h2 : checkG7Range 2398 8 = true := by decide
  have h3 : checkG7Range 2406 8 = true := by decide
  have h4 : checkG7Range 2414 8 = true := by decide
  have h5 : checkG7Range 2422 8 = true := by decide
  have s4 : checkG7Range 2414 16 = true := by rw [show (16 : ℕ) = 8 + 8 from rfl, checkG7Range_add, show 2414 + 8 = 2422 from rfl, h4, h5]; rfl
  have s3 : checkG7Range 2406 24 = true := by rw [show (24 : ℕ) = 8 + 16 from rfl, checkG7Range_add, show 2406 + 8 = 2414 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 2398 32 = true := by rw [show (32 : ℕ) = 8 + 24 from rfl, checkG7Range_add, show 2398 + 8 = 2406 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 2390 40 = true := by rw [show (40 : ℕ) = 8 + 32 from rfl, checkG7Range_add, show 2390 + 8 = 2398 from rfl, h1, s2]; rfl
  rw [show (48 : ℕ) = 8 + 40 from rfl, checkG7Range_add, show 2382 + 8 = 2390 from rfl, h0, s1]
  rfl

end CubicGirth
