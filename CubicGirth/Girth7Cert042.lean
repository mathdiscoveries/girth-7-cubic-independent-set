module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard042_ok : checkG7Range 2475 43 = true := by
  have h0 : checkG7Range 2475 8 = true := by decide
  have h1 : checkG7Range 2483 8 = true := by decide
  have h2 : checkG7Range 2491 8 = true := by decide
  have h3 : checkG7Range 2499 8 = true := by decide
  have h4 : checkG7Range 2507 8 = true := by decide
  have h5 : checkG7Range 2515 3 = true := by decide
  have s4 : checkG7Range 2507 11 = true := by rw [show (11 : ℕ) = 8 + 3 from rfl, checkG7Range_add, show 2507 + 8 = 2515 from rfl, h4, h5]; rfl
  have s3 : checkG7Range 2499 19 = true := by rw [show (19 : ℕ) = 8 + 11 from rfl, checkG7Range_add, show 2499 + 8 = 2507 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 2491 27 = true := by rw [show (27 : ℕ) = 8 + 19 from rfl, checkG7Range_add, show 2491 + 8 = 2499 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 2483 35 = true := by rw [show (35 : ℕ) = 8 + 27 from rfl, checkG7Range_add, show 2483 + 8 = 2491 from rfl, h1, s2]; rfl
  rw [show (43 : ℕ) = 8 + 35 from rfl, checkG7Range_add, show 2475 + 8 = 2483 from rfl, h0, s1]
  rfl

end CubicGirth
