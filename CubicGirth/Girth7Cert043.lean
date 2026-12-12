module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard043_ok : checkG7Range 2518 51 = true := by
  have h0 : checkG7Range 2518 8 = true := by decide
  have h1 : checkG7Range 2526 8 = true := by decide
  have h2 : checkG7Range 2534 8 = true := by decide
  have h3 : checkG7Range 2542 8 = true := by decide
  have h4 : checkG7Range 2550 8 = true := by decide
  have h5 : checkG7Range 2558 8 = true := by decide
  have h6 : checkG7Range 2566 3 = true := by decide
  have s5 : checkG7Range 2558 11 = true := by rw [show (11 : ℕ) = 8 + 3 from rfl, checkG7Range_add, show 2558 + 8 = 2566 from rfl, h5, h6]; rfl
  have s4 : checkG7Range 2550 19 = true := by rw [show (19 : ℕ) = 8 + 11 from rfl, checkG7Range_add, show 2550 + 8 = 2558 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 2542 27 = true := by rw [show (27 : ℕ) = 8 + 19 from rfl, checkG7Range_add, show 2542 + 8 = 2550 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 2534 35 = true := by rw [show (35 : ℕ) = 8 + 27 from rfl, checkG7Range_add, show 2534 + 8 = 2542 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 2526 43 = true := by rw [show (43 : ℕ) = 8 + 35 from rfl, checkG7Range_add, show 2526 + 8 = 2534 from rfl, h1, s2]; rfl
  rw [show (51 : ℕ) = 8 + 43 from rfl, checkG7Range_add, show 2518 + 8 = 2526 from rfl, h0, s1]
  rfl

end CubicGirth
