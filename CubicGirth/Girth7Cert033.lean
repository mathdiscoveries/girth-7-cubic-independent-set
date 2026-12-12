module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard033_ok : checkG7Range 2016 53 = true := by
  have h0 : checkG7Range 2016 8 = true := by decide
  have h1 : checkG7Range 2024 8 = true := by decide
  have h2 : checkG7Range 2032 8 = true := by decide
  have h3 : checkG7Range 2040 8 = true := by decide
  have h4 : checkG7Range 2048 8 = true := by decide
  have h5 : checkG7Range 2056 8 = true := by decide
  have h6 : checkG7Range 2064 5 = true := by decide
  have s5 : checkG7Range 2056 13 = true := by rw [show (13 : ℕ) = 8 + 5 from rfl, checkG7Range_add, show 2056 + 8 = 2064 from rfl, h5, h6]; rfl
  have s4 : checkG7Range 2048 21 = true := by rw [show (21 : ℕ) = 8 + 13 from rfl, checkG7Range_add, show 2048 + 8 = 2056 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 2040 29 = true := by rw [show (29 : ℕ) = 8 + 21 from rfl, checkG7Range_add, show 2040 + 8 = 2048 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 2032 37 = true := by rw [show (37 : ℕ) = 8 + 29 from rfl, checkG7Range_add, show 2032 + 8 = 2040 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 2024 45 = true := by rw [show (45 : ℕ) = 8 + 37 from rfl, checkG7Range_add, show 2024 + 8 = 2032 from rfl, h1, s2]; rfl
  rw [show (53 : ℕ) = 8 + 45 from rfl, checkG7Range_add, show 2016 + 8 = 2024 from rfl, h0, s1]
  rfl

end CubicGirth
