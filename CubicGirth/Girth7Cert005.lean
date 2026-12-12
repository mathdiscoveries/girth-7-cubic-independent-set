module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard005_ok : checkG7Range 346 68 = true := by
  have h0 : checkG7Range 346 8 = true := by decide
  have h1 : checkG7Range 354 8 = true := by decide
  have h2 : checkG7Range 362 8 = true := by decide
  have h3 : checkG7Range 370 8 = true := by decide
  have h4 : checkG7Range 378 8 = true := by decide
  have h5 : checkG7Range 386 8 = true := by decide
  have h6 : checkG7Range 394 8 = true := by decide
  have h7 : checkG7Range 402 8 = true := by decide
  have h8 : checkG7Range 410 4 = true := by decide
  have s7 : checkG7Range 402 12 = true := by rw [show (12 : ℕ) = 8 + 4 from rfl, checkG7Range_add, show 402 + 8 = 410 from rfl, h7, h8]; rfl
  have s6 : checkG7Range 394 20 = true := by rw [show (20 : ℕ) = 8 + 12 from rfl, checkG7Range_add, show 394 + 8 = 402 from rfl, h6, s7]; rfl
  have s5 : checkG7Range 386 28 = true := by rw [show (28 : ℕ) = 8 + 20 from rfl, checkG7Range_add, show 386 + 8 = 394 from rfl, h5, s6]; rfl
  have s4 : checkG7Range 378 36 = true := by rw [show (36 : ℕ) = 8 + 28 from rfl, checkG7Range_add, show 378 + 8 = 386 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 370 44 = true := by rw [show (44 : ℕ) = 8 + 36 from rfl, checkG7Range_add, show 370 + 8 = 378 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 362 52 = true := by rw [show (52 : ℕ) = 8 + 44 from rfl, checkG7Range_add, show 362 + 8 = 370 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 354 60 = true := by rw [show (60 : ℕ) = 8 + 52 from rfl, checkG7Range_add, show 354 + 8 = 362 from rfl, h1, s2]; rfl
  rw [show (68 : ℕ) = 8 + 60 from rfl, checkG7Range_add, show 346 + 8 = 354 from rfl, h0, s1]
  rfl

end CubicGirth
