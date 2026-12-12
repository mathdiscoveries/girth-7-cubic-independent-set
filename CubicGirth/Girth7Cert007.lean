module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard007_ok : checkG7Range 482 67 = true := by
  have h0 : checkG7Range 482 8 = true := by decide
  have h1 : checkG7Range 490 8 = true := by decide
  have h2 : checkG7Range 498 8 = true := by decide
  have h3 : checkG7Range 506 8 = true := by decide
  have h4 : checkG7Range 514 8 = true := by decide
  have h5 : checkG7Range 522 8 = true := by decide
  have h6 : checkG7Range 530 8 = true := by decide
  have h7 : checkG7Range 538 8 = true := by decide
  have h8 : checkG7Range 546 3 = true := by decide
  have s7 : checkG7Range 538 11 = true := by rw [show (11 : ℕ) = 8 + 3 from rfl, checkG7Range_add, show 538 + 8 = 546 from rfl, h7, h8]; rfl
  have s6 : checkG7Range 530 19 = true := by rw [show (19 : ℕ) = 8 + 11 from rfl, checkG7Range_add, show 530 + 8 = 538 from rfl, h6, s7]; rfl
  have s5 : checkG7Range 522 27 = true := by rw [show (27 : ℕ) = 8 + 19 from rfl, checkG7Range_add, show 522 + 8 = 530 from rfl, h5, s6]; rfl
  have s4 : checkG7Range 514 35 = true := by rw [show (35 : ℕ) = 8 + 27 from rfl, checkG7Range_add, show 514 + 8 = 522 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 506 43 = true := by rw [show (43 : ℕ) = 8 + 35 from rfl, checkG7Range_add, show 506 + 8 = 514 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 498 51 = true := by rw [show (51 : ℕ) = 8 + 43 from rfl, checkG7Range_add, show 498 + 8 = 506 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 490 59 = true := by rw [show (59 : ℕ) = 8 + 51 from rfl, checkG7Range_add, show 490 + 8 = 498 from rfl, h1, s2]; rfl
  rw [show (67 : ℕ) = 8 + 59 from rfl, checkG7Range_add, show 482 + 8 = 490 from rfl, h0, s1]
  rfl

end CubicGirth
