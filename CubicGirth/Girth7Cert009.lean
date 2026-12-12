module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard009_ok : checkG7Range 613 63 = true := by
  have h0 : checkG7Range 613 8 = true := by decide
  have h1 : checkG7Range 621 8 = true := by decide
  have h2 : checkG7Range 629 8 = true := by decide
  have h3 : checkG7Range 637 8 = true := by decide
  have h4 : checkG7Range 645 8 = true := by decide
  have h5 : checkG7Range 653 8 = true := by decide
  have h6 : checkG7Range 661 8 = true := by decide
  have h7 : checkG7Range 669 7 = true := by decide
  have s6 : checkG7Range 661 15 = true := by rw [show (15 : ℕ) = 8 + 7 from rfl, checkG7Range_add, show 661 + 8 = 669 from rfl, h6, h7]; rfl
  have s5 : checkG7Range 653 23 = true := by rw [show (23 : ℕ) = 8 + 15 from rfl, checkG7Range_add, show 653 + 8 = 661 from rfl, h5, s6]; rfl
  have s4 : checkG7Range 645 31 = true := by rw [show (31 : ℕ) = 8 + 23 from rfl, checkG7Range_add, show 645 + 8 = 653 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 637 39 = true := by rw [show (39 : ℕ) = 8 + 31 from rfl, checkG7Range_add, show 637 + 8 = 645 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 629 47 = true := by rw [show (47 : ℕ) = 8 + 39 from rfl, checkG7Range_add, show 629 + 8 = 637 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 621 55 = true := by rw [show (55 : ℕ) = 8 + 47 from rfl, checkG7Range_add, show 621 + 8 = 629 from rfl, h1, s2]; rfl
  rw [show (63 : ℕ) = 8 + 55 from rfl, checkG7Range_add, show 613 + 8 = 621 from rfl, h0, s1]
  rfl

end CubicGirth
