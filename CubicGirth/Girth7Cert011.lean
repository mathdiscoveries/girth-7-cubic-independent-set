module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard011_ok : checkG7Range 739 63 = true := by
  have h0 : checkG7Range 739 8 = true := by decide
  have h1 : checkG7Range 747 8 = true := by decide
  have h2 : checkG7Range 755 8 = true := by decide
  have h3 : checkG7Range 763 8 = true := by decide
  have h4 : checkG7Range 771 8 = true := by decide
  have h5 : checkG7Range 779 8 = true := by decide
  have h6 : checkG7Range 787 8 = true := by decide
  have h7 : checkG7Range 795 7 = true := by decide
  have s6 : checkG7Range 787 15 = true := by rw [show (15 : ℕ) = 8 + 7 from rfl, checkG7Range_add, show 787 + 8 = 795 from rfl, h6, h7]; rfl
  have s5 : checkG7Range 779 23 = true := by rw [show (23 : ℕ) = 8 + 15 from rfl, checkG7Range_add, show 779 + 8 = 787 from rfl, h5, s6]; rfl
  have s4 : checkG7Range 771 31 = true := by rw [show (31 : ℕ) = 8 + 23 from rfl, checkG7Range_add, show 771 + 8 = 779 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 763 39 = true := by rw [show (39 : ℕ) = 8 + 31 from rfl, checkG7Range_add, show 763 + 8 = 771 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 755 47 = true := by rw [show (47 : ℕ) = 8 + 39 from rfl, checkG7Range_add, show 755 + 8 = 763 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 747 55 = true := by rw [show (55 : ℕ) = 8 + 47 from rfl, checkG7Range_add, show 747 + 8 = 755 from rfl, h1, s2]; rfl
  rw [show (63 : ℕ) = 8 + 55 from rfl, checkG7Range_add, show 739 + 8 = 747 from rfl, h0, s1]
  rfl

end CubicGirth
