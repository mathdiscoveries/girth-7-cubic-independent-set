module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard029_ok : checkG7Range 1797 54 = true := by
  have h0 : checkG7Range 1797 8 = true := by decide
  have h1 : checkG7Range 1805 8 = true := by decide
  have h2 : checkG7Range 1813 8 = true := by decide
  have h3 : checkG7Range 1821 8 = true := by decide
  have h4 : checkG7Range 1829 8 = true := by decide
  have h5 : checkG7Range 1837 8 = true := by decide
  have h6 : checkG7Range 1845 6 = true := by decide
  have s5 : checkG7Range 1837 14 = true := by rw [show (14 : ℕ) = 8 + 6 from rfl, checkG7Range_add, show 1837 + 8 = 1845 from rfl, h5, h6]; rfl
  have s4 : checkG7Range 1829 22 = true := by rw [show (22 : ℕ) = 8 + 14 from rfl, checkG7Range_add, show 1829 + 8 = 1837 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 1821 30 = true := by rw [show (30 : ℕ) = 8 + 22 from rfl, checkG7Range_add, show 1821 + 8 = 1829 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 1813 38 = true := by rw [show (38 : ℕ) = 8 + 30 from rfl, checkG7Range_add, show 1813 + 8 = 1821 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 1805 46 = true := by rw [show (46 : ℕ) = 8 + 38 from rfl, checkG7Range_add, show 1805 + 8 = 1813 from rfl, h1, s2]; rfl
  rw [show (54 : ℕ) = 8 + 46 from rfl, checkG7Range_add, show 1797 + 8 = 1805 from rfl, h0, s1]
  rfl

end CubicGirth
