module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard049_ok : checkG7Range 2800 47 = true := by
  have h0 : checkG7Range 2800 8 = true := by decide
  have h1 : checkG7Range 2808 8 = true := by decide
  have h2 : checkG7Range 2816 8 = true := by decide
  have h3 : checkG7Range 2824 8 = true := by decide
  have h4 : checkG7Range 2832 8 = true := by decide
  have h5 : checkG7Range 2840 7 = true := by decide
  have s4 : checkG7Range 2832 15 = true := by rw [show (15 : ℕ) = 8 + 7 from rfl, checkG7Range_add, show 2832 + 8 = 2840 from rfl, h4, h5]; rfl
  have s3 : checkG7Range 2824 23 = true := by rw [show (23 : ℕ) = 8 + 15 from rfl, checkG7Range_add, show 2824 + 8 = 2832 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 2816 31 = true := by rw [show (31 : ℕ) = 8 + 23 from rfl, checkG7Range_add, show 2816 + 8 = 2824 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 2808 39 = true := by rw [show (39 : ℕ) = 8 + 31 from rfl, checkG7Range_add, show 2808 + 8 = 2816 from rfl, h1, s2]; rfl
  rw [show (47 : ℕ) = 8 + 39 from rfl, checkG7Range_add, show 2800 + 8 = 2808 from rfl, h0, s1]
  rfl

end CubicGirth
