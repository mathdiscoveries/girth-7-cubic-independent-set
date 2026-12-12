module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard050_ok : checkG7Range 2847 45 = true := by
  have h0 : checkG7Range 2847 8 = true := by decide
  have h1 : checkG7Range 2855 8 = true := by decide
  have h2 : checkG7Range 2863 8 = true := by decide
  have h3 : checkG7Range 2871 8 = true := by decide
  have h4 : checkG7Range 2879 8 = true := by decide
  have h5 : checkG7Range 2887 5 = true := by decide
  have s4 : checkG7Range 2879 13 = true := by rw [show (13 : ℕ) = 8 + 5 from rfl, checkG7Range_add, show 2879 + 8 = 2887 from rfl, h4, h5]; rfl
  have s3 : checkG7Range 2871 21 = true := by rw [show (21 : ℕ) = 8 + 13 from rfl, checkG7Range_add, show 2871 + 8 = 2879 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 2863 29 = true := by rw [show (29 : ℕ) = 8 + 21 from rfl, checkG7Range_add, show 2863 + 8 = 2871 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 2855 37 = true := by rw [show (37 : ℕ) = 8 + 29 from rfl, checkG7Range_add, show 2855 + 8 = 2863 from rfl, h1, s2]; rfl
  rw [show (45 : ℕ) = 8 + 37 from rfl, checkG7Range_add, show 2847 + 8 = 2855 from rfl, h0, s1]
  rfl

end CubicGirth
