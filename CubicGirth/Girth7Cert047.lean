module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard047_ok : checkG7Range 2712 45 = true := by
  have h0 : checkG7Range 2712 8 = true := by decide
  have h1 : checkG7Range 2720 8 = true := by decide
  have h2 : checkG7Range 2728 8 = true := by decide
  have h3 : checkG7Range 2736 8 = true := by decide
  have h4 : checkG7Range 2744 8 = true := by decide
  have h5 : checkG7Range 2752 5 = true := by decide
  have s4 : checkG7Range 2744 13 = true := by rw [show (13 : ℕ) = 8 + 5 from rfl, checkG7Range_add, show 2744 + 8 = 2752 from rfl, h4, h5]; rfl
  have s3 : checkG7Range 2736 21 = true := by rw [show (21 : ℕ) = 8 + 13 from rfl, checkG7Range_add, show 2736 + 8 = 2744 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 2728 29 = true := by rw [show (29 : ℕ) = 8 + 21 from rfl, checkG7Range_add, show 2728 + 8 = 2736 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 2720 37 = true := by rw [show (37 : ℕ) = 8 + 29 from rfl, checkG7Range_add, show 2720 + 8 = 2728 from rfl, h1, s2]; rfl
  rw [show (45 : ℕ) = 8 + 37 from rfl, checkG7Range_add, show 2712 + 8 = 2720 from rfl, h0, s1]
  rfl

end CubicGirth
