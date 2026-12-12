module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard045_ok : checkG7Range 2618 47 = true := by
  have h0 : checkG7Range 2618 8 = true := by decide
  have h1 : checkG7Range 2626 8 = true := by decide
  have h2 : checkG7Range 2634 8 = true := by decide
  have h3 : checkG7Range 2642 8 = true := by decide
  have h4 : checkG7Range 2650 8 = true := by decide
  have h5 : checkG7Range 2658 7 = true := by decide
  have s4 : checkG7Range 2650 15 = true := by rw [show (15 : ℕ) = 8 + 7 from rfl, checkG7Range_add, show 2650 + 8 = 2658 from rfl, h4, h5]; rfl
  have s3 : checkG7Range 2642 23 = true := by rw [show (23 : ℕ) = 8 + 15 from rfl, checkG7Range_add, show 2642 + 8 = 2650 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 2634 31 = true := by rw [show (31 : ℕ) = 8 + 23 from rfl, checkG7Range_add, show 2634 + 8 = 2642 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 2626 39 = true := by rw [show (39 : ℕ) = 8 + 31 from rfl, checkG7Range_add, show 2626 + 8 = 2634 from rfl, h1, s2]; rfl
  rw [show (47 : ℕ) = 8 + 39 from rfl, checkG7Range_add, show 2618 + 8 = 2626 from rfl, h0, s1]
  rfl

end CubicGirth
