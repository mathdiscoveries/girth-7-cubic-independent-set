module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard048_ok : checkG7Range 2757 43 = true := by
  have h0 : checkG7Range 2757 8 = true := by decide
  have h1 : checkG7Range 2765 8 = true := by decide
  have h2 : checkG7Range 2773 8 = true := by decide
  have h3 : checkG7Range 2781 8 = true := by decide
  have h4 : checkG7Range 2789 8 = true := by decide
  have h5 : checkG7Range 2797 3 = true := by decide
  have s4 : checkG7Range 2789 11 = true := by rw [show (11 : ℕ) = 8 + 3 from rfl, checkG7Range_add, show 2789 + 8 = 2797 from rfl, h4, h5]; rfl
  have s3 : checkG7Range 2781 19 = true := by rw [show (19 : ℕ) = 8 + 11 from rfl, checkG7Range_add, show 2781 + 8 = 2789 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 2773 27 = true := by rw [show (27 : ℕ) = 8 + 19 from rfl, checkG7Range_add, show 2773 + 8 = 2781 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 2765 35 = true := by rw [show (35 : ℕ) = 8 + 27 from rfl, checkG7Range_add, show 2765 + 8 = 2773 from rfl, h1, s2]; rfl
  rw [show (43 : ℕ) = 8 + 35 from rfl, checkG7Range_add, show 2757 + 8 = 2765 from rfl, h0, s1]
  rfl

end CubicGirth
