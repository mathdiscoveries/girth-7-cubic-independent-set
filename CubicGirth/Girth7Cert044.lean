module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard044_ok : checkG7Range 2569 49 = true := by
  have h0 : checkG7Range 2569 8 = true := by decide
  have h1 : checkG7Range 2577 8 = true := by decide
  have h2 : checkG7Range 2585 8 = true := by decide
  have h3 : checkG7Range 2593 8 = true := by decide
  have h4 : checkG7Range 2601 8 = true := by decide
  have h5 : checkG7Range 2609 8 = true := by decide
  have h6 : checkG7Range 2617 1 = true := by decide
  have s5 : checkG7Range 2609 9 = true := by rw [show (9 : ℕ) = 8 + 1 from rfl, checkG7Range_add, show 2609 + 8 = 2617 from rfl, h5, h6]; rfl
  have s4 : checkG7Range 2601 17 = true := by rw [show (17 : ℕ) = 8 + 9 from rfl, checkG7Range_add, show 2601 + 8 = 2609 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 2593 25 = true := by rw [show (25 : ℕ) = 8 + 17 from rfl, checkG7Range_add, show 2593 + 8 = 2601 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 2585 33 = true := by rw [show (33 : ℕ) = 8 + 25 from rfl, checkG7Range_add, show 2585 + 8 = 2593 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 2577 41 = true := by rw [show (41 : ℕ) = 8 + 33 from rfl, checkG7Range_add, show 2577 + 8 = 2585 from rfl, h1, s2]; rfl
  rw [show (49 : ℕ) = 8 + 41 from rfl, checkG7Range_add, show 2569 + 8 = 2577 from rfl, h0, s1]
  rfl

end CubicGirth
