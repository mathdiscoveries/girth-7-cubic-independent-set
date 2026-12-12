module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard008_ok : checkG7Range 549 64 = true := by
  have h0 : checkG7Range 549 8 = true := by decide
  have h1 : checkG7Range 557 8 = true := by decide
  have h2 : checkG7Range 565 8 = true := by decide
  have h3 : checkG7Range 573 8 = true := by decide
  have h4 : checkG7Range 581 8 = true := by decide
  have h5 : checkG7Range 589 8 = true := by decide
  have h6 : checkG7Range 597 8 = true := by decide
  have h7 : checkG7Range 605 8 = true := by decide
  have s6 : checkG7Range 597 16 = true := by rw [show (16 : ℕ) = 8 + 8 from rfl, checkG7Range_add, show 597 + 8 = 605 from rfl, h6, h7]; rfl
  have s5 : checkG7Range 589 24 = true := by rw [show (24 : ℕ) = 8 + 16 from rfl, checkG7Range_add, show 589 + 8 = 597 from rfl, h5, s6]; rfl
  have s4 : checkG7Range 581 32 = true := by rw [show (32 : ℕ) = 8 + 24 from rfl, checkG7Range_add, show 581 + 8 = 589 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 573 40 = true := by rw [show (40 : ℕ) = 8 + 32 from rfl, checkG7Range_add, show 573 + 8 = 581 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 565 48 = true := by rw [show (48 : ℕ) = 8 + 40 from rfl, checkG7Range_add, show 565 + 8 = 573 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 557 56 = true := by rw [show (56 : ℕ) = 8 + 48 from rfl, checkG7Range_add, show 557 + 8 = 565 from rfl, h1, s2]; rfl
  rw [show (64 : ℕ) = 8 + 56 from rfl, checkG7Range_add, show 549 + 8 = 557 from rfl, h0, s1]
  rfl

end CubicGirth
