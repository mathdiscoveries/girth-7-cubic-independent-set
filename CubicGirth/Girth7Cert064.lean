module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_ok : checkG7Range 3451 32 = true := by
  have h0 : checkG7Range 3451 8 = true := by decide
  have h1 : checkG7Range 3459 8 = true := by decide
  have h2 : checkG7Range 3467 8 = true := by decide
  have h3 : checkG7Range 3475 8 = true := by decide
  have s2 : checkG7Range 3467 16 = true := by rw [show (16 : ℕ) = 8 + 8 from rfl, checkG7Range_add, show 3467 + 8 = 3475 from rfl, h2, h3]; rfl
  have s1 : checkG7Range 3459 24 = true := by rw [show (24 : ℕ) = 8 + 16 from rfl, checkG7Range_add, show 3459 + 8 = 3467 from rfl, h1, s2]; rfl
  rw [show (32 : ℕ) = 8 + 24 from rfl, checkG7Range_add, show 3451 + 8 = 3459 from rfl, h0, s1]
  rfl

end CubicGirth
