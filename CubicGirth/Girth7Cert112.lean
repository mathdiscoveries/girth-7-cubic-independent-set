module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_ok : checkG7Range 4919 20 = true := by
  have h0 : checkG7Range 4919 8 = true := by decide
  have h1 : checkG7Range 4927 8 = true := by decide
  have h2 : checkG7Range 4935 4 = true := by decide
  have s1 : checkG7Range 4927 12 = true := by rw [show (12 : ℕ) = 8 + 4 from rfl, checkG7Range_add, show 4927 + 8 = 4935 from rfl, h1, h2]; rfl
  rw [show (20 : ℕ) = 8 + 12 from rfl, checkG7Range_add, show 4919 + 8 = 4927 from rfl, h0, s1]
  rfl

end CubicGirth
