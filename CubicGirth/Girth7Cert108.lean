module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_ok : checkG7Range 4826 27 = true := by
  have h0 : checkG7Range 4826 8 = true := by decide
  have h1 : checkG7Range 4834 8 = true := by decide
  have h2 : checkG7Range 4842 8 = true := by decide
  have h3 : checkG7Range 4850 3 = true := by decide
  have s2 : checkG7Range 4842 11 = true := by rw [show (11 : ℕ) = 8 + 3 from rfl, checkG7Range_add, show 4842 + 8 = 4850 from rfl, h2, h3]; rfl
  have s1 : checkG7Range 4834 19 = true := by rw [show (19 : ℕ) = 8 + 11 from rfl, checkG7Range_add, show 4834 + 8 = 4842 from rfl, h1, s2]; rfl
  rw [show (27 : ℕ) = 8 + 19 from rfl, checkG7Range_add, show 4826 + 8 = 4834 from rfl, h0, s1]
  rfl

end CubicGirth
