module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_ok : checkG7Range 4780 22 = true := by
  have h0 : checkG7Range 4780 8 = true := by decide
  have h1 : checkG7Range 4788 8 = true := by decide
  have h2 : checkG7Range 4796 6 = true := by decide
  have s1 : checkG7Range 4788 14 = true := by rw [show (14 : ℕ) = 8 + 6 from rfl, checkG7Range_add, show 4788 + 8 = 4796 from rfl, h1, h2]; rfl
  rw [show (22 : ℕ) = 8 + 14 from rfl, checkG7Range_add, show 4780 + 8 = 4788 from rfl, h0, s1]
  rfl

end CubicGirth
