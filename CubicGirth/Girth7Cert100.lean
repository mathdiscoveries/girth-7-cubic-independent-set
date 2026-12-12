module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_ok : checkG7Range 4632 30 = true := by
  have h0 : checkG7Range 4632 8 = true := by decide
  have h1 : checkG7Range 4640 8 = true := by decide
  have h2 : checkG7Range 4648 8 = true := by decide
  have h3 : checkG7Range 4656 6 = true := by decide
  have s2 : checkG7Range 4648 14 = true := by rw [show (14 : ℕ) = 8 + 6 from rfl, checkG7Range_add, show 4648 + 8 = 4656 from rfl, h2, h3]; rfl
  have s1 : checkG7Range 4640 22 = true := by rw [show (22 : ℕ) = 8 + 14 from rfl, checkG7Range_add, show 4640 + 8 = 4648 from rfl, h1, s2]; rfl
  rw [show (30 : ℕ) = 8 + 22 from rfl, checkG7Range_add, show 4632 + 8 = 4640 from rfl, h0, s1]
  rfl

end CubicGirth
