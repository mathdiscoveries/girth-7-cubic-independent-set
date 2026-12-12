module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_ok : checkG7Range 5056 21 = true := by
  have h0 : checkG7Range 5056 8 = true := by decide
  have h1 : checkG7Range 5064 8 = true := by decide
  have h2 : checkG7Range 5072 5 = true := by decide
  have s1 : checkG7Range 5064 13 = true := by rw [show (13 : ℕ) = 8 + 5 from rfl, checkG7Range_add, show 5064 + 8 = 5072 from rfl, h1, h2]; rfl
  rw [show (21 : ℕ) = 8 + 13 from rfl, checkG7Range_add, show 5056 + 8 = 5064 from rfl, h0, s1]
  rfl

end CubicGirth
