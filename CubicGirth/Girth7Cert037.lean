module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard037_ok : checkG7Range 2229 52 = true := by
  have h0 : checkG7Range 2229 8 = true := by decide
  have h1 : checkG7Range 2237 8 = true := by decide
  have h2 : checkG7Range 2245 8 = true := by decide
  have h3 : checkG7Range 2253 8 = true := by decide
  have h4 : checkG7Range 2261 8 = true := by decide
  have h5 : checkG7Range 2269 8 = true := by decide
  have h6 : checkG7Range 2277 4 = true := by decide
  have s5 : checkG7Range 2269 12 = true := by rw [show (12 : ℕ) = 8 + 4 from rfl, checkG7Range_add, show 2269 + 8 = 2277 from rfl, h5, h6]; rfl
  have s4 : checkG7Range 2261 20 = true := by rw [show (20 : ℕ) = 8 + 12 from rfl, checkG7Range_add, show 2261 + 8 = 2269 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 2253 28 = true := by rw [show (28 : ℕ) = 8 + 20 from rfl, checkG7Range_add, show 2253 + 8 = 2261 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 2245 36 = true := by rw [show (36 : ℕ) = 8 + 28 from rfl, checkG7Range_add, show 2245 + 8 = 2253 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 2237 44 = true := by rw [show (44 : ℕ) = 8 + 36 from rfl, checkG7Range_add, show 2237 + 8 = 2245 from rfl, h1, s2]; rfl
  rw [show (52 : ℕ) = 8 + 44 from rfl, checkG7Range_add, show 2229 + 8 = 2237 from rfl, h0, s1]
  rfl

end CubicGirth
