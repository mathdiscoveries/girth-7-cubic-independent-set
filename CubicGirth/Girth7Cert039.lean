module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard039_ok : checkG7Range 2331 51 = true := by
  have h0 : checkG7Range 2331 8 = true := by decide
  have h1 : checkG7Range 2339 8 = true := by decide
  have h2 : checkG7Range 2347 8 = true := by decide
  have h3 : checkG7Range 2355 8 = true := by decide
  have h4 : checkG7Range 2363 8 = true := by decide
  have h5 : checkG7Range 2371 8 = true := by decide
  have h6 : checkG7Range 2379 3 = true := by decide
  have s5 : checkG7Range 2371 11 = true := by rw [show (11 : ℕ) = 8 + 3 from rfl, checkG7Range_add, show 2371 + 8 = 2379 from rfl, h5, h6]; rfl
  have s4 : checkG7Range 2363 19 = true := by rw [show (19 : ℕ) = 8 + 11 from rfl, checkG7Range_add, show 2363 + 8 = 2371 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 2355 27 = true := by rw [show (27 : ℕ) = 8 + 19 from rfl, checkG7Range_add, show 2355 + 8 = 2363 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 2347 35 = true := by rw [show (35 : ℕ) = 8 + 27 from rfl, checkG7Range_add, show 2347 + 8 = 2355 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 2339 43 = true := by rw [show (43 : ℕ) = 8 + 35 from rfl, checkG7Range_add, show 2339 + 8 = 2347 from rfl, h1, s2]; rfl
  rw [show (51 : ℕ) = 8 + 43 from rfl, checkG7Range_add, show 2331 + 8 = 2339 from rfl, h0, s1]
  rfl

end CubicGirth
