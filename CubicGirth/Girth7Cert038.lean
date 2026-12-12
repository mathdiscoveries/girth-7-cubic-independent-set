module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard038_ok : checkG7Range 2281 50 = true := by
  have h0 : checkG7Range 2281 8 = true := by decide
  have h1 : checkG7Range 2289 8 = true := by decide
  have h2 : checkG7Range 2297 8 = true := by decide
  have h3 : checkG7Range 2305 8 = true := by decide
  have h4 : checkG7Range 2313 8 = true := by decide
  have h5 : checkG7Range 2321 8 = true := by decide
  have h6 : checkG7Range 2329 2 = true := by decide
  have s5 : checkG7Range 2321 10 = true := by rw [show (10 : ℕ) = 8 + 2 from rfl, checkG7Range_add, show 2321 + 8 = 2329 from rfl, h5, h6]; rfl
  have s4 : checkG7Range 2313 18 = true := by rw [show (18 : ℕ) = 8 + 10 from rfl, checkG7Range_add, show 2313 + 8 = 2321 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 2305 26 = true := by rw [show (26 : ℕ) = 8 + 18 from rfl, checkG7Range_add, show 2305 + 8 = 2313 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 2297 34 = true := by rw [show (34 : ℕ) = 8 + 26 from rfl, checkG7Range_add, show 2297 + 8 = 2305 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 2289 42 = true := by rw [show (42 : ℕ) = 8 + 34 from rfl, checkG7Range_add, show 2289 + 8 = 2297 from rfl, h1, s2]; rfl
  rw [show (50 : ℕ) = 8 + 42 from rfl, checkG7Range_add, show 2281 + 8 = 2289 from rfl, h0, s1]
  rfl

end CubicGirth
