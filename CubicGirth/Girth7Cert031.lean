module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard031_ok : checkG7Range 1907 53 = true := by
  have h0 : checkG7Range 1907 8 = true := by decide
  have h1 : checkG7Range 1915 8 = true := by decide
  have h2 : checkG7Range 1923 8 = true := by decide
  have h3 : checkG7Range 1931 8 = true := by decide
  have h4 : checkG7Range 1939 8 = true := by decide
  have h5 : checkG7Range 1947 8 = true := by decide
  have h6 : checkG7Range 1955 5 = true := by decide
  have s5 : checkG7Range 1947 13 = true := by rw [show (13 : ℕ) = 8 + 5 from rfl, checkG7Range_add, show 1947 + 8 = 1955 from rfl, h5, h6]; rfl
  have s4 : checkG7Range 1939 21 = true := by rw [show (21 : ℕ) = 8 + 13 from rfl, checkG7Range_add, show 1939 + 8 = 1947 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 1931 29 = true := by rw [show (29 : ℕ) = 8 + 21 from rfl, checkG7Range_add, show 1931 + 8 = 1939 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 1923 37 = true := by rw [show (37 : ℕ) = 8 + 29 from rfl, checkG7Range_add, show 1923 + 8 = 1931 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 1915 45 = true := by rw [show (45 : ℕ) = 8 + 37 from rfl, checkG7Range_add, show 1915 + 8 = 1923 from rfl, h1, s2]; rfl
  rw [show (53 : ℕ) = 8 + 45 from rfl, checkG7Range_add, show 1907 + 8 = 1915 from rfl, h0, s1]
  rfl

end CubicGirth
