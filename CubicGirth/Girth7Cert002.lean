module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard002_ok : checkG7Range 141 69 = true := by
  have h0 : checkG7Range 141 8 = true := by decide
  have h1 : checkG7Range 149 8 = true := by decide
  have h2 : checkG7Range 157 8 = true := by decide
  have h3 : checkG7Range 165 8 = true := by decide
  have h4 : checkG7Range 173 8 = true := by decide
  have h5 : checkG7Range 181 8 = true := by decide
  have h6 : checkG7Range 189 8 = true := by decide
  have h7 : checkG7Range 197 8 = true := by decide
  have h8 : checkG7Range 205 5 = true := by decide
  have s7 : checkG7Range 197 13 = true := by rw [show (13 : ℕ) = 8 + 5 from rfl, checkG7Range_add, show 197 + 8 = 205 from rfl, h7, h8]; rfl
  have s6 : checkG7Range 189 21 = true := by rw [show (21 : ℕ) = 8 + 13 from rfl, checkG7Range_add, show 189 + 8 = 197 from rfl, h6, s7]; rfl
  have s5 : checkG7Range 181 29 = true := by rw [show (29 : ℕ) = 8 + 21 from rfl, checkG7Range_add, show 181 + 8 = 189 from rfl, h5, s6]; rfl
  have s4 : checkG7Range 173 37 = true := by rw [show (37 : ℕ) = 8 + 29 from rfl, checkG7Range_add, show 173 + 8 = 181 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 165 45 = true := by rw [show (45 : ℕ) = 8 + 37 from rfl, checkG7Range_add, show 165 + 8 = 173 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 157 53 = true := by rw [show (53 : ℕ) = 8 + 45 from rfl, checkG7Range_add, show 157 + 8 = 165 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 149 61 = true := by rw [show (61 : ℕ) = 8 + 53 from rfl, checkG7Range_add, show 149 + 8 = 157 from rfl, h1, s2]; rfl
  rw [show (69 : ℕ) = 8 + 61 from rfl, checkG7Range_add, show 141 + 8 = 149 from rfl, h0, s1]
  rfl

end CubicGirth
