module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard021_ok : checkG7Range 1354 55 = true := by
  have h0 : checkG7Range 1354 8 = true := by decide
  have h1 : checkG7Range 1362 8 = true := by decide
  have h2 : checkG7Range 1370 8 = true := by decide
  have h3 : checkG7Range 1378 8 = true := by decide
  have h4 : checkG7Range 1386 8 = true := by decide
  have h5 : checkG7Range 1394 8 = true := by decide
  have h6 : checkG7Range 1402 7 = true := by decide
  have s5 : checkG7Range 1394 15 = true := by rw [show (15 : ℕ) = 8 + 7 from rfl, checkG7Range_add, show 1394 + 8 = 1402 from rfl, h5, h6]; rfl
  have s4 : checkG7Range 1386 23 = true := by rw [show (23 : ℕ) = 8 + 15 from rfl, checkG7Range_add, show 1386 + 8 = 1394 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 1378 31 = true := by rw [show (31 : ℕ) = 8 + 23 from rfl, checkG7Range_add, show 1378 + 8 = 1386 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 1370 39 = true := by rw [show (39 : ℕ) = 8 + 31 from rfl, checkG7Range_add, show 1370 + 8 = 1378 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 1362 47 = true := by rw [show (47 : ℕ) = 8 + 39 from rfl, checkG7Range_add, show 1362 + 8 = 1370 from rfl, h1, s2]; rfl
  rw [show (55 : ℕ) = 8 + 47 from rfl, checkG7Range_add, show 1354 + 8 = 1362 from rfl, h0, s1]
  rfl

end CubicGirth
