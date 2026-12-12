module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard027_ok : checkG7Range 1687 55 = true := by
  have h0 : checkG7Range 1687 8 = true := by decide
  have h1 : checkG7Range 1695 8 = true := by decide
  have h2 : checkG7Range 1703 8 = true := by decide
  have h3 : checkG7Range 1711 8 = true := by decide
  have h4 : checkG7Range 1719 8 = true := by decide
  have h5 : checkG7Range 1727 8 = true := by decide
  have h6 : checkG7Range 1735 7 = true := by decide
  have s5 : checkG7Range 1727 15 = true := by rw [show (15 : ℕ) = 8 + 7 from rfl, checkG7Range_add, show 1727 + 8 = 1735 from rfl, h5, h6]; rfl
  have s4 : checkG7Range 1719 23 = true := by rw [show (23 : ℕ) = 8 + 15 from rfl, checkG7Range_add, show 1719 + 8 = 1727 from rfl, h4, s5]; rfl
  have s3 : checkG7Range 1711 31 = true := by rw [show (31 : ℕ) = 8 + 23 from rfl, checkG7Range_add, show 1711 + 8 = 1719 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 1703 39 = true := by rw [show (39 : ℕ) = 8 + 31 from rfl, checkG7Range_add, show 1703 + 8 = 1711 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 1695 47 = true := by rw [show (47 : ℕ) = 8 + 39 from rfl, checkG7Range_add, show 1695 + 8 = 1703 from rfl, h1, s2]; rfl
  rw [show (55 : ℕ) = 8 + 47 from rfl, checkG7Range_add, show 1687 + 8 = 1695 from rfl, h0, s1]
  rfl

end CubicGirth
