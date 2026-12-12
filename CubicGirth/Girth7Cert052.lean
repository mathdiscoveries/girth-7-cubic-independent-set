module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard052_ok : checkG7Range 2936 46 = true := by
  have h0 : checkG7Range 2936 8 = true := by decide
  have h1 : checkG7Range 2944 8 = true := by decide
  have h2 : checkG7Range 2952 8 = true := by decide
  have h3 : checkG7Range 2960 8 = true := by decide
  have h4 : checkG7Range 2968 8 = true := by decide
  have h5 : checkG7Range 2976 6 = true := by decide
  have s4 : checkG7Range 2968 14 = true := by rw [show (14 : ℕ) = 8 + 6 from rfl, checkG7Range_add, show 2968 + 8 = 2976 from rfl, h4, h5]; rfl
  have s3 : checkG7Range 2960 22 = true := by rw [show (22 : ℕ) = 8 + 14 from rfl, checkG7Range_add, show 2960 + 8 = 2968 from rfl, h3, s4]; rfl
  have s2 : checkG7Range 2952 30 = true := by rw [show (30 : ℕ) = 8 + 22 from rfl, checkG7Range_add, show 2952 + 8 = 2960 from rfl, h2, s3]; rfl
  have s1 : checkG7Range 2944 38 = true := by rw [show (38 : ℕ) = 8 + 30 from rfl, checkG7Range_add, show 2944 + 8 = 2952 from rfl, h1, s2]; rfl
  rw [show (46 : ℕ) = 8 + 38 from rfl, checkG7Range_add, show 2936 + 8 = 2944 from rfl, h0, s1]
  rfl

end CubicGirth
