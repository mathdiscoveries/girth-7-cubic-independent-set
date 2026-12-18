module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c0 : checkG7Range 5056 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c1 : checkG7Range 5057 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c2 : checkG7Range 5058 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c3 : checkG7Range 5059 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c4 : checkG7Range 5060 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c5 : checkG7Range 5061 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c6 : checkG7Range 5062 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c7 : checkG7Range 5063 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c8 : checkG7Range 5064 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c9 : checkG7Range 5065 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c10 : checkG7Range 5066 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c11 : checkG7Range 5067 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c12 : checkG7Range 5068 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c13 : checkG7Range 5069 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c14 : checkG7Range 5070 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c15 : checkG7Range 5071 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c16 : checkG7Range 5072 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c17 : checkG7Range 5073 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c18 : checkG7Range 5074 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c19 : checkG7Range 5075 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard119_c20 : checkG7Range 5076 1 = true := by decide +kernel

theorem g7CertShard119_ok : checkG7Range 5056 21 = true := by
  have s19 : checkG7Range 5075 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 5075 + 1 = 5076 from rfl, g7CertShard119_c19, g7CertShard119_c20]; rfl
  have s18 : checkG7Range 5074 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 5074 + 1 = 5075 from rfl, g7CertShard119_c18, s19]; rfl
  have s17 : checkG7Range 5073 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 5073 + 1 = 5074 from rfl, g7CertShard119_c17, s18]; rfl
  have s16 : checkG7Range 5072 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 5072 + 1 = 5073 from rfl, g7CertShard119_c16, s17]; rfl
  have s15 : checkG7Range 5071 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 5071 + 1 = 5072 from rfl, g7CertShard119_c15, s16]; rfl
  have s14 : checkG7Range 5070 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 5070 + 1 = 5071 from rfl, g7CertShard119_c14, s15]; rfl
  have s13 : checkG7Range 5069 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 5069 + 1 = 5070 from rfl, g7CertShard119_c13, s14]; rfl
  have s12 : checkG7Range 5068 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 5068 + 1 = 5069 from rfl, g7CertShard119_c12, s13]; rfl
  have s11 : checkG7Range 5067 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 5067 + 1 = 5068 from rfl, g7CertShard119_c11, s12]; rfl
  have s10 : checkG7Range 5066 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 5066 + 1 = 5067 from rfl, g7CertShard119_c10, s11]; rfl
  have s9 : checkG7Range 5065 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 5065 + 1 = 5066 from rfl, g7CertShard119_c9, s10]; rfl
  have s8 : checkG7Range 5064 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 5064 + 1 = 5065 from rfl, g7CertShard119_c8, s9]; rfl
  have s7 : checkG7Range 5063 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 5063 + 1 = 5064 from rfl, g7CertShard119_c7, s8]; rfl
  have s6 : checkG7Range 5062 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 5062 + 1 = 5063 from rfl, g7CertShard119_c6, s7]; rfl
  have s5 : checkG7Range 5061 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 5061 + 1 = 5062 from rfl, g7CertShard119_c5, s6]; rfl
  have s4 : checkG7Range 5060 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 5060 + 1 = 5061 from rfl, g7CertShard119_c4, s5]; rfl
  have s3 : checkG7Range 5059 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 5059 + 1 = 5060 from rfl, g7CertShard119_c3, s4]; rfl
  have s2 : checkG7Range 5058 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 5058 + 1 = 5059 from rfl, g7CertShard119_c2, s3]; rfl
  have s1 : checkG7Range 5057 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 5057 + 1 = 5058 from rfl, g7CertShard119_c1, s2]; rfl
  rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 5056 + 1 = 5057 from rfl, g7CertShard119_c0, s1]; rfl

end CubicGirth
