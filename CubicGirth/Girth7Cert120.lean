module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c0 : checkG7Range 5077 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c1 : checkG7Range 5078 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c2 : checkG7Range 5079 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c3 : checkG7Range 5080 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c4 : checkG7Range 5081 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c5 : checkG7Range 5082 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c6 : checkG7Range 5083 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c7 : checkG7Range 5084 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c8 : checkG7Range 5085 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c9 : checkG7Range 5086 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c10 : checkG7Range 5087 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c11 : checkG7Range 5088 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c12 : checkG7Range 5089 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c13 : checkG7Range 5090 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c14 : checkG7Range 5091 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c15 : checkG7Range 5092 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c16 : checkG7Range 5093 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c17 : checkG7Range 5094 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard120_c18 : checkG7Range 5095 1 = true := by decide +kernel

theorem g7CertShard120_ok : checkG7Range 5077 19 = true := by
  have s17 : checkG7Range 5094 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 5094 + 1 = 5095 from rfl, g7CertShard120_c17, g7CertShard120_c18]; rfl
  have s16 : checkG7Range 5093 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 5093 + 1 = 5094 from rfl, g7CertShard120_c16, s17]; rfl
  have s15 : checkG7Range 5092 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 5092 + 1 = 5093 from rfl, g7CertShard120_c15, s16]; rfl
  have s14 : checkG7Range 5091 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 5091 + 1 = 5092 from rfl, g7CertShard120_c14, s15]; rfl
  have s13 : checkG7Range 5090 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 5090 + 1 = 5091 from rfl, g7CertShard120_c13, s14]; rfl
  have s12 : checkG7Range 5089 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 5089 + 1 = 5090 from rfl, g7CertShard120_c12, s13]; rfl
  have s11 : checkG7Range 5088 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 5088 + 1 = 5089 from rfl, g7CertShard120_c11, s12]; rfl
  have s10 : checkG7Range 5087 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 5087 + 1 = 5088 from rfl, g7CertShard120_c10, s11]; rfl
  have s9 : checkG7Range 5086 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 5086 + 1 = 5087 from rfl, g7CertShard120_c9, s10]; rfl
  have s8 : checkG7Range 5085 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 5085 + 1 = 5086 from rfl, g7CertShard120_c8, s9]; rfl
  have s7 : checkG7Range 5084 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 5084 + 1 = 5085 from rfl, g7CertShard120_c7, s8]; rfl
  have s6 : checkG7Range 5083 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 5083 + 1 = 5084 from rfl, g7CertShard120_c6, s7]; rfl
  have s5 : checkG7Range 5082 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 5082 + 1 = 5083 from rfl, g7CertShard120_c5, s6]; rfl
  have s4 : checkG7Range 5081 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 5081 + 1 = 5082 from rfl, g7CertShard120_c4, s5]; rfl
  have s3 : checkG7Range 5080 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 5080 + 1 = 5081 from rfl, g7CertShard120_c3, s4]; rfl
  have s2 : checkG7Range 5079 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 5079 + 1 = 5080 from rfl, g7CertShard120_c2, s3]; rfl
  have s1 : checkG7Range 5078 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 5078 + 1 = 5079 from rfl, g7CertShard120_c1, s2]; rfl
  rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 5077 + 1 = 5078 from rfl, g7CertShard120_c0, s1]; rfl

end CubicGirth
