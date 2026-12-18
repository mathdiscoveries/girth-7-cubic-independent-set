module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard124_c0 : checkG7Range 5140 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard124_c1 : checkG7Range 5141 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard124_c2 : checkG7Range 5142 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard124_c3 : checkG7Range 5143 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard124_c4 : checkG7Range 5144 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard124_c5 : checkG7Range 5145 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard124_c6 : checkG7Range 5146 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard124_c7 : checkG7Range 5147 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard124_c8 : checkG7Range 5148 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard124_c9 : checkG7Range 5149 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard124_c10 : checkG7Range 5150 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard124_c11 : checkG7Range 5151 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard124_c12 : checkG7Range 5152 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard124_c13 : checkG7Range 5153 1 = true := by decide +kernel

theorem g7CertShard124_ok : checkG7Range 5140 14 = true := by
  have s12 : checkG7Range 5152 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 5152 + 1 = 5153 from rfl, g7CertShard124_c12, g7CertShard124_c13]; rfl
  have s11 : checkG7Range 5151 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 5151 + 1 = 5152 from rfl, g7CertShard124_c11, s12]; rfl
  have s10 : checkG7Range 5150 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 5150 + 1 = 5151 from rfl, g7CertShard124_c10, s11]; rfl
  have s9 : checkG7Range 5149 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 5149 + 1 = 5150 from rfl, g7CertShard124_c9, s10]; rfl
  have s8 : checkG7Range 5148 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 5148 + 1 = 5149 from rfl, g7CertShard124_c8, s9]; rfl
  have s7 : checkG7Range 5147 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 5147 + 1 = 5148 from rfl, g7CertShard124_c7, s8]; rfl
  have s6 : checkG7Range 5146 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 5146 + 1 = 5147 from rfl, g7CertShard124_c6, s7]; rfl
  have s5 : checkG7Range 5145 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 5145 + 1 = 5146 from rfl, g7CertShard124_c5, s6]; rfl
  have s4 : checkG7Range 5144 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 5144 + 1 = 5145 from rfl, g7CertShard124_c4, s5]; rfl
  have s3 : checkG7Range 5143 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 5143 + 1 = 5144 from rfl, g7CertShard124_c3, s4]; rfl
  have s2 : checkG7Range 5142 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 5142 + 1 = 5143 from rfl, g7CertShard124_c2, s3]; rfl
  have s1 : checkG7Range 5141 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 5141 + 1 = 5142 from rfl, g7CertShard124_c1, s2]; rfl
  rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 5140 + 1 = 5141 from rfl, g7CertShard124_c0, s1]; rfl

end CubicGirth
