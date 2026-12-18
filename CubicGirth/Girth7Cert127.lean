module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard127_c0 : checkG7Range 5183 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard127_c1 : checkG7Range 5184 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard127_c2 : checkG7Range 5185 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard127_c3 : checkG7Range 5186 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard127_c4 : checkG7Range 5187 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard127_c5 : checkG7Range 5188 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard127_c6 : checkG7Range 5189 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard127_c7 : checkG7Range 5190 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard127_c8 : checkG7Range 5191 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard127_c9 : checkG7Range 5192 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard127_c10 : checkG7Range 5193 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard127_c11 : checkG7Range 5194 1 = true := by decide +kernel

theorem g7CertShard127_ok : checkG7Range 5183 12 = true := by
  have s10 : checkG7Range 5193 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 5193 + 1 = 5194 from rfl, g7CertShard127_c10, g7CertShard127_c11]; rfl
  have s9 : checkG7Range 5192 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 5192 + 1 = 5193 from rfl, g7CertShard127_c9, s10]; rfl
  have s8 : checkG7Range 5191 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 5191 + 1 = 5192 from rfl, g7CertShard127_c8, s9]; rfl
  have s7 : checkG7Range 5190 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 5190 + 1 = 5191 from rfl, g7CertShard127_c7, s8]; rfl
  have s6 : checkG7Range 5189 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 5189 + 1 = 5190 from rfl, g7CertShard127_c6, s7]; rfl
  have s5 : checkG7Range 5188 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 5188 + 1 = 5189 from rfl, g7CertShard127_c5, s6]; rfl
  have s4 : checkG7Range 5187 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 5187 + 1 = 5188 from rfl, g7CertShard127_c4, s5]; rfl
  have s3 : checkG7Range 5186 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 5186 + 1 = 5187 from rfl, g7CertShard127_c3, s4]; rfl
  have s2 : checkG7Range 5185 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 5185 + 1 = 5186 from rfl, g7CertShard127_c2, s3]; rfl
  have s1 : checkG7Range 5184 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 5184 + 1 = 5185 from rfl, g7CertShard127_c1, s2]; rfl
  rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 5183 + 1 = 5184 from rfl, g7CertShard127_c0, s1]; rfl

end CubicGirth
