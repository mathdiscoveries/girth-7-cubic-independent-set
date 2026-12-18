module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard117_c0 : checkG7Range 5019 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard117_c1 : checkG7Range 5020 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard117_c2 : checkG7Range 5021 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard117_c3 : checkG7Range 5022 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard117_c4 : checkG7Range 5023 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard117_c5 : checkG7Range 5024 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard117_c6 : checkG7Range 5025 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard117_c7 : checkG7Range 5026 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard117_c8 : checkG7Range 5027 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard117_c9 : checkG7Range 5028 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard117_c10 : checkG7Range 5029 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard117_c11 : checkG7Range 5030 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard117_c12 : checkG7Range 5031 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard117_c13 : checkG7Range 5032 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard117_c14 : checkG7Range 5033 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard117_c15 : checkG7Range 5034 1 = true := by decide +kernel

theorem g7CertShard117_ok : checkG7Range 5019 16 = true := by
  have s14 : checkG7Range 5033 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 5033 + 1 = 5034 from rfl, g7CertShard117_c14, g7CertShard117_c15]; rfl
  have s13 : checkG7Range 5032 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 5032 + 1 = 5033 from rfl, g7CertShard117_c13, s14]; rfl
  have s12 : checkG7Range 5031 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 5031 + 1 = 5032 from rfl, g7CertShard117_c12, s13]; rfl
  have s11 : checkG7Range 5030 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 5030 + 1 = 5031 from rfl, g7CertShard117_c11, s12]; rfl
  have s10 : checkG7Range 5029 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 5029 + 1 = 5030 from rfl, g7CertShard117_c10, s11]; rfl
  have s9 : checkG7Range 5028 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 5028 + 1 = 5029 from rfl, g7CertShard117_c9, s10]; rfl
  have s8 : checkG7Range 5027 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 5027 + 1 = 5028 from rfl, g7CertShard117_c8, s9]; rfl
  have s7 : checkG7Range 5026 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 5026 + 1 = 5027 from rfl, g7CertShard117_c7, s8]; rfl
  have s6 : checkG7Range 5025 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 5025 + 1 = 5026 from rfl, g7CertShard117_c6, s7]; rfl
  have s5 : checkG7Range 5024 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 5024 + 1 = 5025 from rfl, g7CertShard117_c5, s6]; rfl
  have s4 : checkG7Range 5023 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 5023 + 1 = 5024 from rfl, g7CertShard117_c4, s5]; rfl
  have s3 : checkG7Range 5022 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 5022 + 1 = 5023 from rfl, g7CertShard117_c3, s4]; rfl
  have s2 : checkG7Range 5021 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 5021 + 1 = 5022 from rfl, g7CertShard117_c2, s3]; rfl
  have s1 : checkG7Range 5020 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 5020 + 1 = 5021 from rfl, g7CertShard117_c1, s2]; rfl
  rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 5019 + 1 = 5020 from rfl, g7CertShard117_c0, s1]; rfl

end CubicGirth
