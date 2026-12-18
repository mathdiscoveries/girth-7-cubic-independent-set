module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard114_c0 : checkG7Range 4963 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard114_c1 : checkG7Range 4964 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard114_c2 : checkG7Range 4965 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard114_c3 : checkG7Range 4966 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard114_c4 : checkG7Range 4967 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard114_c5 : checkG7Range 4968 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard114_c6 : checkG7Range 4969 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard114_c7 : checkG7Range 4970 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard114_c8 : checkG7Range 4971 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard114_c9 : checkG7Range 4972 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard114_c10 : checkG7Range 4973 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard114_c11 : checkG7Range 4974 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard114_c12 : checkG7Range 4975 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard114_c13 : checkG7Range 4976 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard114_c14 : checkG7Range 4977 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard114_c15 : checkG7Range 4978 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard114_c16 : checkG7Range 4979 1 = true := by decide +kernel

theorem g7CertShard114_ok : checkG7Range 4963 17 = true := by
  have s15 : checkG7Range 4978 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4978 + 1 = 4979 from rfl, g7CertShard114_c15, g7CertShard114_c16]; rfl
  have s14 : checkG7Range 4977 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4977 + 1 = 4978 from rfl, g7CertShard114_c14, s15]; rfl
  have s13 : checkG7Range 4976 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4976 + 1 = 4977 from rfl, g7CertShard114_c13, s14]; rfl
  have s12 : checkG7Range 4975 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4975 + 1 = 4976 from rfl, g7CertShard114_c12, s13]; rfl
  have s11 : checkG7Range 4974 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4974 + 1 = 4975 from rfl, g7CertShard114_c11, s12]; rfl
  have s10 : checkG7Range 4973 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4973 + 1 = 4974 from rfl, g7CertShard114_c10, s11]; rfl
  have s9 : checkG7Range 4972 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4972 + 1 = 4973 from rfl, g7CertShard114_c9, s10]; rfl
  have s8 : checkG7Range 4971 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4971 + 1 = 4972 from rfl, g7CertShard114_c8, s9]; rfl
  have s7 : checkG7Range 4970 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4970 + 1 = 4971 from rfl, g7CertShard114_c7, s8]; rfl
  have s6 : checkG7Range 4969 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4969 + 1 = 4970 from rfl, g7CertShard114_c6, s7]; rfl
  have s5 : checkG7Range 4968 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4968 + 1 = 4969 from rfl, g7CertShard114_c5, s6]; rfl
  have s4 : checkG7Range 4967 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4967 + 1 = 4968 from rfl, g7CertShard114_c4, s5]; rfl
  have s3 : checkG7Range 4966 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4966 + 1 = 4967 from rfl, g7CertShard114_c3, s4]; rfl
  have s2 : checkG7Range 4965 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4965 + 1 = 4966 from rfl, g7CertShard114_c2, s3]; rfl
  have s1 : checkG7Range 4964 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4964 + 1 = 4965 from rfl, g7CertShard114_c1, s2]; rfl
  rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4963 + 1 = 4964 from rfl, g7CertShard114_c0, s1]; rfl

end CubicGirth
