module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c0 : checkG7Range 4129 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c1 : checkG7Range 4130 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c2 : checkG7Range 4131 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c3 : checkG7Range 4132 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c4 : checkG7Range 4133 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c5 : checkG7Range 4134 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c6 : checkG7Range 4135 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c7 : checkG7Range 4136 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c8 : checkG7Range 4137 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c9 : checkG7Range 4138 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c10 : checkG7Range 4139 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c11 : checkG7Range 4140 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c12 : checkG7Range 4141 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c13 : checkG7Range 4142 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c14 : checkG7Range 4143 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c15 : checkG7Range 4144 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c16 : checkG7Range 4145 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c17 : checkG7Range 4146 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c18 : checkG7Range 4147 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c19 : checkG7Range 4148 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c20 : checkG7Range 4149 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c21 : checkG7Range 4150 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c22 : checkG7Range 4151 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c23 : checkG7Range 4152 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c24 : checkG7Range 4153 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c25 : checkG7Range 4154 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c26 : checkG7Range 4155 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard083_c27 : checkG7Range 4156 1 = true := by decide +kernel

theorem g7CertShard083_ok : checkG7Range 4129 28 = true := by
  have s26 : checkG7Range 4155 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4155 + 1 = 4156 from rfl, g7CertShard083_c26, g7CertShard083_c27]; rfl
  have s25 : checkG7Range 4154 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4154 + 1 = 4155 from rfl, g7CertShard083_c25, s26]; rfl
  have s24 : checkG7Range 4153 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4153 + 1 = 4154 from rfl, g7CertShard083_c24, s25]; rfl
  have s23 : checkG7Range 4152 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4152 + 1 = 4153 from rfl, g7CertShard083_c23, s24]; rfl
  have s22 : checkG7Range 4151 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4151 + 1 = 4152 from rfl, g7CertShard083_c22, s23]; rfl
  have s21 : checkG7Range 4150 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4150 + 1 = 4151 from rfl, g7CertShard083_c21, s22]; rfl
  have s20 : checkG7Range 4149 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4149 + 1 = 4150 from rfl, g7CertShard083_c20, s21]; rfl
  have s19 : checkG7Range 4148 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4148 + 1 = 4149 from rfl, g7CertShard083_c19, s20]; rfl
  have s18 : checkG7Range 4147 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4147 + 1 = 4148 from rfl, g7CertShard083_c18, s19]; rfl
  have s17 : checkG7Range 4146 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4146 + 1 = 4147 from rfl, g7CertShard083_c17, s18]; rfl
  have s16 : checkG7Range 4145 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4145 + 1 = 4146 from rfl, g7CertShard083_c16, s17]; rfl
  have s15 : checkG7Range 4144 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4144 + 1 = 4145 from rfl, g7CertShard083_c15, s16]; rfl
  have s14 : checkG7Range 4143 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4143 + 1 = 4144 from rfl, g7CertShard083_c14, s15]; rfl
  have s13 : checkG7Range 4142 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4142 + 1 = 4143 from rfl, g7CertShard083_c13, s14]; rfl
  have s12 : checkG7Range 4141 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4141 + 1 = 4142 from rfl, g7CertShard083_c12, s13]; rfl
  have s11 : checkG7Range 4140 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4140 + 1 = 4141 from rfl, g7CertShard083_c11, s12]; rfl
  have s10 : checkG7Range 4139 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4139 + 1 = 4140 from rfl, g7CertShard083_c10, s11]; rfl
  have s9 : checkG7Range 4138 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4138 + 1 = 4139 from rfl, g7CertShard083_c9, s10]; rfl
  have s8 : checkG7Range 4137 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4137 + 1 = 4138 from rfl, g7CertShard083_c8, s9]; rfl
  have s7 : checkG7Range 4136 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4136 + 1 = 4137 from rfl, g7CertShard083_c7, s8]; rfl
  have s6 : checkG7Range 4135 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4135 + 1 = 4136 from rfl, g7CertShard083_c6, s7]; rfl
  have s5 : checkG7Range 4134 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4134 + 1 = 4135 from rfl, g7CertShard083_c5, s6]; rfl
  have s4 : checkG7Range 4133 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4133 + 1 = 4134 from rfl, g7CertShard083_c4, s5]; rfl
  have s3 : checkG7Range 4132 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4132 + 1 = 4133 from rfl, g7CertShard083_c3, s4]; rfl
  have s2 : checkG7Range 4131 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4131 + 1 = 4132 from rfl, g7CertShard083_c2, s3]; rfl
  have s1 : checkG7Range 4130 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4130 + 1 = 4131 from rfl, g7CertShard083_c1, s2]; rfl
  rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 4129 + 1 = 4130 from rfl, g7CertShard083_c0, s1]; rfl

end CubicGirth
