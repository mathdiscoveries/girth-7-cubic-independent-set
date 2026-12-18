module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c0 : checkG7Range 4070 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c1 : checkG7Range 4071 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c2 : checkG7Range 4072 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c3 : checkG7Range 4073 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c4 : checkG7Range 4074 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c5 : checkG7Range 4075 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c6 : checkG7Range 4076 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c7 : checkG7Range 4077 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c8 : checkG7Range 4078 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c9 : checkG7Range 4079 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c10 : checkG7Range 4080 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c11 : checkG7Range 4081 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c12 : checkG7Range 4082 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c13 : checkG7Range 4083 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c14 : checkG7Range 4084 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c15 : checkG7Range 4085 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c16 : checkG7Range 4086 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c17 : checkG7Range 4087 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c18 : checkG7Range 4088 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c19 : checkG7Range 4089 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c20 : checkG7Range 4090 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c21 : checkG7Range 4091 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c22 : checkG7Range 4092 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c23 : checkG7Range 4093 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c24 : checkG7Range 4094 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c25 : checkG7Range 4095 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c26 : checkG7Range 4096 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c27 : checkG7Range 4097 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c28 : checkG7Range 4098 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c29 : checkG7Range 4099 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard081_c30 : checkG7Range 4100 1 = true := by decide +kernel

theorem g7CertShard081_ok : checkG7Range 4070 31 = true := by
  have s29 : checkG7Range 4099 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4099 + 1 = 4100 from rfl, g7CertShard081_c29, g7CertShard081_c30]; rfl
  have s28 : checkG7Range 4098 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4098 + 1 = 4099 from rfl, g7CertShard081_c28, s29]; rfl
  have s27 : checkG7Range 4097 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4097 + 1 = 4098 from rfl, g7CertShard081_c27, s28]; rfl
  have s26 : checkG7Range 4096 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4096 + 1 = 4097 from rfl, g7CertShard081_c26, s27]; rfl
  have s25 : checkG7Range 4095 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4095 + 1 = 4096 from rfl, g7CertShard081_c25, s26]; rfl
  have s24 : checkG7Range 4094 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4094 + 1 = 4095 from rfl, g7CertShard081_c24, s25]; rfl
  have s23 : checkG7Range 4093 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4093 + 1 = 4094 from rfl, g7CertShard081_c23, s24]; rfl
  have s22 : checkG7Range 4092 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4092 + 1 = 4093 from rfl, g7CertShard081_c22, s23]; rfl
  have s21 : checkG7Range 4091 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4091 + 1 = 4092 from rfl, g7CertShard081_c21, s22]; rfl
  have s20 : checkG7Range 4090 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4090 + 1 = 4091 from rfl, g7CertShard081_c20, s21]; rfl
  have s19 : checkG7Range 4089 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4089 + 1 = 4090 from rfl, g7CertShard081_c19, s20]; rfl
  have s18 : checkG7Range 4088 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4088 + 1 = 4089 from rfl, g7CertShard081_c18, s19]; rfl
  have s17 : checkG7Range 4087 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4087 + 1 = 4088 from rfl, g7CertShard081_c17, s18]; rfl
  have s16 : checkG7Range 4086 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4086 + 1 = 4087 from rfl, g7CertShard081_c16, s17]; rfl
  have s15 : checkG7Range 4085 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4085 + 1 = 4086 from rfl, g7CertShard081_c15, s16]; rfl
  have s14 : checkG7Range 4084 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4084 + 1 = 4085 from rfl, g7CertShard081_c14, s15]; rfl
  have s13 : checkG7Range 4083 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4083 + 1 = 4084 from rfl, g7CertShard081_c13, s14]; rfl
  have s12 : checkG7Range 4082 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4082 + 1 = 4083 from rfl, g7CertShard081_c12, s13]; rfl
  have s11 : checkG7Range 4081 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4081 + 1 = 4082 from rfl, g7CertShard081_c11, s12]; rfl
  have s10 : checkG7Range 4080 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4080 + 1 = 4081 from rfl, g7CertShard081_c10, s11]; rfl
  have s9 : checkG7Range 4079 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4079 + 1 = 4080 from rfl, g7CertShard081_c9, s10]; rfl
  have s8 : checkG7Range 4078 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4078 + 1 = 4079 from rfl, g7CertShard081_c8, s9]; rfl
  have s7 : checkG7Range 4077 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4077 + 1 = 4078 from rfl, g7CertShard081_c7, s8]; rfl
  have s6 : checkG7Range 4076 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4076 + 1 = 4077 from rfl, g7CertShard081_c6, s7]; rfl
  have s5 : checkG7Range 4075 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4075 + 1 = 4076 from rfl, g7CertShard081_c5, s6]; rfl
  have s4 : checkG7Range 4074 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4074 + 1 = 4075 from rfl, g7CertShard081_c4, s5]; rfl
  have s3 : checkG7Range 4073 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 4073 + 1 = 4074 from rfl, g7CertShard081_c3, s4]; rfl
  have s2 : checkG7Range 4072 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 4072 + 1 = 4073 from rfl, g7CertShard081_c2, s3]; rfl
  have s1 : checkG7Range 4071 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 4071 + 1 = 4072 from rfl, g7CertShard081_c1, s2]; rfl
  rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 4070 + 1 = 4071 from rfl, g7CertShard081_c0, s1]; rfl

end CubicGirth
