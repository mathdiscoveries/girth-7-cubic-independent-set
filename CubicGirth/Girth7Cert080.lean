module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c0 : checkG7Range 4037 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c1 : checkG7Range 4038 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c2 : checkG7Range 4039 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c3 : checkG7Range 4040 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c4 : checkG7Range 4041 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c5 : checkG7Range 4042 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c6 : checkG7Range 4043 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c7 : checkG7Range 4044 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c8 : checkG7Range 4045 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c9 : checkG7Range 4046 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c10 : checkG7Range 4047 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c11 : checkG7Range 4048 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c12 : checkG7Range 4049 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c13 : checkG7Range 4050 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c14 : checkG7Range 4051 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c15 : checkG7Range 4052 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c16 : checkG7Range 4053 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c17 : checkG7Range 4054 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c18 : checkG7Range 4055 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c19 : checkG7Range 4056 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c20 : checkG7Range 4057 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c21 : checkG7Range 4058 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c22 : checkG7Range 4059 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c23 : checkG7Range 4060 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c24 : checkG7Range 4061 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c25 : checkG7Range 4062 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c26 : checkG7Range 4063 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c27 : checkG7Range 4064 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c28 : checkG7Range 4065 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c29 : checkG7Range 4066 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c30 : checkG7Range 4067 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c31 : checkG7Range 4068 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard080_c32 : checkG7Range 4069 1 = true := by decide +kernel

theorem g7CertShard080_ok : checkG7Range 4037 33 = true := by
  have s31 : checkG7Range 4068 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4068 + 1 = 4069 from rfl, g7CertShard080_c31, g7CertShard080_c32]; rfl
  have s30 : checkG7Range 4067 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4067 + 1 = 4068 from rfl, g7CertShard080_c30, s31]; rfl
  have s29 : checkG7Range 4066 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4066 + 1 = 4067 from rfl, g7CertShard080_c29, s30]; rfl
  have s28 : checkG7Range 4065 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4065 + 1 = 4066 from rfl, g7CertShard080_c28, s29]; rfl
  have s27 : checkG7Range 4064 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4064 + 1 = 4065 from rfl, g7CertShard080_c27, s28]; rfl
  have s26 : checkG7Range 4063 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4063 + 1 = 4064 from rfl, g7CertShard080_c26, s27]; rfl
  have s25 : checkG7Range 4062 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4062 + 1 = 4063 from rfl, g7CertShard080_c25, s26]; rfl
  have s24 : checkG7Range 4061 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4061 + 1 = 4062 from rfl, g7CertShard080_c24, s25]; rfl
  have s23 : checkG7Range 4060 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4060 + 1 = 4061 from rfl, g7CertShard080_c23, s24]; rfl
  have s22 : checkG7Range 4059 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4059 + 1 = 4060 from rfl, g7CertShard080_c22, s23]; rfl
  have s21 : checkG7Range 4058 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4058 + 1 = 4059 from rfl, g7CertShard080_c21, s22]; rfl
  have s20 : checkG7Range 4057 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4057 + 1 = 4058 from rfl, g7CertShard080_c20, s21]; rfl
  have s19 : checkG7Range 4056 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4056 + 1 = 4057 from rfl, g7CertShard080_c19, s20]; rfl
  have s18 : checkG7Range 4055 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4055 + 1 = 4056 from rfl, g7CertShard080_c18, s19]; rfl
  have s17 : checkG7Range 4054 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4054 + 1 = 4055 from rfl, g7CertShard080_c17, s18]; rfl
  have s16 : checkG7Range 4053 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4053 + 1 = 4054 from rfl, g7CertShard080_c16, s17]; rfl
  have s15 : checkG7Range 4052 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4052 + 1 = 4053 from rfl, g7CertShard080_c15, s16]; rfl
  have s14 : checkG7Range 4051 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4051 + 1 = 4052 from rfl, g7CertShard080_c14, s15]; rfl
  have s13 : checkG7Range 4050 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4050 + 1 = 4051 from rfl, g7CertShard080_c13, s14]; rfl
  have s12 : checkG7Range 4049 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4049 + 1 = 4050 from rfl, g7CertShard080_c12, s13]; rfl
  have s11 : checkG7Range 4048 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4048 + 1 = 4049 from rfl, g7CertShard080_c11, s12]; rfl
  have s10 : checkG7Range 4047 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4047 + 1 = 4048 from rfl, g7CertShard080_c10, s11]; rfl
  have s9 : checkG7Range 4046 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4046 + 1 = 4047 from rfl, g7CertShard080_c9, s10]; rfl
  have s8 : checkG7Range 4045 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4045 + 1 = 4046 from rfl, g7CertShard080_c8, s9]; rfl
  have s7 : checkG7Range 4044 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4044 + 1 = 4045 from rfl, g7CertShard080_c7, s8]; rfl
  have s6 : checkG7Range 4043 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4043 + 1 = 4044 from rfl, g7CertShard080_c6, s7]; rfl
  have s5 : checkG7Range 4042 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 4042 + 1 = 4043 from rfl, g7CertShard080_c5, s6]; rfl
  have s4 : checkG7Range 4041 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 4041 + 1 = 4042 from rfl, g7CertShard080_c4, s5]; rfl
  have s3 : checkG7Range 4040 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 4040 + 1 = 4041 from rfl, g7CertShard080_c3, s4]; rfl
  have s2 : checkG7Range 4039 31 = true := by rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 4039 + 1 = 4040 from rfl, g7CertShard080_c2, s3]; rfl
  have s1 : checkG7Range 4038 32 = true := by rw [show (32 : ℕ) = 1 + 31 from rfl, checkG7Range_add, show 4038 + 1 = 4039 from rfl, g7CertShard080_c1, s2]; rfl
  rw [show (33 : ℕ) = 1 + 32 from rfl, checkG7Range_add, show 4037 + 1 = 4038 from rfl, g7CertShard080_c0, s1]; rfl

end CubicGirth
