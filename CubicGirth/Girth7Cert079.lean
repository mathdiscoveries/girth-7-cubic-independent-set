module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c0 : checkG7Range 4005 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c1 : checkG7Range 4006 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c2 : checkG7Range 4007 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c3 : checkG7Range 4008 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c4 : checkG7Range 4009 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c5 : checkG7Range 4010 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c6 : checkG7Range 4011 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c7 : checkG7Range 4012 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c8 : checkG7Range 4013 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c9 : checkG7Range 4014 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c10 : checkG7Range 4015 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c11 : checkG7Range 4016 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c12 : checkG7Range 4017 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c13 : checkG7Range 4018 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c14 : checkG7Range 4019 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c15 : checkG7Range 4020 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c16 : checkG7Range 4021 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c17 : checkG7Range 4022 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c18 : checkG7Range 4023 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c19 : checkG7Range 4024 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c20 : checkG7Range 4025 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c21 : checkG7Range 4026 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c22 : checkG7Range 4027 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c23 : checkG7Range 4028 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c24 : checkG7Range 4029 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c25 : checkG7Range 4030 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c26 : checkG7Range 4031 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c27 : checkG7Range 4032 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c28 : checkG7Range 4033 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c29 : checkG7Range 4034 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c30 : checkG7Range 4035 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard079_c31 : checkG7Range 4036 1 = true := by decide +kernel

theorem g7CertShard079_ok : checkG7Range 4005 32 = true := by
  have s30 : checkG7Range 4035 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4035 + 1 = 4036 from rfl, g7CertShard079_c30, g7CertShard079_c31]; rfl
  have s29 : checkG7Range 4034 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4034 + 1 = 4035 from rfl, g7CertShard079_c29, s30]; rfl
  have s28 : checkG7Range 4033 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4033 + 1 = 4034 from rfl, g7CertShard079_c28, s29]; rfl
  have s27 : checkG7Range 4032 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4032 + 1 = 4033 from rfl, g7CertShard079_c27, s28]; rfl
  have s26 : checkG7Range 4031 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4031 + 1 = 4032 from rfl, g7CertShard079_c26, s27]; rfl
  have s25 : checkG7Range 4030 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4030 + 1 = 4031 from rfl, g7CertShard079_c25, s26]; rfl
  have s24 : checkG7Range 4029 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4029 + 1 = 4030 from rfl, g7CertShard079_c24, s25]; rfl
  have s23 : checkG7Range 4028 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4028 + 1 = 4029 from rfl, g7CertShard079_c23, s24]; rfl
  have s22 : checkG7Range 4027 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4027 + 1 = 4028 from rfl, g7CertShard079_c22, s23]; rfl
  have s21 : checkG7Range 4026 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4026 + 1 = 4027 from rfl, g7CertShard079_c21, s22]; rfl
  have s20 : checkG7Range 4025 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4025 + 1 = 4026 from rfl, g7CertShard079_c20, s21]; rfl
  have s19 : checkG7Range 4024 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4024 + 1 = 4025 from rfl, g7CertShard079_c19, s20]; rfl
  have s18 : checkG7Range 4023 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4023 + 1 = 4024 from rfl, g7CertShard079_c18, s19]; rfl
  have s17 : checkG7Range 4022 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4022 + 1 = 4023 from rfl, g7CertShard079_c17, s18]; rfl
  have s16 : checkG7Range 4021 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4021 + 1 = 4022 from rfl, g7CertShard079_c16, s17]; rfl
  have s15 : checkG7Range 4020 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4020 + 1 = 4021 from rfl, g7CertShard079_c15, s16]; rfl
  have s14 : checkG7Range 4019 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4019 + 1 = 4020 from rfl, g7CertShard079_c14, s15]; rfl
  have s13 : checkG7Range 4018 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4018 + 1 = 4019 from rfl, g7CertShard079_c13, s14]; rfl
  have s12 : checkG7Range 4017 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4017 + 1 = 4018 from rfl, g7CertShard079_c12, s13]; rfl
  have s11 : checkG7Range 4016 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4016 + 1 = 4017 from rfl, g7CertShard079_c11, s12]; rfl
  have s10 : checkG7Range 4015 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4015 + 1 = 4016 from rfl, g7CertShard079_c10, s11]; rfl
  have s9 : checkG7Range 4014 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4014 + 1 = 4015 from rfl, g7CertShard079_c9, s10]; rfl
  have s8 : checkG7Range 4013 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4013 + 1 = 4014 from rfl, g7CertShard079_c8, s9]; rfl
  have s7 : checkG7Range 4012 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4012 + 1 = 4013 from rfl, g7CertShard079_c7, s8]; rfl
  have s6 : checkG7Range 4011 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4011 + 1 = 4012 from rfl, g7CertShard079_c6, s7]; rfl
  have s5 : checkG7Range 4010 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4010 + 1 = 4011 from rfl, g7CertShard079_c5, s6]; rfl
  have s4 : checkG7Range 4009 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 4009 + 1 = 4010 from rfl, g7CertShard079_c4, s5]; rfl
  have s3 : checkG7Range 4008 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 4008 + 1 = 4009 from rfl, g7CertShard079_c3, s4]; rfl
  have s2 : checkG7Range 4007 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 4007 + 1 = 4008 from rfl, g7CertShard079_c2, s3]; rfl
  have s1 : checkG7Range 4006 31 = true := by rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 4006 + 1 = 4007 from rfl, g7CertShard079_c1, s2]; rfl
  rw [show (32 : ℕ) = 1 + 31 from rfl, checkG7Range_add, show 4005 + 1 = 4006 from rfl, g7CertShard079_c0, s1]; rfl

end CubicGirth
