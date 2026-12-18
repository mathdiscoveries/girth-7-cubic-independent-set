module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c0 : checkG7Range 4101 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c1 : checkG7Range 4102 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c2 : checkG7Range 4103 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c3 : checkG7Range 4104 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c4 : checkG7Range 4105 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c5 : checkG7Range 4106 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c6 : checkG7Range 4107 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c7 : checkG7Range 4108 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c8 : checkG7Range 4109 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c9 : checkG7Range 4110 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c10 : checkG7Range 4111 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c11 : checkG7Range 4112 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c12 : checkG7Range 4113 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c13 : checkG7Range 4114 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c14 : checkG7Range 4115 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c15 : checkG7Range 4116 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c16 : checkG7Range 4117 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c17 : checkG7Range 4118 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c18 : checkG7Range 4119 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c19 : checkG7Range 4120 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c20 : checkG7Range 4121 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c21 : checkG7Range 4122 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c22 : checkG7Range 4123 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c23 : checkG7Range 4124 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c24 : checkG7Range 4125 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c25 : checkG7Range 4126 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c26 : checkG7Range 4127 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard082_c27 : checkG7Range 4128 1 = true := by decide +kernel

theorem g7CertShard082_ok : checkG7Range 4101 28 = true := by
  have s26 : checkG7Range 4127 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4127 + 1 = 4128 from rfl, g7CertShard082_c26, g7CertShard082_c27]; rfl
  have s25 : checkG7Range 4126 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4126 + 1 = 4127 from rfl, g7CertShard082_c25, s26]; rfl
  have s24 : checkG7Range 4125 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4125 + 1 = 4126 from rfl, g7CertShard082_c24, s25]; rfl
  have s23 : checkG7Range 4124 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4124 + 1 = 4125 from rfl, g7CertShard082_c23, s24]; rfl
  have s22 : checkG7Range 4123 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4123 + 1 = 4124 from rfl, g7CertShard082_c22, s23]; rfl
  have s21 : checkG7Range 4122 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4122 + 1 = 4123 from rfl, g7CertShard082_c21, s22]; rfl
  have s20 : checkG7Range 4121 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4121 + 1 = 4122 from rfl, g7CertShard082_c20, s21]; rfl
  have s19 : checkG7Range 4120 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4120 + 1 = 4121 from rfl, g7CertShard082_c19, s20]; rfl
  have s18 : checkG7Range 4119 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4119 + 1 = 4120 from rfl, g7CertShard082_c18, s19]; rfl
  have s17 : checkG7Range 4118 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4118 + 1 = 4119 from rfl, g7CertShard082_c17, s18]; rfl
  have s16 : checkG7Range 4117 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4117 + 1 = 4118 from rfl, g7CertShard082_c16, s17]; rfl
  have s15 : checkG7Range 4116 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4116 + 1 = 4117 from rfl, g7CertShard082_c15, s16]; rfl
  have s14 : checkG7Range 4115 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4115 + 1 = 4116 from rfl, g7CertShard082_c14, s15]; rfl
  have s13 : checkG7Range 4114 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4114 + 1 = 4115 from rfl, g7CertShard082_c13, s14]; rfl
  have s12 : checkG7Range 4113 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4113 + 1 = 4114 from rfl, g7CertShard082_c12, s13]; rfl
  have s11 : checkG7Range 4112 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4112 + 1 = 4113 from rfl, g7CertShard082_c11, s12]; rfl
  have s10 : checkG7Range 4111 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4111 + 1 = 4112 from rfl, g7CertShard082_c10, s11]; rfl
  have s9 : checkG7Range 4110 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4110 + 1 = 4111 from rfl, g7CertShard082_c9, s10]; rfl
  have s8 : checkG7Range 4109 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4109 + 1 = 4110 from rfl, g7CertShard082_c8, s9]; rfl
  have s7 : checkG7Range 4108 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4108 + 1 = 4109 from rfl, g7CertShard082_c7, s8]; rfl
  have s6 : checkG7Range 4107 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4107 + 1 = 4108 from rfl, g7CertShard082_c6, s7]; rfl
  have s5 : checkG7Range 4106 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4106 + 1 = 4107 from rfl, g7CertShard082_c5, s6]; rfl
  have s4 : checkG7Range 4105 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4105 + 1 = 4106 from rfl, g7CertShard082_c4, s5]; rfl
  have s3 : checkG7Range 4104 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4104 + 1 = 4105 from rfl, g7CertShard082_c3, s4]; rfl
  have s2 : checkG7Range 4103 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4103 + 1 = 4104 from rfl, g7CertShard082_c2, s3]; rfl
  have s1 : checkG7Range 4102 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4102 + 1 = 4103 from rfl, g7CertShard082_c1, s2]; rfl
  rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 4101 + 1 = 4102 from rfl, g7CertShard082_c0, s1]; rfl

end CubicGirth
