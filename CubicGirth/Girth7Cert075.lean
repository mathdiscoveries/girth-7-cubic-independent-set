module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c0 : checkG7Range 3865 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c1 : checkG7Range 3866 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c2 : checkG7Range 3867 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c3 : checkG7Range 3868 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c4 : checkG7Range 3869 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c5 : checkG7Range 3870 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c6 : checkG7Range 3871 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c7 : checkG7Range 3872 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c8 : checkG7Range 3873 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c9 : checkG7Range 3874 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c10 : checkG7Range 3875 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c11 : checkG7Range 3876 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c12 : checkG7Range 3877 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c13 : checkG7Range 3878 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c14 : checkG7Range 3879 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c15 : checkG7Range 3880 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c16 : checkG7Range 3881 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c17 : checkG7Range 3882 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c18 : checkG7Range 3883 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c19 : checkG7Range 3884 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c20 : checkG7Range 3885 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c21 : checkG7Range 3886 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c22 : checkG7Range 3887 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c23 : checkG7Range 3888 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c24 : checkG7Range 3889 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c25 : checkG7Range 3890 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c26 : checkG7Range 3891 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c27 : checkG7Range 3892 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c28 : checkG7Range 3893 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c29 : checkG7Range 3894 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c30 : checkG7Range 3895 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c31 : checkG7Range 3896 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c32 : checkG7Range 3897 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c33 : checkG7Range 3898 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c34 : checkG7Range 3899 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard075_c35 : checkG7Range 3900 1 = true := by decide +kernel

theorem g7CertShard075_ok : checkG7Range 3865 36 = true := by
  have s34 : checkG7Range 3899 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 3899 + 1 = 3900 from rfl, g7CertShard075_c34, g7CertShard075_c35]; rfl
  have s33 : checkG7Range 3898 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 3898 + 1 = 3899 from rfl, g7CertShard075_c33, s34]; rfl
  have s32 : checkG7Range 3897 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 3897 + 1 = 3898 from rfl, g7CertShard075_c32, s33]; rfl
  have s31 : checkG7Range 3896 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 3896 + 1 = 3897 from rfl, g7CertShard075_c31, s32]; rfl
  have s30 : checkG7Range 3895 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 3895 + 1 = 3896 from rfl, g7CertShard075_c30, s31]; rfl
  have s29 : checkG7Range 3894 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 3894 + 1 = 3895 from rfl, g7CertShard075_c29, s30]; rfl
  have s28 : checkG7Range 3893 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 3893 + 1 = 3894 from rfl, g7CertShard075_c28, s29]; rfl
  have s27 : checkG7Range 3892 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 3892 + 1 = 3893 from rfl, g7CertShard075_c27, s28]; rfl
  have s26 : checkG7Range 3891 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 3891 + 1 = 3892 from rfl, g7CertShard075_c26, s27]; rfl
  have s25 : checkG7Range 3890 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 3890 + 1 = 3891 from rfl, g7CertShard075_c25, s26]; rfl
  have s24 : checkG7Range 3889 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 3889 + 1 = 3890 from rfl, g7CertShard075_c24, s25]; rfl
  have s23 : checkG7Range 3888 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 3888 + 1 = 3889 from rfl, g7CertShard075_c23, s24]; rfl
  have s22 : checkG7Range 3887 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 3887 + 1 = 3888 from rfl, g7CertShard075_c22, s23]; rfl
  have s21 : checkG7Range 3886 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 3886 + 1 = 3887 from rfl, g7CertShard075_c21, s22]; rfl
  have s20 : checkG7Range 3885 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 3885 + 1 = 3886 from rfl, g7CertShard075_c20, s21]; rfl
  have s19 : checkG7Range 3884 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 3884 + 1 = 3885 from rfl, g7CertShard075_c19, s20]; rfl
  have s18 : checkG7Range 3883 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 3883 + 1 = 3884 from rfl, g7CertShard075_c18, s19]; rfl
  have s17 : checkG7Range 3882 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 3882 + 1 = 3883 from rfl, g7CertShard075_c17, s18]; rfl
  have s16 : checkG7Range 3881 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 3881 + 1 = 3882 from rfl, g7CertShard075_c16, s17]; rfl
  have s15 : checkG7Range 3880 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 3880 + 1 = 3881 from rfl, g7CertShard075_c15, s16]; rfl
  have s14 : checkG7Range 3879 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 3879 + 1 = 3880 from rfl, g7CertShard075_c14, s15]; rfl
  have s13 : checkG7Range 3878 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 3878 + 1 = 3879 from rfl, g7CertShard075_c13, s14]; rfl
  have s12 : checkG7Range 3877 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 3877 + 1 = 3878 from rfl, g7CertShard075_c12, s13]; rfl
  have s11 : checkG7Range 3876 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 3876 + 1 = 3877 from rfl, g7CertShard075_c11, s12]; rfl
  have s10 : checkG7Range 3875 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 3875 + 1 = 3876 from rfl, g7CertShard075_c10, s11]; rfl
  have s9 : checkG7Range 3874 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 3874 + 1 = 3875 from rfl, g7CertShard075_c9, s10]; rfl
  have s8 : checkG7Range 3873 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 3873 + 1 = 3874 from rfl, g7CertShard075_c8, s9]; rfl
  have s7 : checkG7Range 3872 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 3872 + 1 = 3873 from rfl, g7CertShard075_c7, s8]; rfl
  have s6 : checkG7Range 3871 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 3871 + 1 = 3872 from rfl, g7CertShard075_c6, s7]; rfl
  have s5 : checkG7Range 3870 31 = true := by rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 3870 + 1 = 3871 from rfl, g7CertShard075_c5, s6]; rfl
  have s4 : checkG7Range 3869 32 = true := by rw [show (32 : ℕ) = 1 + 31 from rfl, checkG7Range_add, show 3869 + 1 = 3870 from rfl, g7CertShard075_c4, s5]; rfl
  have s3 : checkG7Range 3868 33 = true := by rw [show (33 : ℕ) = 1 + 32 from rfl, checkG7Range_add, show 3868 + 1 = 3869 from rfl, g7CertShard075_c3, s4]; rfl
  have s2 : checkG7Range 3867 34 = true := by rw [show (34 : ℕ) = 1 + 33 from rfl, checkG7Range_add, show 3867 + 1 = 3868 from rfl, g7CertShard075_c2, s3]; rfl
  have s1 : checkG7Range 3866 35 = true := by rw [show (35 : ℕ) = 1 + 34 from rfl, checkG7Range_add, show 3866 + 1 = 3867 from rfl, g7CertShard075_c1, s2]; rfl
  rw [show (36 : ℕ) = 1 + 35 from rfl, checkG7Range_add, show 3865 + 1 = 3866 from rfl, g7CertShard075_c0, s1]; rfl

end CubicGirth
