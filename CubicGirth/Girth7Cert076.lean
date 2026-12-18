module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c0 : checkG7Range 3901 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c1 : checkG7Range 3902 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c2 : checkG7Range 3903 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c3 : checkG7Range 3904 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c4 : checkG7Range 3905 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c5 : checkG7Range 3906 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c6 : checkG7Range 3907 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c7 : checkG7Range 3908 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c8 : checkG7Range 3909 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c9 : checkG7Range 3910 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c10 : checkG7Range 3911 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c11 : checkG7Range 3912 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c12 : checkG7Range 3913 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c13 : checkG7Range 3914 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c14 : checkG7Range 3915 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c15 : checkG7Range 3916 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c16 : checkG7Range 3917 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c17 : checkG7Range 3918 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c18 : checkG7Range 3919 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c19 : checkG7Range 3920 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c20 : checkG7Range 3921 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c21 : checkG7Range 3922 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c22 : checkG7Range 3923 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c23 : checkG7Range 3924 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c24 : checkG7Range 3925 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c25 : checkG7Range 3926 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c26 : checkG7Range 3927 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c27 : checkG7Range 3928 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c28 : checkG7Range 3929 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c29 : checkG7Range 3930 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c30 : checkG7Range 3931 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c31 : checkG7Range 3932 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c32 : checkG7Range 3933 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c33 : checkG7Range 3934 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard076_c34 : checkG7Range 3935 1 = true := by decide +kernel

theorem g7CertShard076_ok : checkG7Range 3901 35 = true := by
  have s33 : checkG7Range 3934 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 3934 + 1 = 3935 from rfl, g7CertShard076_c33, g7CertShard076_c34]; rfl
  have s32 : checkG7Range 3933 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 3933 + 1 = 3934 from rfl, g7CertShard076_c32, s33]; rfl
  have s31 : checkG7Range 3932 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 3932 + 1 = 3933 from rfl, g7CertShard076_c31, s32]; rfl
  have s30 : checkG7Range 3931 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 3931 + 1 = 3932 from rfl, g7CertShard076_c30, s31]; rfl
  have s29 : checkG7Range 3930 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 3930 + 1 = 3931 from rfl, g7CertShard076_c29, s30]; rfl
  have s28 : checkG7Range 3929 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 3929 + 1 = 3930 from rfl, g7CertShard076_c28, s29]; rfl
  have s27 : checkG7Range 3928 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 3928 + 1 = 3929 from rfl, g7CertShard076_c27, s28]; rfl
  have s26 : checkG7Range 3927 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 3927 + 1 = 3928 from rfl, g7CertShard076_c26, s27]; rfl
  have s25 : checkG7Range 3926 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 3926 + 1 = 3927 from rfl, g7CertShard076_c25, s26]; rfl
  have s24 : checkG7Range 3925 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 3925 + 1 = 3926 from rfl, g7CertShard076_c24, s25]; rfl
  have s23 : checkG7Range 3924 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 3924 + 1 = 3925 from rfl, g7CertShard076_c23, s24]; rfl
  have s22 : checkG7Range 3923 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 3923 + 1 = 3924 from rfl, g7CertShard076_c22, s23]; rfl
  have s21 : checkG7Range 3922 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 3922 + 1 = 3923 from rfl, g7CertShard076_c21, s22]; rfl
  have s20 : checkG7Range 3921 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 3921 + 1 = 3922 from rfl, g7CertShard076_c20, s21]; rfl
  have s19 : checkG7Range 3920 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 3920 + 1 = 3921 from rfl, g7CertShard076_c19, s20]; rfl
  have s18 : checkG7Range 3919 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 3919 + 1 = 3920 from rfl, g7CertShard076_c18, s19]; rfl
  have s17 : checkG7Range 3918 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 3918 + 1 = 3919 from rfl, g7CertShard076_c17, s18]; rfl
  have s16 : checkG7Range 3917 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 3917 + 1 = 3918 from rfl, g7CertShard076_c16, s17]; rfl
  have s15 : checkG7Range 3916 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 3916 + 1 = 3917 from rfl, g7CertShard076_c15, s16]; rfl
  have s14 : checkG7Range 3915 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 3915 + 1 = 3916 from rfl, g7CertShard076_c14, s15]; rfl
  have s13 : checkG7Range 3914 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 3914 + 1 = 3915 from rfl, g7CertShard076_c13, s14]; rfl
  have s12 : checkG7Range 3913 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 3913 + 1 = 3914 from rfl, g7CertShard076_c12, s13]; rfl
  have s11 : checkG7Range 3912 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 3912 + 1 = 3913 from rfl, g7CertShard076_c11, s12]; rfl
  have s10 : checkG7Range 3911 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 3911 + 1 = 3912 from rfl, g7CertShard076_c10, s11]; rfl
  have s9 : checkG7Range 3910 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 3910 + 1 = 3911 from rfl, g7CertShard076_c9, s10]; rfl
  have s8 : checkG7Range 3909 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 3909 + 1 = 3910 from rfl, g7CertShard076_c8, s9]; rfl
  have s7 : checkG7Range 3908 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 3908 + 1 = 3909 from rfl, g7CertShard076_c7, s8]; rfl
  have s6 : checkG7Range 3907 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 3907 + 1 = 3908 from rfl, g7CertShard076_c6, s7]; rfl
  have s5 : checkG7Range 3906 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 3906 + 1 = 3907 from rfl, g7CertShard076_c5, s6]; rfl
  have s4 : checkG7Range 3905 31 = true := by rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 3905 + 1 = 3906 from rfl, g7CertShard076_c4, s5]; rfl
  have s3 : checkG7Range 3904 32 = true := by rw [show (32 : ℕ) = 1 + 31 from rfl, checkG7Range_add, show 3904 + 1 = 3905 from rfl, g7CertShard076_c3, s4]; rfl
  have s2 : checkG7Range 3903 33 = true := by rw [show (33 : ℕ) = 1 + 32 from rfl, checkG7Range_add, show 3903 + 1 = 3904 from rfl, g7CertShard076_c2, s3]; rfl
  have s1 : checkG7Range 3902 34 = true := by rw [show (34 : ℕ) = 1 + 33 from rfl, checkG7Range_add, show 3902 + 1 = 3903 from rfl, g7CertShard076_c1, s2]; rfl
  rw [show (35 : ℕ) = 1 + 34 from rfl, checkG7Range_add, show 3901 + 1 = 3902 from rfl, g7CertShard076_c0, s1]; rfl

end CubicGirth
