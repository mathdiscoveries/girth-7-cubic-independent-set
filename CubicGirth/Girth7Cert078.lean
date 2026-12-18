module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c0 : checkG7Range 3974 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c1 : checkG7Range 3975 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c2 : checkG7Range 3976 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c3 : checkG7Range 3977 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c4 : checkG7Range 3978 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c5 : checkG7Range 3979 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c6 : checkG7Range 3980 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c7 : checkG7Range 3981 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c8 : checkG7Range 3982 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c9 : checkG7Range 3983 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c10 : checkG7Range 3984 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c11 : checkG7Range 3985 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c12 : checkG7Range 3986 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c13 : checkG7Range 3987 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c14 : checkG7Range 3988 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c15 : checkG7Range 3989 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c16 : checkG7Range 3990 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c17 : checkG7Range 3991 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c18 : checkG7Range 3992 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c19 : checkG7Range 3993 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c20 : checkG7Range 3994 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c21 : checkG7Range 3995 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c22 : checkG7Range 3996 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c23 : checkG7Range 3997 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c24 : checkG7Range 3998 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c25 : checkG7Range 3999 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c26 : checkG7Range 4000 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c27 : checkG7Range 4001 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c28 : checkG7Range 4002 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c29 : checkG7Range 4003 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard078_c30 : checkG7Range 4004 1 = true := by decide +kernel

theorem g7CertShard078_ok : checkG7Range 3974 31 = true := by
  have s29 : checkG7Range 4003 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4003 + 1 = 4004 from rfl, g7CertShard078_c29, g7CertShard078_c30]; rfl
  have s28 : checkG7Range 4002 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4002 + 1 = 4003 from rfl, g7CertShard078_c28, s29]; rfl
  have s27 : checkG7Range 4001 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4001 + 1 = 4002 from rfl, g7CertShard078_c27, s28]; rfl
  have s26 : checkG7Range 4000 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4000 + 1 = 4001 from rfl, g7CertShard078_c26, s27]; rfl
  have s25 : checkG7Range 3999 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 3999 + 1 = 4000 from rfl, g7CertShard078_c25, s26]; rfl
  have s24 : checkG7Range 3998 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 3998 + 1 = 3999 from rfl, g7CertShard078_c24, s25]; rfl
  have s23 : checkG7Range 3997 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 3997 + 1 = 3998 from rfl, g7CertShard078_c23, s24]; rfl
  have s22 : checkG7Range 3996 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 3996 + 1 = 3997 from rfl, g7CertShard078_c22, s23]; rfl
  have s21 : checkG7Range 3995 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 3995 + 1 = 3996 from rfl, g7CertShard078_c21, s22]; rfl
  have s20 : checkG7Range 3994 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 3994 + 1 = 3995 from rfl, g7CertShard078_c20, s21]; rfl
  have s19 : checkG7Range 3993 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 3993 + 1 = 3994 from rfl, g7CertShard078_c19, s20]; rfl
  have s18 : checkG7Range 3992 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 3992 + 1 = 3993 from rfl, g7CertShard078_c18, s19]; rfl
  have s17 : checkG7Range 3991 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 3991 + 1 = 3992 from rfl, g7CertShard078_c17, s18]; rfl
  have s16 : checkG7Range 3990 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 3990 + 1 = 3991 from rfl, g7CertShard078_c16, s17]; rfl
  have s15 : checkG7Range 3989 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 3989 + 1 = 3990 from rfl, g7CertShard078_c15, s16]; rfl
  have s14 : checkG7Range 3988 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 3988 + 1 = 3989 from rfl, g7CertShard078_c14, s15]; rfl
  have s13 : checkG7Range 3987 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 3987 + 1 = 3988 from rfl, g7CertShard078_c13, s14]; rfl
  have s12 : checkG7Range 3986 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 3986 + 1 = 3987 from rfl, g7CertShard078_c12, s13]; rfl
  have s11 : checkG7Range 3985 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 3985 + 1 = 3986 from rfl, g7CertShard078_c11, s12]; rfl
  have s10 : checkG7Range 3984 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 3984 + 1 = 3985 from rfl, g7CertShard078_c10, s11]; rfl
  have s9 : checkG7Range 3983 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 3983 + 1 = 3984 from rfl, g7CertShard078_c9, s10]; rfl
  have s8 : checkG7Range 3982 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 3982 + 1 = 3983 from rfl, g7CertShard078_c8, s9]; rfl
  have s7 : checkG7Range 3981 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 3981 + 1 = 3982 from rfl, g7CertShard078_c7, s8]; rfl
  have s6 : checkG7Range 3980 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 3980 + 1 = 3981 from rfl, g7CertShard078_c6, s7]; rfl
  have s5 : checkG7Range 3979 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 3979 + 1 = 3980 from rfl, g7CertShard078_c5, s6]; rfl
  have s4 : checkG7Range 3978 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 3978 + 1 = 3979 from rfl, g7CertShard078_c4, s5]; rfl
  have s3 : checkG7Range 3977 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 3977 + 1 = 3978 from rfl, g7CertShard078_c3, s4]; rfl
  have s2 : checkG7Range 3976 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 3976 + 1 = 3977 from rfl, g7CertShard078_c2, s3]; rfl
  have s1 : checkG7Range 3975 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 3975 + 1 = 3976 from rfl, g7CertShard078_c1, s2]; rfl
  rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 3974 + 1 = 3975 from rfl, g7CertShard078_c0, s1]; rfl

end CubicGirth
