module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c0 : checkG7Range 3716 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c1 : checkG7Range 3717 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c2 : checkG7Range 3718 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c3 : checkG7Range 3719 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c4 : checkG7Range 3720 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c5 : checkG7Range 3721 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c6 : checkG7Range 3722 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c7 : checkG7Range 3723 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c8 : checkG7Range 3724 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c9 : checkG7Range 3725 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c10 : checkG7Range 3726 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c11 : checkG7Range 3727 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c12 : checkG7Range 3728 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c13 : checkG7Range 3729 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c14 : checkG7Range 3730 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c15 : checkG7Range 3731 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c16 : checkG7Range 3732 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c17 : checkG7Range 3733 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c18 : checkG7Range 3734 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c19 : checkG7Range 3735 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c20 : checkG7Range 3736 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c21 : checkG7Range 3737 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c22 : checkG7Range 3738 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c23 : checkG7Range 3739 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c24 : checkG7Range 3740 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c25 : checkG7Range 3741 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c26 : checkG7Range 3742 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c27 : checkG7Range 3743 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c28 : checkG7Range 3744 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c29 : checkG7Range 3745 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c30 : checkG7Range 3746 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c31 : checkG7Range 3747 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c32 : checkG7Range 3748 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c33 : checkG7Range 3749 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c34 : checkG7Range 3750 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard071_c35 : checkG7Range 3751 1 = true := by decide +kernel

theorem g7CertShard071_ok : checkG7Range 3716 36 = true := by
  have s34 : checkG7Range 3750 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 3750 + 1 = 3751 from rfl, g7CertShard071_c34, g7CertShard071_c35]; rfl
  have s33 : checkG7Range 3749 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 3749 + 1 = 3750 from rfl, g7CertShard071_c33, s34]; rfl
  have s32 : checkG7Range 3748 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 3748 + 1 = 3749 from rfl, g7CertShard071_c32, s33]; rfl
  have s31 : checkG7Range 3747 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 3747 + 1 = 3748 from rfl, g7CertShard071_c31, s32]; rfl
  have s30 : checkG7Range 3746 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 3746 + 1 = 3747 from rfl, g7CertShard071_c30, s31]; rfl
  have s29 : checkG7Range 3745 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 3745 + 1 = 3746 from rfl, g7CertShard071_c29, s30]; rfl
  have s28 : checkG7Range 3744 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 3744 + 1 = 3745 from rfl, g7CertShard071_c28, s29]; rfl
  have s27 : checkG7Range 3743 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 3743 + 1 = 3744 from rfl, g7CertShard071_c27, s28]; rfl
  have s26 : checkG7Range 3742 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 3742 + 1 = 3743 from rfl, g7CertShard071_c26, s27]; rfl
  have s25 : checkG7Range 3741 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 3741 + 1 = 3742 from rfl, g7CertShard071_c25, s26]; rfl
  have s24 : checkG7Range 3740 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 3740 + 1 = 3741 from rfl, g7CertShard071_c24, s25]; rfl
  have s23 : checkG7Range 3739 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 3739 + 1 = 3740 from rfl, g7CertShard071_c23, s24]; rfl
  have s22 : checkG7Range 3738 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 3738 + 1 = 3739 from rfl, g7CertShard071_c22, s23]; rfl
  have s21 : checkG7Range 3737 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 3737 + 1 = 3738 from rfl, g7CertShard071_c21, s22]; rfl
  have s20 : checkG7Range 3736 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 3736 + 1 = 3737 from rfl, g7CertShard071_c20, s21]; rfl
  have s19 : checkG7Range 3735 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 3735 + 1 = 3736 from rfl, g7CertShard071_c19, s20]; rfl
  have s18 : checkG7Range 3734 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 3734 + 1 = 3735 from rfl, g7CertShard071_c18, s19]; rfl
  have s17 : checkG7Range 3733 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 3733 + 1 = 3734 from rfl, g7CertShard071_c17, s18]; rfl
  have s16 : checkG7Range 3732 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 3732 + 1 = 3733 from rfl, g7CertShard071_c16, s17]; rfl
  have s15 : checkG7Range 3731 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 3731 + 1 = 3732 from rfl, g7CertShard071_c15, s16]; rfl
  have s14 : checkG7Range 3730 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 3730 + 1 = 3731 from rfl, g7CertShard071_c14, s15]; rfl
  have s13 : checkG7Range 3729 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 3729 + 1 = 3730 from rfl, g7CertShard071_c13, s14]; rfl
  have s12 : checkG7Range 3728 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 3728 + 1 = 3729 from rfl, g7CertShard071_c12, s13]; rfl
  have s11 : checkG7Range 3727 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 3727 + 1 = 3728 from rfl, g7CertShard071_c11, s12]; rfl
  have s10 : checkG7Range 3726 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 3726 + 1 = 3727 from rfl, g7CertShard071_c10, s11]; rfl
  have s9 : checkG7Range 3725 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 3725 + 1 = 3726 from rfl, g7CertShard071_c9, s10]; rfl
  have s8 : checkG7Range 3724 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 3724 + 1 = 3725 from rfl, g7CertShard071_c8, s9]; rfl
  have s7 : checkG7Range 3723 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 3723 + 1 = 3724 from rfl, g7CertShard071_c7, s8]; rfl
  have s6 : checkG7Range 3722 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 3722 + 1 = 3723 from rfl, g7CertShard071_c6, s7]; rfl
  have s5 : checkG7Range 3721 31 = true := by rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 3721 + 1 = 3722 from rfl, g7CertShard071_c5, s6]; rfl
  have s4 : checkG7Range 3720 32 = true := by rw [show (32 : ℕ) = 1 + 31 from rfl, checkG7Range_add, show 3720 + 1 = 3721 from rfl, g7CertShard071_c4, s5]; rfl
  have s3 : checkG7Range 3719 33 = true := by rw [show (33 : ℕ) = 1 + 32 from rfl, checkG7Range_add, show 3719 + 1 = 3720 from rfl, g7CertShard071_c3, s4]; rfl
  have s2 : checkG7Range 3718 34 = true := by rw [show (34 : ℕ) = 1 + 33 from rfl, checkG7Range_add, show 3718 + 1 = 3719 from rfl, g7CertShard071_c2, s3]; rfl
  have s1 : checkG7Range 3717 35 = true := by rw [show (35 : ℕ) = 1 + 34 from rfl, checkG7Range_add, show 3717 + 1 = 3718 from rfl, g7CertShard071_c1, s2]; rfl
  rw [show (36 : ℕ) = 1 + 35 from rfl, checkG7Range_add, show 3716 + 1 = 3717 from rfl, g7CertShard071_c0, s1]; rfl

end CubicGirth
