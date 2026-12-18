module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c0 : checkG7Range 3792 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c1 : checkG7Range 3793 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c2 : checkG7Range 3794 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c3 : checkG7Range 3795 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c4 : checkG7Range 3796 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c5 : checkG7Range 3797 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c6 : checkG7Range 3798 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c7 : checkG7Range 3799 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c8 : checkG7Range 3800 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c9 : checkG7Range 3801 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c10 : checkG7Range 3802 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c11 : checkG7Range 3803 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c12 : checkG7Range 3804 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c13 : checkG7Range 3805 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c14 : checkG7Range 3806 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c15 : checkG7Range 3807 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c16 : checkG7Range 3808 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c17 : checkG7Range 3809 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c18 : checkG7Range 3810 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c19 : checkG7Range 3811 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c20 : checkG7Range 3812 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c21 : checkG7Range 3813 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c22 : checkG7Range 3814 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c23 : checkG7Range 3815 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c24 : checkG7Range 3816 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c25 : checkG7Range 3817 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c26 : checkG7Range 3818 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c27 : checkG7Range 3819 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c28 : checkG7Range 3820 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c29 : checkG7Range 3821 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c30 : checkG7Range 3822 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c31 : checkG7Range 3823 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c32 : checkG7Range 3824 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c33 : checkG7Range 3825 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard073_c34 : checkG7Range 3826 1 = true := by decide +kernel

theorem g7CertShard073_ok : checkG7Range 3792 35 = true := by
  have s33 : checkG7Range 3825 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 3825 + 1 = 3826 from rfl, g7CertShard073_c33, g7CertShard073_c34]; rfl
  have s32 : checkG7Range 3824 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 3824 + 1 = 3825 from rfl, g7CertShard073_c32, s33]; rfl
  have s31 : checkG7Range 3823 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 3823 + 1 = 3824 from rfl, g7CertShard073_c31, s32]; rfl
  have s30 : checkG7Range 3822 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 3822 + 1 = 3823 from rfl, g7CertShard073_c30, s31]; rfl
  have s29 : checkG7Range 3821 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 3821 + 1 = 3822 from rfl, g7CertShard073_c29, s30]; rfl
  have s28 : checkG7Range 3820 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 3820 + 1 = 3821 from rfl, g7CertShard073_c28, s29]; rfl
  have s27 : checkG7Range 3819 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 3819 + 1 = 3820 from rfl, g7CertShard073_c27, s28]; rfl
  have s26 : checkG7Range 3818 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 3818 + 1 = 3819 from rfl, g7CertShard073_c26, s27]; rfl
  have s25 : checkG7Range 3817 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 3817 + 1 = 3818 from rfl, g7CertShard073_c25, s26]; rfl
  have s24 : checkG7Range 3816 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 3816 + 1 = 3817 from rfl, g7CertShard073_c24, s25]; rfl
  have s23 : checkG7Range 3815 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 3815 + 1 = 3816 from rfl, g7CertShard073_c23, s24]; rfl
  have s22 : checkG7Range 3814 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 3814 + 1 = 3815 from rfl, g7CertShard073_c22, s23]; rfl
  have s21 : checkG7Range 3813 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 3813 + 1 = 3814 from rfl, g7CertShard073_c21, s22]; rfl
  have s20 : checkG7Range 3812 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 3812 + 1 = 3813 from rfl, g7CertShard073_c20, s21]; rfl
  have s19 : checkG7Range 3811 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 3811 + 1 = 3812 from rfl, g7CertShard073_c19, s20]; rfl
  have s18 : checkG7Range 3810 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 3810 + 1 = 3811 from rfl, g7CertShard073_c18, s19]; rfl
  have s17 : checkG7Range 3809 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 3809 + 1 = 3810 from rfl, g7CertShard073_c17, s18]; rfl
  have s16 : checkG7Range 3808 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 3808 + 1 = 3809 from rfl, g7CertShard073_c16, s17]; rfl
  have s15 : checkG7Range 3807 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 3807 + 1 = 3808 from rfl, g7CertShard073_c15, s16]; rfl
  have s14 : checkG7Range 3806 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 3806 + 1 = 3807 from rfl, g7CertShard073_c14, s15]; rfl
  have s13 : checkG7Range 3805 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 3805 + 1 = 3806 from rfl, g7CertShard073_c13, s14]; rfl
  have s12 : checkG7Range 3804 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 3804 + 1 = 3805 from rfl, g7CertShard073_c12, s13]; rfl
  have s11 : checkG7Range 3803 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 3803 + 1 = 3804 from rfl, g7CertShard073_c11, s12]; rfl
  have s10 : checkG7Range 3802 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 3802 + 1 = 3803 from rfl, g7CertShard073_c10, s11]; rfl
  have s9 : checkG7Range 3801 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 3801 + 1 = 3802 from rfl, g7CertShard073_c9, s10]; rfl
  have s8 : checkG7Range 3800 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 3800 + 1 = 3801 from rfl, g7CertShard073_c8, s9]; rfl
  have s7 : checkG7Range 3799 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 3799 + 1 = 3800 from rfl, g7CertShard073_c7, s8]; rfl
  have s6 : checkG7Range 3798 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 3798 + 1 = 3799 from rfl, g7CertShard073_c6, s7]; rfl
  have s5 : checkG7Range 3797 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 3797 + 1 = 3798 from rfl, g7CertShard073_c5, s6]; rfl
  have s4 : checkG7Range 3796 31 = true := by rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 3796 + 1 = 3797 from rfl, g7CertShard073_c4, s5]; rfl
  have s3 : checkG7Range 3795 32 = true := by rw [show (32 : ℕ) = 1 + 31 from rfl, checkG7Range_add, show 3795 + 1 = 3796 from rfl, g7CertShard073_c3, s4]; rfl
  have s2 : checkG7Range 3794 33 = true := by rw [show (33 : ℕ) = 1 + 32 from rfl, checkG7Range_add, show 3794 + 1 = 3795 from rfl, g7CertShard073_c2, s3]; rfl
  have s1 : checkG7Range 3793 34 = true := by rw [show (34 : ℕ) = 1 + 33 from rfl, checkG7Range_add, show 3793 + 1 = 3794 from rfl, g7CertShard073_c1, s2]; rfl
  rw [show (35 : ℕ) = 1 + 34 from rfl, checkG7Range_add, show 3792 + 1 = 3793 from rfl, g7CertShard073_c0, s1]; rfl

end CubicGirth
