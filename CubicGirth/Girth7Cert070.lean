module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c0 : checkG7Range 3680 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c1 : checkG7Range 3681 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c2 : checkG7Range 3682 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c3 : checkG7Range 3683 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c4 : checkG7Range 3684 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c5 : checkG7Range 3685 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c6 : checkG7Range 3686 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c7 : checkG7Range 3687 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c8 : checkG7Range 3688 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c9 : checkG7Range 3689 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c10 : checkG7Range 3690 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c11 : checkG7Range 3691 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c12 : checkG7Range 3692 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c13 : checkG7Range 3693 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c14 : checkG7Range 3694 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c15 : checkG7Range 3695 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c16 : checkG7Range 3696 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c17 : checkG7Range 3697 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c18 : checkG7Range 3698 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c19 : checkG7Range 3699 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c20 : checkG7Range 3700 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c21 : checkG7Range 3701 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c22 : checkG7Range 3702 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c23 : checkG7Range 3703 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c24 : checkG7Range 3704 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c25 : checkG7Range 3705 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c26 : checkG7Range 3706 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c27 : checkG7Range 3707 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c28 : checkG7Range 3708 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c29 : checkG7Range 3709 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c30 : checkG7Range 3710 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c31 : checkG7Range 3711 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c32 : checkG7Range 3712 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c33 : checkG7Range 3713 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c34 : checkG7Range 3714 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard070_c35 : checkG7Range 3715 1 = true := by decide +kernel

theorem g7CertShard070_ok : checkG7Range 3680 36 = true := by
  have s34 : checkG7Range 3714 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 3714 + 1 = 3715 from rfl, g7CertShard070_c34, g7CertShard070_c35]; rfl
  have s33 : checkG7Range 3713 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 3713 + 1 = 3714 from rfl, g7CertShard070_c33, s34]; rfl
  have s32 : checkG7Range 3712 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 3712 + 1 = 3713 from rfl, g7CertShard070_c32, s33]; rfl
  have s31 : checkG7Range 3711 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 3711 + 1 = 3712 from rfl, g7CertShard070_c31, s32]; rfl
  have s30 : checkG7Range 3710 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 3710 + 1 = 3711 from rfl, g7CertShard070_c30, s31]; rfl
  have s29 : checkG7Range 3709 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 3709 + 1 = 3710 from rfl, g7CertShard070_c29, s30]; rfl
  have s28 : checkG7Range 3708 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 3708 + 1 = 3709 from rfl, g7CertShard070_c28, s29]; rfl
  have s27 : checkG7Range 3707 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 3707 + 1 = 3708 from rfl, g7CertShard070_c27, s28]; rfl
  have s26 : checkG7Range 3706 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 3706 + 1 = 3707 from rfl, g7CertShard070_c26, s27]; rfl
  have s25 : checkG7Range 3705 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 3705 + 1 = 3706 from rfl, g7CertShard070_c25, s26]; rfl
  have s24 : checkG7Range 3704 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 3704 + 1 = 3705 from rfl, g7CertShard070_c24, s25]; rfl
  have s23 : checkG7Range 3703 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 3703 + 1 = 3704 from rfl, g7CertShard070_c23, s24]; rfl
  have s22 : checkG7Range 3702 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 3702 + 1 = 3703 from rfl, g7CertShard070_c22, s23]; rfl
  have s21 : checkG7Range 3701 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 3701 + 1 = 3702 from rfl, g7CertShard070_c21, s22]; rfl
  have s20 : checkG7Range 3700 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 3700 + 1 = 3701 from rfl, g7CertShard070_c20, s21]; rfl
  have s19 : checkG7Range 3699 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 3699 + 1 = 3700 from rfl, g7CertShard070_c19, s20]; rfl
  have s18 : checkG7Range 3698 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 3698 + 1 = 3699 from rfl, g7CertShard070_c18, s19]; rfl
  have s17 : checkG7Range 3697 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 3697 + 1 = 3698 from rfl, g7CertShard070_c17, s18]; rfl
  have s16 : checkG7Range 3696 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 3696 + 1 = 3697 from rfl, g7CertShard070_c16, s17]; rfl
  have s15 : checkG7Range 3695 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 3695 + 1 = 3696 from rfl, g7CertShard070_c15, s16]; rfl
  have s14 : checkG7Range 3694 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 3694 + 1 = 3695 from rfl, g7CertShard070_c14, s15]; rfl
  have s13 : checkG7Range 3693 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 3693 + 1 = 3694 from rfl, g7CertShard070_c13, s14]; rfl
  have s12 : checkG7Range 3692 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 3692 + 1 = 3693 from rfl, g7CertShard070_c12, s13]; rfl
  have s11 : checkG7Range 3691 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 3691 + 1 = 3692 from rfl, g7CertShard070_c11, s12]; rfl
  have s10 : checkG7Range 3690 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 3690 + 1 = 3691 from rfl, g7CertShard070_c10, s11]; rfl
  have s9 : checkG7Range 3689 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 3689 + 1 = 3690 from rfl, g7CertShard070_c9, s10]; rfl
  have s8 : checkG7Range 3688 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 3688 + 1 = 3689 from rfl, g7CertShard070_c8, s9]; rfl
  have s7 : checkG7Range 3687 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 3687 + 1 = 3688 from rfl, g7CertShard070_c7, s8]; rfl
  have s6 : checkG7Range 3686 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 3686 + 1 = 3687 from rfl, g7CertShard070_c6, s7]; rfl
  have s5 : checkG7Range 3685 31 = true := by rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 3685 + 1 = 3686 from rfl, g7CertShard070_c5, s6]; rfl
  have s4 : checkG7Range 3684 32 = true := by rw [show (32 : ℕ) = 1 + 31 from rfl, checkG7Range_add, show 3684 + 1 = 3685 from rfl, g7CertShard070_c4, s5]; rfl
  have s3 : checkG7Range 3683 33 = true := by rw [show (33 : ℕ) = 1 + 32 from rfl, checkG7Range_add, show 3683 + 1 = 3684 from rfl, g7CertShard070_c3, s4]; rfl
  have s2 : checkG7Range 3682 34 = true := by rw [show (34 : ℕ) = 1 + 33 from rfl, checkG7Range_add, show 3682 + 1 = 3683 from rfl, g7CertShard070_c2, s3]; rfl
  have s1 : checkG7Range 3681 35 = true := by rw [show (35 : ℕ) = 1 + 34 from rfl, checkG7Range_add, show 3681 + 1 = 3682 from rfl, g7CertShard070_c1, s2]; rfl
  rw [show (36 : ℕ) = 1 + 35 from rfl, checkG7Range_add, show 3680 + 1 = 3681 from rfl, g7CertShard070_c0, s1]; rfl

end CubicGirth
