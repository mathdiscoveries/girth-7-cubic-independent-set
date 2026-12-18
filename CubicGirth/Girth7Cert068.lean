module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c0 : checkG7Range 3601 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c1 : checkG7Range 3602 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c2 : checkG7Range 3603 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c3 : checkG7Range 3604 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c4 : checkG7Range 3605 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c5 : checkG7Range 3606 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c6 : checkG7Range 3607 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c7 : checkG7Range 3608 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c8 : checkG7Range 3609 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c9 : checkG7Range 3610 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c10 : checkG7Range 3611 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c11 : checkG7Range 3612 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c12 : checkG7Range 3613 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c13 : checkG7Range 3614 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c14 : checkG7Range 3615 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c15 : checkG7Range 3616 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c16 : checkG7Range 3617 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c17 : checkG7Range 3618 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c18 : checkG7Range 3619 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c19 : checkG7Range 3620 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c20 : checkG7Range 3621 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c21 : checkG7Range 3622 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c22 : checkG7Range 3623 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c23 : checkG7Range 3624 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c24 : checkG7Range 3625 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c25 : checkG7Range 3626 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c26 : checkG7Range 3627 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c27 : checkG7Range 3628 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c28 : checkG7Range 3629 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c29 : checkG7Range 3630 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c30 : checkG7Range 3631 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c31 : checkG7Range 3632 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c32 : checkG7Range 3633 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c33 : checkG7Range 3634 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard068_c34 : checkG7Range 3635 1 = true := by decide +kernel

theorem g7CertShard068_ok : checkG7Range 3601 35 = true := by
  have s33 : checkG7Range 3634 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 3634 + 1 = 3635 from rfl, g7CertShard068_c33, g7CertShard068_c34]; rfl
  have s32 : checkG7Range 3633 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 3633 + 1 = 3634 from rfl, g7CertShard068_c32, s33]; rfl
  have s31 : checkG7Range 3632 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 3632 + 1 = 3633 from rfl, g7CertShard068_c31, s32]; rfl
  have s30 : checkG7Range 3631 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 3631 + 1 = 3632 from rfl, g7CertShard068_c30, s31]; rfl
  have s29 : checkG7Range 3630 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 3630 + 1 = 3631 from rfl, g7CertShard068_c29, s30]; rfl
  have s28 : checkG7Range 3629 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 3629 + 1 = 3630 from rfl, g7CertShard068_c28, s29]; rfl
  have s27 : checkG7Range 3628 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 3628 + 1 = 3629 from rfl, g7CertShard068_c27, s28]; rfl
  have s26 : checkG7Range 3627 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 3627 + 1 = 3628 from rfl, g7CertShard068_c26, s27]; rfl
  have s25 : checkG7Range 3626 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 3626 + 1 = 3627 from rfl, g7CertShard068_c25, s26]; rfl
  have s24 : checkG7Range 3625 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 3625 + 1 = 3626 from rfl, g7CertShard068_c24, s25]; rfl
  have s23 : checkG7Range 3624 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 3624 + 1 = 3625 from rfl, g7CertShard068_c23, s24]; rfl
  have s22 : checkG7Range 3623 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 3623 + 1 = 3624 from rfl, g7CertShard068_c22, s23]; rfl
  have s21 : checkG7Range 3622 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 3622 + 1 = 3623 from rfl, g7CertShard068_c21, s22]; rfl
  have s20 : checkG7Range 3621 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 3621 + 1 = 3622 from rfl, g7CertShard068_c20, s21]; rfl
  have s19 : checkG7Range 3620 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 3620 + 1 = 3621 from rfl, g7CertShard068_c19, s20]; rfl
  have s18 : checkG7Range 3619 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 3619 + 1 = 3620 from rfl, g7CertShard068_c18, s19]; rfl
  have s17 : checkG7Range 3618 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 3618 + 1 = 3619 from rfl, g7CertShard068_c17, s18]; rfl
  have s16 : checkG7Range 3617 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 3617 + 1 = 3618 from rfl, g7CertShard068_c16, s17]; rfl
  have s15 : checkG7Range 3616 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 3616 + 1 = 3617 from rfl, g7CertShard068_c15, s16]; rfl
  have s14 : checkG7Range 3615 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 3615 + 1 = 3616 from rfl, g7CertShard068_c14, s15]; rfl
  have s13 : checkG7Range 3614 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 3614 + 1 = 3615 from rfl, g7CertShard068_c13, s14]; rfl
  have s12 : checkG7Range 3613 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 3613 + 1 = 3614 from rfl, g7CertShard068_c12, s13]; rfl
  have s11 : checkG7Range 3612 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 3612 + 1 = 3613 from rfl, g7CertShard068_c11, s12]; rfl
  have s10 : checkG7Range 3611 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 3611 + 1 = 3612 from rfl, g7CertShard068_c10, s11]; rfl
  have s9 : checkG7Range 3610 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 3610 + 1 = 3611 from rfl, g7CertShard068_c9, s10]; rfl
  have s8 : checkG7Range 3609 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 3609 + 1 = 3610 from rfl, g7CertShard068_c8, s9]; rfl
  have s7 : checkG7Range 3608 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 3608 + 1 = 3609 from rfl, g7CertShard068_c7, s8]; rfl
  have s6 : checkG7Range 3607 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 3607 + 1 = 3608 from rfl, g7CertShard068_c6, s7]; rfl
  have s5 : checkG7Range 3606 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 3606 + 1 = 3607 from rfl, g7CertShard068_c5, s6]; rfl
  have s4 : checkG7Range 3605 31 = true := by rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 3605 + 1 = 3606 from rfl, g7CertShard068_c4, s5]; rfl
  have s3 : checkG7Range 3604 32 = true := by rw [show (32 : ℕ) = 1 + 31 from rfl, checkG7Range_add, show 3604 + 1 = 3605 from rfl, g7CertShard068_c3, s4]; rfl
  have s2 : checkG7Range 3603 33 = true := by rw [show (33 : ℕ) = 1 + 32 from rfl, checkG7Range_add, show 3603 + 1 = 3604 from rfl, g7CertShard068_c2, s3]; rfl
  have s1 : checkG7Range 3602 34 = true := by rw [show (34 : ℕ) = 1 + 33 from rfl, checkG7Range_add, show 3602 + 1 = 3603 from rfl, g7CertShard068_c1, s2]; rfl
  rw [show (35 : ℕ) = 1 + 34 from rfl, checkG7Range_add, show 3601 + 1 = 3602 from rfl, g7CertShard068_c0, s1]; rfl

end CubicGirth
