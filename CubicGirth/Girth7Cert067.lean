module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c0 : checkG7Range 3566 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c1 : checkG7Range 3567 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c2 : checkG7Range 3568 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c3 : checkG7Range 3569 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c4 : checkG7Range 3570 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c5 : checkG7Range 3571 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c6 : checkG7Range 3572 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c7 : checkG7Range 3573 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c8 : checkG7Range 3574 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c9 : checkG7Range 3575 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c10 : checkG7Range 3576 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c11 : checkG7Range 3577 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c12 : checkG7Range 3578 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c13 : checkG7Range 3579 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c14 : checkG7Range 3580 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c15 : checkG7Range 3581 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c16 : checkG7Range 3582 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c17 : checkG7Range 3583 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c18 : checkG7Range 3584 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c19 : checkG7Range 3585 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c20 : checkG7Range 3586 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c21 : checkG7Range 3587 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c22 : checkG7Range 3588 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c23 : checkG7Range 3589 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c24 : checkG7Range 3590 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c25 : checkG7Range 3591 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c26 : checkG7Range 3592 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c27 : checkG7Range 3593 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c28 : checkG7Range 3594 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c29 : checkG7Range 3595 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c30 : checkG7Range 3596 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c31 : checkG7Range 3597 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c32 : checkG7Range 3598 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c33 : checkG7Range 3599 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard067_c34 : checkG7Range 3600 1 = true := by decide +kernel

theorem g7CertShard067_ok : checkG7Range 3566 35 = true := by
  have s33 : checkG7Range 3599 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 3599 + 1 = 3600 from rfl, g7CertShard067_c33, g7CertShard067_c34]; rfl
  have s32 : checkG7Range 3598 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 3598 + 1 = 3599 from rfl, g7CertShard067_c32, s33]; rfl
  have s31 : checkG7Range 3597 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 3597 + 1 = 3598 from rfl, g7CertShard067_c31, s32]; rfl
  have s30 : checkG7Range 3596 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 3596 + 1 = 3597 from rfl, g7CertShard067_c30, s31]; rfl
  have s29 : checkG7Range 3595 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 3595 + 1 = 3596 from rfl, g7CertShard067_c29, s30]; rfl
  have s28 : checkG7Range 3594 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 3594 + 1 = 3595 from rfl, g7CertShard067_c28, s29]; rfl
  have s27 : checkG7Range 3593 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 3593 + 1 = 3594 from rfl, g7CertShard067_c27, s28]; rfl
  have s26 : checkG7Range 3592 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 3592 + 1 = 3593 from rfl, g7CertShard067_c26, s27]; rfl
  have s25 : checkG7Range 3591 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 3591 + 1 = 3592 from rfl, g7CertShard067_c25, s26]; rfl
  have s24 : checkG7Range 3590 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 3590 + 1 = 3591 from rfl, g7CertShard067_c24, s25]; rfl
  have s23 : checkG7Range 3589 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 3589 + 1 = 3590 from rfl, g7CertShard067_c23, s24]; rfl
  have s22 : checkG7Range 3588 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 3588 + 1 = 3589 from rfl, g7CertShard067_c22, s23]; rfl
  have s21 : checkG7Range 3587 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 3587 + 1 = 3588 from rfl, g7CertShard067_c21, s22]; rfl
  have s20 : checkG7Range 3586 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 3586 + 1 = 3587 from rfl, g7CertShard067_c20, s21]; rfl
  have s19 : checkG7Range 3585 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 3585 + 1 = 3586 from rfl, g7CertShard067_c19, s20]; rfl
  have s18 : checkG7Range 3584 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 3584 + 1 = 3585 from rfl, g7CertShard067_c18, s19]; rfl
  have s17 : checkG7Range 3583 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 3583 + 1 = 3584 from rfl, g7CertShard067_c17, s18]; rfl
  have s16 : checkG7Range 3582 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 3582 + 1 = 3583 from rfl, g7CertShard067_c16, s17]; rfl
  have s15 : checkG7Range 3581 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 3581 + 1 = 3582 from rfl, g7CertShard067_c15, s16]; rfl
  have s14 : checkG7Range 3580 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 3580 + 1 = 3581 from rfl, g7CertShard067_c14, s15]; rfl
  have s13 : checkG7Range 3579 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 3579 + 1 = 3580 from rfl, g7CertShard067_c13, s14]; rfl
  have s12 : checkG7Range 3578 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 3578 + 1 = 3579 from rfl, g7CertShard067_c12, s13]; rfl
  have s11 : checkG7Range 3577 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 3577 + 1 = 3578 from rfl, g7CertShard067_c11, s12]; rfl
  have s10 : checkG7Range 3576 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 3576 + 1 = 3577 from rfl, g7CertShard067_c10, s11]; rfl
  have s9 : checkG7Range 3575 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 3575 + 1 = 3576 from rfl, g7CertShard067_c9, s10]; rfl
  have s8 : checkG7Range 3574 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 3574 + 1 = 3575 from rfl, g7CertShard067_c8, s9]; rfl
  have s7 : checkG7Range 3573 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 3573 + 1 = 3574 from rfl, g7CertShard067_c7, s8]; rfl
  have s6 : checkG7Range 3572 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 3572 + 1 = 3573 from rfl, g7CertShard067_c6, s7]; rfl
  have s5 : checkG7Range 3571 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 3571 + 1 = 3572 from rfl, g7CertShard067_c5, s6]; rfl
  have s4 : checkG7Range 3570 31 = true := by rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 3570 + 1 = 3571 from rfl, g7CertShard067_c4, s5]; rfl
  have s3 : checkG7Range 3569 32 = true := by rw [show (32 : ℕ) = 1 + 31 from rfl, checkG7Range_add, show 3569 + 1 = 3570 from rfl, g7CertShard067_c3, s4]; rfl
  have s2 : checkG7Range 3568 33 = true := by rw [show (33 : ℕ) = 1 + 32 from rfl, checkG7Range_add, show 3568 + 1 = 3569 from rfl, g7CertShard067_c2, s3]; rfl
  have s1 : checkG7Range 3567 34 = true := by rw [show (34 : ℕ) = 1 + 33 from rfl, checkG7Range_add, show 3567 + 1 = 3568 from rfl, g7CertShard067_c1, s2]; rfl
  rw [show (35 : ℕ) = 1 + 34 from rfl, checkG7Range_add, show 3566 + 1 = 3567 from rfl, g7CertShard067_c0, s1]; rfl

end CubicGirth
