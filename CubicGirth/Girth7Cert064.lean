module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c0 : checkG7Range 3451 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c1 : checkG7Range 3452 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c2 : checkG7Range 3453 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c3 : checkG7Range 3454 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c4 : checkG7Range 3455 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c5 : checkG7Range 3456 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c6 : checkG7Range 3457 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c7 : checkG7Range 3458 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c8 : checkG7Range 3459 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c9 : checkG7Range 3460 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c10 : checkG7Range 3461 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c11 : checkG7Range 3462 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c12 : checkG7Range 3463 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c13 : checkG7Range 3464 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c14 : checkG7Range 3465 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c15 : checkG7Range 3466 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c16 : checkG7Range 3467 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c17 : checkG7Range 3468 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c18 : checkG7Range 3469 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c19 : checkG7Range 3470 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c20 : checkG7Range 3471 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c21 : checkG7Range 3472 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c22 : checkG7Range 3473 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c23 : checkG7Range 3474 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c24 : checkG7Range 3475 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c25 : checkG7Range 3476 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c26 : checkG7Range 3477 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c27 : checkG7Range 3478 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c28 : checkG7Range 3479 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c29 : checkG7Range 3480 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c30 : checkG7Range 3481 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard064_c31 : checkG7Range 3482 1 = true := by decide +kernel

theorem g7CertShard064_ok : checkG7Range 3451 32 = true := by
  have s30 : checkG7Range 3481 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 3481 + 1 = 3482 from rfl, g7CertShard064_c30, g7CertShard064_c31]; rfl
  have s29 : checkG7Range 3480 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 3480 + 1 = 3481 from rfl, g7CertShard064_c29, s30]; rfl
  have s28 : checkG7Range 3479 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 3479 + 1 = 3480 from rfl, g7CertShard064_c28, s29]; rfl
  have s27 : checkG7Range 3478 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 3478 + 1 = 3479 from rfl, g7CertShard064_c27, s28]; rfl
  have s26 : checkG7Range 3477 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 3477 + 1 = 3478 from rfl, g7CertShard064_c26, s27]; rfl
  have s25 : checkG7Range 3476 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 3476 + 1 = 3477 from rfl, g7CertShard064_c25, s26]; rfl
  have s24 : checkG7Range 3475 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 3475 + 1 = 3476 from rfl, g7CertShard064_c24, s25]; rfl
  have s23 : checkG7Range 3474 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 3474 + 1 = 3475 from rfl, g7CertShard064_c23, s24]; rfl
  have s22 : checkG7Range 3473 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 3473 + 1 = 3474 from rfl, g7CertShard064_c22, s23]; rfl
  have s21 : checkG7Range 3472 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 3472 + 1 = 3473 from rfl, g7CertShard064_c21, s22]; rfl
  have s20 : checkG7Range 3471 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 3471 + 1 = 3472 from rfl, g7CertShard064_c20, s21]; rfl
  have s19 : checkG7Range 3470 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 3470 + 1 = 3471 from rfl, g7CertShard064_c19, s20]; rfl
  have s18 : checkG7Range 3469 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 3469 + 1 = 3470 from rfl, g7CertShard064_c18, s19]; rfl
  have s17 : checkG7Range 3468 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 3468 + 1 = 3469 from rfl, g7CertShard064_c17, s18]; rfl
  have s16 : checkG7Range 3467 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 3467 + 1 = 3468 from rfl, g7CertShard064_c16, s17]; rfl
  have s15 : checkG7Range 3466 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 3466 + 1 = 3467 from rfl, g7CertShard064_c15, s16]; rfl
  have s14 : checkG7Range 3465 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 3465 + 1 = 3466 from rfl, g7CertShard064_c14, s15]; rfl
  have s13 : checkG7Range 3464 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 3464 + 1 = 3465 from rfl, g7CertShard064_c13, s14]; rfl
  have s12 : checkG7Range 3463 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 3463 + 1 = 3464 from rfl, g7CertShard064_c12, s13]; rfl
  have s11 : checkG7Range 3462 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 3462 + 1 = 3463 from rfl, g7CertShard064_c11, s12]; rfl
  have s10 : checkG7Range 3461 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 3461 + 1 = 3462 from rfl, g7CertShard064_c10, s11]; rfl
  have s9 : checkG7Range 3460 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 3460 + 1 = 3461 from rfl, g7CertShard064_c9, s10]; rfl
  have s8 : checkG7Range 3459 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 3459 + 1 = 3460 from rfl, g7CertShard064_c8, s9]; rfl
  have s7 : checkG7Range 3458 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 3458 + 1 = 3459 from rfl, g7CertShard064_c7, s8]; rfl
  have s6 : checkG7Range 3457 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 3457 + 1 = 3458 from rfl, g7CertShard064_c6, s7]; rfl
  have s5 : checkG7Range 3456 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 3456 + 1 = 3457 from rfl, g7CertShard064_c5, s6]; rfl
  have s4 : checkG7Range 3455 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 3455 + 1 = 3456 from rfl, g7CertShard064_c4, s5]; rfl
  have s3 : checkG7Range 3454 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 3454 + 1 = 3455 from rfl, g7CertShard064_c3, s4]; rfl
  have s2 : checkG7Range 3453 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 3453 + 1 = 3454 from rfl, g7CertShard064_c2, s3]; rfl
  have s1 : checkG7Range 3452 31 = true := by rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 3452 + 1 = 3453 from rfl, g7CertShard064_c1, s2]; rfl
  rw [show (32 : ℕ) = 1 + 31 from rfl, checkG7Range_add, show 3451 + 1 = 3452 from rfl, g7CertShard064_c0, s1]; rfl

end CubicGirth
