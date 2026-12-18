module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c0 : checkG7Range 4549 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c1 : checkG7Range 4550 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c2 : checkG7Range 4551 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c3 : checkG7Range 4552 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c4 : checkG7Range 4553 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c5 : checkG7Range 4554 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c6 : checkG7Range 4555 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c7 : checkG7Range 4556 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c8 : checkG7Range 4557 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c9 : checkG7Range 4558 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c10 : checkG7Range 4559 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c11 : checkG7Range 4560 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c12 : checkG7Range 4561 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c13 : checkG7Range 4562 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c14 : checkG7Range 4563 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c15 : checkG7Range 4564 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c16 : checkG7Range 4565 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c17 : checkG7Range 4566 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c18 : checkG7Range 4567 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c19 : checkG7Range 4568 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c20 : checkG7Range 4569 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c21 : checkG7Range 4570 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c22 : checkG7Range 4571 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c23 : checkG7Range 4572 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c24 : checkG7Range 4573 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard097_c25 : checkG7Range 4574 1 = true := by decide +kernel

theorem g7CertShard097_ok : checkG7Range 4549 26 = true := by
  have s24 : checkG7Range 4573 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4573 + 1 = 4574 from rfl, g7CertShard097_c24, g7CertShard097_c25]; rfl
  have s23 : checkG7Range 4572 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4572 + 1 = 4573 from rfl, g7CertShard097_c23, s24]; rfl
  have s22 : checkG7Range 4571 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4571 + 1 = 4572 from rfl, g7CertShard097_c22, s23]; rfl
  have s21 : checkG7Range 4570 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4570 + 1 = 4571 from rfl, g7CertShard097_c21, s22]; rfl
  have s20 : checkG7Range 4569 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4569 + 1 = 4570 from rfl, g7CertShard097_c20, s21]; rfl
  have s19 : checkG7Range 4568 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4568 + 1 = 4569 from rfl, g7CertShard097_c19, s20]; rfl
  have s18 : checkG7Range 4567 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4567 + 1 = 4568 from rfl, g7CertShard097_c18, s19]; rfl
  have s17 : checkG7Range 4566 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4566 + 1 = 4567 from rfl, g7CertShard097_c17, s18]; rfl
  have s16 : checkG7Range 4565 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4565 + 1 = 4566 from rfl, g7CertShard097_c16, s17]; rfl
  have s15 : checkG7Range 4564 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4564 + 1 = 4565 from rfl, g7CertShard097_c15, s16]; rfl
  have s14 : checkG7Range 4563 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4563 + 1 = 4564 from rfl, g7CertShard097_c14, s15]; rfl
  have s13 : checkG7Range 4562 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4562 + 1 = 4563 from rfl, g7CertShard097_c13, s14]; rfl
  have s12 : checkG7Range 4561 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4561 + 1 = 4562 from rfl, g7CertShard097_c12, s13]; rfl
  have s11 : checkG7Range 4560 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4560 + 1 = 4561 from rfl, g7CertShard097_c11, s12]; rfl
  have s10 : checkG7Range 4559 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4559 + 1 = 4560 from rfl, g7CertShard097_c10, s11]; rfl
  have s9 : checkG7Range 4558 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4558 + 1 = 4559 from rfl, g7CertShard097_c9, s10]; rfl
  have s8 : checkG7Range 4557 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4557 + 1 = 4558 from rfl, g7CertShard097_c8, s9]; rfl
  have s7 : checkG7Range 4556 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4556 + 1 = 4557 from rfl, g7CertShard097_c7, s8]; rfl
  have s6 : checkG7Range 4555 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4555 + 1 = 4556 from rfl, g7CertShard097_c6, s7]; rfl
  have s5 : checkG7Range 4554 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4554 + 1 = 4555 from rfl, g7CertShard097_c5, s6]; rfl
  have s4 : checkG7Range 4553 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4553 + 1 = 4554 from rfl, g7CertShard097_c4, s5]; rfl
  have s3 : checkG7Range 4552 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4552 + 1 = 4553 from rfl, g7CertShard097_c3, s4]; rfl
  have s2 : checkG7Range 4551 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4551 + 1 = 4552 from rfl, g7CertShard097_c2, s3]; rfl
  have s1 : checkG7Range 4550 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4550 + 1 = 4551 from rfl, g7CertShard097_c1, s2]; rfl
  rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4549 + 1 = 4550 from rfl, g7CertShard097_c0, s1]; rfl

end CubicGirth
