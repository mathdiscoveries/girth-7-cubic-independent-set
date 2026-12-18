module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c0 : checkG7Range 4519 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c1 : checkG7Range 4520 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c2 : checkG7Range 4521 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c3 : checkG7Range 4522 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c4 : checkG7Range 4523 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c5 : checkG7Range 4524 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c6 : checkG7Range 4525 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c7 : checkG7Range 4526 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c8 : checkG7Range 4527 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c9 : checkG7Range 4528 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c10 : checkG7Range 4529 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c11 : checkG7Range 4530 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c12 : checkG7Range 4531 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c13 : checkG7Range 4532 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c14 : checkG7Range 4533 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c15 : checkG7Range 4534 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c16 : checkG7Range 4535 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c17 : checkG7Range 4536 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c18 : checkG7Range 4537 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c19 : checkG7Range 4538 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c20 : checkG7Range 4539 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c21 : checkG7Range 4540 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c22 : checkG7Range 4541 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c23 : checkG7Range 4542 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c24 : checkG7Range 4543 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c25 : checkG7Range 4544 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c26 : checkG7Range 4545 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c27 : checkG7Range 4546 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c28 : checkG7Range 4547 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard096_c29 : checkG7Range 4548 1 = true := by decide +kernel

theorem g7CertShard096_ok : checkG7Range 4519 30 = true := by
  have s28 : checkG7Range 4547 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4547 + 1 = 4548 from rfl, g7CertShard096_c28, g7CertShard096_c29]; rfl
  have s27 : checkG7Range 4546 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4546 + 1 = 4547 from rfl, g7CertShard096_c27, s28]; rfl
  have s26 : checkG7Range 4545 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4545 + 1 = 4546 from rfl, g7CertShard096_c26, s27]; rfl
  have s25 : checkG7Range 4544 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4544 + 1 = 4545 from rfl, g7CertShard096_c25, s26]; rfl
  have s24 : checkG7Range 4543 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4543 + 1 = 4544 from rfl, g7CertShard096_c24, s25]; rfl
  have s23 : checkG7Range 4542 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4542 + 1 = 4543 from rfl, g7CertShard096_c23, s24]; rfl
  have s22 : checkG7Range 4541 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4541 + 1 = 4542 from rfl, g7CertShard096_c22, s23]; rfl
  have s21 : checkG7Range 4540 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4540 + 1 = 4541 from rfl, g7CertShard096_c21, s22]; rfl
  have s20 : checkG7Range 4539 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4539 + 1 = 4540 from rfl, g7CertShard096_c20, s21]; rfl
  have s19 : checkG7Range 4538 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4538 + 1 = 4539 from rfl, g7CertShard096_c19, s20]; rfl
  have s18 : checkG7Range 4537 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4537 + 1 = 4538 from rfl, g7CertShard096_c18, s19]; rfl
  have s17 : checkG7Range 4536 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4536 + 1 = 4537 from rfl, g7CertShard096_c17, s18]; rfl
  have s16 : checkG7Range 4535 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4535 + 1 = 4536 from rfl, g7CertShard096_c16, s17]; rfl
  have s15 : checkG7Range 4534 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4534 + 1 = 4535 from rfl, g7CertShard096_c15, s16]; rfl
  have s14 : checkG7Range 4533 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4533 + 1 = 4534 from rfl, g7CertShard096_c14, s15]; rfl
  have s13 : checkG7Range 4532 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4532 + 1 = 4533 from rfl, g7CertShard096_c13, s14]; rfl
  have s12 : checkG7Range 4531 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4531 + 1 = 4532 from rfl, g7CertShard096_c12, s13]; rfl
  have s11 : checkG7Range 4530 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4530 + 1 = 4531 from rfl, g7CertShard096_c11, s12]; rfl
  have s10 : checkG7Range 4529 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4529 + 1 = 4530 from rfl, g7CertShard096_c10, s11]; rfl
  have s9 : checkG7Range 4528 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4528 + 1 = 4529 from rfl, g7CertShard096_c9, s10]; rfl
  have s8 : checkG7Range 4527 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4527 + 1 = 4528 from rfl, g7CertShard096_c8, s9]; rfl
  have s7 : checkG7Range 4526 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4526 + 1 = 4527 from rfl, g7CertShard096_c7, s8]; rfl
  have s6 : checkG7Range 4525 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4525 + 1 = 4526 from rfl, g7CertShard096_c6, s7]; rfl
  have s5 : checkG7Range 4524 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4524 + 1 = 4525 from rfl, g7CertShard096_c5, s6]; rfl
  have s4 : checkG7Range 4523 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4523 + 1 = 4524 from rfl, g7CertShard096_c4, s5]; rfl
  have s3 : checkG7Range 4522 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4522 + 1 = 4523 from rfl, g7CertShard096_c3, s4]; rfl
  have s2 : checkG7Range 4521 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 4521 + 1 = 4522 from rfl, g7CertShard096_c2, s3]; rfl
  have s1 : checkG7Range 4520 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 4520 + 1 = 4521 from rfl, g7CertShard096_c1, s2]; rfl
  rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 4519 + 1 = 4520 from rfl, g7CertShard096_c0, s1]; rfl

end CubicGirth
