module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c0 : checkG7Range 4494 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c1 : checkG7Range 4495 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c2 : checkG7Range 4496 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c3 : checkG7Range 4497 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c4 : checkG7Range 4498 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c5 : checkG7Range 4499 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c6 : checkG7Range 4500 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c7 : checkG7Range 4501 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c8 : checkG7Range 4502 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c9 : checkG7Range 4503 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c10 : checkG7Range 4504 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c11 : checkG7Range 4505 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c12 : checkG7Range 4506 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c13 : checkG7Range 4507 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c14 : checkG7Range 4508 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c15 : checkG7Range 4509 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c16 : checkG7Range 4510 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c17 : checkG7Range 4511 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c18 : checkG7Range 4512 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c19 : checkG7Range 4513 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c20 : checkG7Range 4514 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c21 : checkG7Range 4515 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c22 : checkG7Range 4516 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c23 : checkG7Range 4517 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard095_c24 : checkG7Range 4518 1 = true := by decide +kernel

theorem g7CertShard095_ok : checkG7Range 4494 25 = true := by
  have s23 : checkG7Range 4517 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4517 + 1 = 4518 from rfl, g7CertShard095_c23, g7CertShard095_c24]; rfl
  have s22 : checkG7Range 4516 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4516 + 1 = 4517 from rfl, g7CertShard095_c22, s23]; rfl
  have s21 : checkG7Range 4515 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4515 + 1 = 4516 from rfl, g7CertShard095_c21, s22]; rfl
  have s20 : checkG7Range 4514 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4514 + 1 = 4515 from rfl, g7CertShard095_c20, s21]; rfl
  have s19 : checkG7Range 4513 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4513 + 1 = 4514 from rfl, g7CertShard095_c19, s20]; rfl
  have s18 : checkG7Range 4512 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4512 + 1 = 4513 from rfl, g7CertShard095_c18, s19]; rfl
  have s17 : checkG7Range 4511 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4511 + 1 = 4512 from rfl, g7CertShard095_c17, s18]; rfl
  have s16 : checkG7Range 4510 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4510 + 1 = 4511 from rfl, g7CertShard095_c16, s17]; rfl
  have s15 : checkG7Range 4509 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4509 + 1 = 4510 from rfl, g7CertShard095_c15, s16]; rfl
  have s14 : checkG7Range 4508 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4508 + 1 = 4509 from rfl, g7CertShard095_c14, s15]; rfl
  have s13 : checkG7Range 4507 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4507 + 1 = 4508 from rfl, g7CertShard095_c13, s14]; rfl
  have s12 : checkG7Range 4506 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4506 + 1 = 4507 from rfl, g7CertShard095_c12, s13]; rfl
  have s11 : checkG7Range 4505 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4505 + 1 = 4506 from rfl, g7CertShard095_c11, s12]; rfl
  have s10 : checkG7Range 4504 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4504 + 1 = 4505 from rfl, g7CertShard095_c10, s11]; rfl
  have s9 : checkG7Range 4503 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4503 + 1 = 4504 from rfl, g7CertShard095_c9, s10]; rfl
  have s8 : checkG7Range 4502 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4502 + 1 = 4503 from rfl, g7CertShard095_c8, s9]; rfl
  have s7 : checkG7Range 4501 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4501 + 1 = 4502 from rfl, g7CertShard095_c7, s8]; rfl
  have s6 : checkG7Range 4500 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4500 + 1 = 4501 from rfl, g7CertShard095_c6, s7]; rfl
  have s5 : checkG7Range 4499 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4499 + 1 = 4500 from rfl, g7CertShard095_c5, s6]; rfl
  have s4 : checkG7Range 4498 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4498 + 1 = 4499 from rfl, g7CertShard095_c4, s5]; rfl
  have s3 : checkG7Range 4497 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4497 + 1 = 4498 from rfl, g7CertShard095_c3, s4]; rfl
  have s2 : checkG7Range 4496 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4496 + 1 = 4497 from rfl, g7CertShard095_c2, s3]; rfl
  have s1 : checkG7Range 4495 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4495 + 1 = 4496 from rfl, g7CertShard095_c1, s2]; rfl
  rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4494 + 1 = 4495 from rfl, g7CertShard095_c0, s1]; rfl

end CubicGirth
