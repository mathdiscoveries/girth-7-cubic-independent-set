module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c0 : checkG7Range 4466 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c1 : checkG7Range 4467 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c2 : checkG7Range 4468 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c3 : checkG7Range 4469 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c4 : checkG7Range 4470 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c5 : checkG7Range 4471 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c6 : checkG7Range 4472 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c7 : checkG7Range 4473 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c8 : checkG7Range 4474 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c9 : checkG7Range 4475 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c10 : checkG7Range 4476 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c11 : checkG7Range 4477 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c12 : checkG7Range 4478 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c13 : checkG7Range 4479 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c14 : checkG7Range 4480 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c15 : checkG7Range 4481 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c16 : checkG7Range 4482 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c17 : checkG7Range 4483 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c18 : checkG7Range 4484 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c19 : checkG7Range 4485 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c20 : checkG7Range 4486 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c21 : checkG7Range 4487 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c22 : checkG7Range 4488 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c23 : checkG7Range 4489 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c24 : checkG7Range 4490 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c25 : checkG7Range 4491 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c26 : checkG7Range 4492 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard094_c27 : checkG7Range 4493 1 = true := by decide +kernel

theorem g7CertShard094_ok : checkG7Range 4466 28 = true := by
  have s26 : checkG7Range 4492 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4492 + 1 = 4493 from rfl, g7CertShard094_c26, g7CertShard094_c27]; rfl
  have s25 : checkG7Range 4491 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4491 + 1 = 4492 from rfl, g7CertShard094_c25, s26]; rfl
  have s24 : checkG7Range 4490 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4490 + 1 = 4491 from rfl, g7CertShard094_c24, s25]; rfl
  have s23 : checkG7Range 4489 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4489 + 1 = 4490 from rfl, g7CertShard094_c23, s24]; rfl
  have s22 : checkG7Range 4488 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4488 + 1 = 4489 from rfl, g7CertShard094_c22, s23]; rfl
  have s21 : checkG7Range 4487 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4487 + 1 = 4488 from rfl, g7CertShard094_c21, s22]; rfl
  have s20 : checkG7Range 4486 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4486 + 1 = 4487 from rfl, g7CertShard094_c20, s21]; rfl
  have s19 : checkG7Range 4485 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4485 + 1 = 4486 from rfl, g7CertShard094_c19, s20]; rfl
  have s18 : checkG7Range 4484 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4484 + 1 = 4485 from rfl, g7CertShard094_c18, s19]; rfl
  have s17 : checkG7Range 4483 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4483 + 1 = 4484 from rfl, g7CertShard094_c17, s18]; rfl
  have s16 : checkG7Range 4482 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4482 + 1 = 4483 from rfl, g7CertShard094_c16, s17]; rfl
  have s15 : checkG7Range 4481 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4481 + 1 = 4482 from rfl, g7CertShard094_c15, s16]; rfl
  have s14 : checkG7Range 4480 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4480 + 1 = 4481 from rfl, g7CertShard094_c14, s15]; rfl
  have s13 : checkG7Range 4479 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4479 + 1 = 4480 from rfl, g7CertShard094_c13, s14]; rfl
  have s12 : checkG7Range 4478 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4478 + 1 = 4479 from rfl, g7CertShard094_c12, s13]; rfl
  have s11 : checkG7Range 4477 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4477 + 1 = 4478 from rfl, g7CertShard094_c11, s12]; rfl
  have s10 : checkG7Range 4476 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4476 + 1 = 4477 from rfl, g7CertShard094_c10, s11]; rfl
  have s9 : checkG7Range 4475 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4475 + 1 = 4476 from rfl, g7CertShard094_c9, s10]; rfl
  have s8 : checkG7Range 4474 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4474 + 1 = 4475 from rfl, g7CertShard094_c8, s9]; rfl
  have s7 : checkG7Range 4473 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4473 + 1 = 4474 from rfl, g7CertShard094_c7, s8]; rfl
  have s6 : checkG7Range 4472 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4472 + 1 = 4473 from rfl, g7CertShard094_c6, s7]; rfl
  have s5 : checkG7Range 4471 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4471 + 1 = 4472 from rfl, g7CertShard094_c5, s6]; rfl
  have s4 : checkG7Range 4470 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4470 + 1 = 4471 from rfl, g7CertShard094_c4, s5]; rfl
  have s3 : checkG7Range 4469 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4469 + 1 = 4470 from rfl, g7CertShard094_c3, s4]; rfl
  have s2 : checkG7Range 4468 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4468 + 1 = 4469 from rfl, g7CertShard094_c2, s3]; rfl
  have s1 : checkG7Range 4467 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4467 + 1 = 4468 from rfl, g7CertShard094_c1, s2]; rfl
  rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 4466 + 1 = 4467 from rfl, g7CertShard094_c0, s1]; rfl

end CubicGirth
