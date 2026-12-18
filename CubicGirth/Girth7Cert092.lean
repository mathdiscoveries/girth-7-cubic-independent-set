module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c0 : checkG7Range 4407 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c1 : checkG7Range 4408 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c2 : checkG7Range 4409 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c3 : checkG7Range 4410 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c4 : checkG7Range 4411 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c5 : checkG7Range 4412 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c6 : checkG7Range 4413 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c7 : checkG7Range 4414 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c8 : checkG7Range 4415 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c9 : checkG7Range 4416 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c10 : checkG7Range 4417 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c11 : checkG7Range 4418 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c12 : checkG7Range 4419 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c13 : checkG7Range 4420 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c14 : checkG7Range 4421 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c15 : checkG7Range 4422 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c16 : checkG7Range 4423 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c17 : checkG7Range 4424 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c18 : checkG7Range 4425 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c19 : checkG7Range 4426 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c20 : checkG7Range 4427 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c21 : checkG7Range 4428 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c22 : checkG7Range 4429 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c23 : checkG7Range 4430 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c24 : checkG7Range 4431 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c25 : checkG7Range 4432 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c26 : checkG7Range 4433 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c27 : checkG7Range 4434 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c28 : checkG7Range 4435 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c29 : checkG7Range 4436 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard092_c30 : checkG7Range 4437 1 = true := by decide +kernel

theorem g7CertShard092_ok : checkG7Range 4407 31 = true := by
  have s29 : checkG7Range 4436 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4436 + 1 = 4437 from rfl, g7CertShard092_c29, g7CertShard092_c30]; rfl
  have s28 : checkG7Range 4435 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4435 + 1 = 4436 from rfl, g7CertShard092_c28, s29]; rfl
  have s27 : checkG7Range 4434 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4434 + 1 = 4435 from rfl, g7CertShard092_c27, s28]; rfl
  have s26 : checkG7Range 4433 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4433 + 1 = 4434 from rfl, g7CertShard092_c26, s27]; rfl
  have s25 : checkG7Range 4432 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4432 + 1 = 4433 from rfl, g7CertShard092_c25, s26]; rfl
  have s24 : checkG7Range 4431 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4431 + 1 = 4432 from rfl, g7CertShard092_c24, s25]; rfl
  have s23 : checkG7Range 4430 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4430 + 1 = 4431 from rfl, g7CertShard092_c23, s24]; rfl
  have s22 : checkG7Range 4429 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4429 + 1 = 4430 from rfl, g7CertShard092_c22, s23]; rfl
  have s21 : checkG7Range 4428 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4428 + 1 = 4429 from rfl, g7CertShard092_c21, s22]; rfl
  have s20 : checkG7Range 4427 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4427 + 1 = 4428 from rfl, g7CertShard092_c20, s21]; rfl
  have s19 : checkG7Range 4426 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4426 + 1 = 4427 from rfl, g7CertShard092_c19, s20]; rfl
  have s18 : checkG7Range 4425 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4425 + 1 = 4426 from rfl, g7CertShard092_c18, s19]; rfl
  have s17 : checkG7Range 4424 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4424 + 1 = 4425 from rfl, g7CertShard092_c17, s18]; rfl
  have s16 : checkG7Range 4423 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4423 + 1 = 4424 from rfl, g7CertShard092_c16, s17]; rfl
  have s15 : checkG7Range 4422 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4422 + 1 = 4423 from rfl, g7CertShard092_c15, s16]; rfl
  have s14 : checkG7Range 4421 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4421 + 1 = 4422 from rfl, g7CertShard092_c14, s15]; rfl
  have s13 : checkG7Range 4420 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4420 + 1 = 4421 from rfl, g7CertShard092_c13, s14]; rfl
  have s12 : checkG7Range 4419 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4419 + 1 = 4420 from rfl, g7CertShard092_c12, s13]; rfl
  have s11 : checkG7Range 4418 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4418 + 1 = 4419 from rfl, g7CertShard092_c11, s12]; rfl
  have s10 : checkG7Range 4417 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4417 + 1 = 4418 from rfl, g7CertShard092_c10, s11]; rfl
  have s9 : checkG7Range 4416 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4416 + 1 = 4417 from rfl, g7CertShard092_c9, s10]; rfl
  have s8 : checkG7Range 4415 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4415 + 1 = 4416 from rfl, g7CertShard092_c8, s9]; rfl
  have s7 : checkG7Range 4414 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4414 + 1 = 4415 from rfl, g7CertShard092_c7, s8]; rfl
  have s6 : checkG7Range 4413 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4413 + 1 = 4414 from rfl, g7CertShard092_c6, s7]; rfl
  have s5 : checkG7Range 4412 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4412 + 1 = 4413 from rfl, g7CertShard092_c5, s6]; rfl
  have s4 : checkG7Range 4411 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4411 + 1 = 4412 from rfl, g7CertShard092_c4, s5]; rfl
  have s3 : checkG7Range 4410 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 4410 + 1 = 4411 from rfl, g7CertShard092_c3, s4]; rfl
  have s2 : checkG7Range 4409 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 4409 + 1 = 4410 from rfl, g7CertShard092_c2, s3]; rfl
  have s1 : checkG7Range 4408 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 4408 + 1 = 4409 from rfl, g7CertShard092_c1, s2]; rfl
  rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 4407 + 1 = 4408 from rfl, g7CertShard092_c0, s1]; rfl

end CubicGirth
