module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c0 : checkG7Range 4384 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c1 : checkG7Range 4385 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c2 : checkG7Range 4386 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c3 : checkG7Range 4387 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c4 : checkG7Range 4388 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c5 : checkG7Range 4389 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c6 : checkG7Range 4390 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c7 : checkG7Range 4391 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c8 : checkG7Range 4392 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c9 : checkG7Range 4393 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c10 : checkG7Range 4394 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c11 : checkG7Range 4395 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c12 : checkG7Range 4396 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c13 : checkG7Range 4397 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c14 : checkG7Range 4398 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c15 : checkG7Range 4399 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c16 : checkG7Range 4400 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c17 : checkG7Range 4401 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c18 : checkG7Range 4402 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c19 : checkG7Range 4403 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c20 : checkG7Range 4404 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c21 : checkG7Range 4405 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard091_c22 : checkG7Range 4406 1 = true := by decide +kernel

theorem g7CertShard091_ok : checkG7Range 4384 23 = true := by
  have s21 : checkG7Range 4405 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4405 + 1 = 4406 from rfl, g7CertShard091_c21, g7CertShard091_c22]; rfl
  have s20 : checkG7Range 4404 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4404 + 1 = 4405 from rfl, g7CertShard091_c20, s21]; rfl
  have s19 : checkG7Range 4403 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4403 + 1 = 4404 from rfl, g7CertShard091_c19, s20]; rfl
  have s18 : checkG7Range 4402 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4402 + 1 = 4403 from rfl, g7CertShard091_c18, s19]; rfl
  have s17 : checkG7Range 4401 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4401 + 1 = 4402 from rfl, g7CertShard091_c17, s18]; rfl
  have s16 : checkG7Range 4400 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4400 + 1 = 4401 from rfl, g7CertShard091_c16, s17]; rfl
  have s15 : checkG7Range 4399 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4399 + 1 = 4400 from rfl, g7CertShard091_c15, s16]; rfl
  have s14 : checkG7Range 4398 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4398 + 1 = 4399 from rfl, g7CertShard091_c14, s15]; rfl
  have s13 : checkG7Range 4397 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4397 + 1 = 4398 from rfl, g7CertShard091_c13, s14]; rfl
  have s12 : checkG7Range 4396 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4396 + 1 = 4397 from rfl, g7CertShard091_c12, s13]; rfl
  have s11 : checkG7Range 4395 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4395 + 1 = 4396 from rfl, g7CertShard091_c11, s12]; rfl
  have s10 : checkG7Range 4394 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4394 + 1 = 4395 from rfl, g7CertShard091_c10, s11]; rfl
  have s9 : checkG7Range 4393 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4393 + 1 = 4394 from rfl, g7CertShard091_c9, s10]; rfl
  have s8 : checkG7Range 4392 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4392 + 1 = 4393 from rfl, g7CertShard091_c8, s9]; rfl
  have s7 : checkG7Range 4391 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4391 + 1 = 4392 from rfl, g7CertShard091_c7, s8]; rfl
  have s6 : checkG7Range 4390 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4390 + 1 = 4391 from rfl, g7CertShard091_c6, s7]; rfl
  have s5 : checkG7Range 4389 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4389 + 1 = 4390 from rfl, g7CertShard091_c5, s6]; rfl
  have s4 : checkG7Range 4388 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4388 + 1 = 4389 from rfl, g7CertShard091_c4, s5]; rfl
  have s3 : checkG7Range 4387 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4387 + 1 = 4388 from rfl, g7CertShard091_c3, s4]; rfl
  have s2 : checkG7Range 4386 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4386 + 1 = 4387 from rfl, g7CertShard091_c2, s3]; rfl
  have s1 : checkG7Range 4385 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4385 + 1 = 4386 from rfl, g7CertShard091_c1, s2]; rfl
  rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4384 + 1 = 4385 from rfl, g7CertShard091_c0, s1]; rfl

end CubicGirth
