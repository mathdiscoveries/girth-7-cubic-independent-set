module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c0 : checkG7Range 4438 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c1 : checkG7Range 4439 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c2 : checkG7Range 4440 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c3 : checkG7Range 4441 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c4 : checkG7Range 4442 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c5 : checkG7Range 4443 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c6 : checkG7Range 4444 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c7 : checkG7Range 4445 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c8 : checkG7Range 4446 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c9 : checkG7Range 4447 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c10 : checkG7Range 4448 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c11 : checkG7Range 4449 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c12 : checkG7Range 4450 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c13 : checkG7Range 4451 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c14 : checkG7Range 4452 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c15 : checkG7Range 4453 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c16 : checkG7Range 4454 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c17 : checkG7Range 4455 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c18 : checkG7Range 4456 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c19 : checkG7Range 4457 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c20 : checkG7Range 4458 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c21 : checkG7Range 4459 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c22 : checkG7Range 4460 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c23 : checkG7Range 4461 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c24 : checkG7Range 4462 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c25 : checkG7Range 4463 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c26 : checkG7Range 4464 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard093_c27 : checkG7Range 4465 1 = true := by decide +kernel

theorem g7CertShard093_ok : checkG7Range 4438 28 = true := by
  have s26 : checkG7Range 4464 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4464 + 1 = 4465 from rfl, g7CertShard093_c26, g7CertShard093_c27]; rfl
  have s25 : checkG7Range 4463 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4463 + 1 = 4464 from rfl, g7CertShard093_c25, s26]; rfl
  have s24 : checkG7Range 4462 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4462 + 1 = 4463 from rfl, g7CertShard093_c24, s25]; rfl
  have s23 : checkG7Range 4461 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4461 + 1 = 4462 from rfl, g7CertShard093_c23, s24]; rfl
  have s22 : checkG7Range 4460 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4460 + 1 = 4461 from rfl, g7CertShard093_c22, s23]; rfl
  have s21 : checkG7Range 4459 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4459 + 1 = 4460 from rfl, g7CertShard093_c21, s22]; rfl
  have s20 : checkG7Range 4458 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4458 + 1 = 4459 from rfl, g7CertShard093_c20, s21]; rfl
  have s19 : checkG7Range 4457 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4457 + 1 = 4458 from rfl, g7CertShard093_c19, s20]; rfl
  have s18 : checkG7Range 4456 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4456 + 1 = 4457 from rfl, g7CertShard093_c18, s19]; rfl
  have s17 : checkG7Range 4455 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4455 + 1 = 4456 from rfl, g7CertShard093_c17, s18]; rfl
  have s16 : checkG7Range 4454 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4454 + 1 = 4455 from rfl, g7CertShard093_c16, s17]; rfl
  have s15 : checkG7Range 4453 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4453 + 1 = 4454 from rfl, g7CertShard093_c15, s16]; rfl
  have s14 : checkG7Range 4452 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4452 + 1 = 4453 from rfl, g7CertShard093_c14, s15]; rfl
  have s13 : checkG7Range 4451 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4451 + 1 = 4452 from rfl, g7CertShard093_c13, s14]; rfl
  have s12 : checkG7Range 4450 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4450 + 1 = 4451 from rfl, g7CertShard093_c12, s13]; rfl
  have s11 : checkG7Range 4449 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4449 + 1 = 4450 from rfl, g7CertShard093_c11, s12]; rfl
  have s10 : checkG7Range 4448 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4448 + 1 = 4449 from rfl, g7CertShard093_c10, s11]; rfl
  have s9 : checkG7Range 4447 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4447 + 1 = 4448 from rfl, g7CertShard093_c9, s10]; rfl
  have s8 : checkG7Range 4446 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4446 + 1 = 4447 from rfl, g7CertShard093_c8, s9]; rfl
  have s7 : checkG7Range 4445 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4445 + 1 = 4446 from rfl, g7CertShard093_c7, s8]; rfl
  have s6 : checkG7Range 4444 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4444 + 1 = 4445 from rfl, g7CertShard093_c6, s7]; rfl
  have s5 : checkG7Range 4443 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4443 + 1 = 4444 from rfl, g7CertShard093_c5, s6]; rfl
  have s4 : checkG7Range 4442 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4442 + 1 = 4443 from rfl, g7CertShard093_c4, s5]; rfl
  have s3 : checkG7Range 4441 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4441 + 1 = 4442 from rfl, g7CertShard093_c3, s4]; rfl
  have s2 : checkG7Range 4440 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4440 + 1 = 4441 from rfl, g7CertShard093_c2, s3]; rfl
  have s1 : checkG7Range 4439 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4439 + 1 = 4440 from rfl, g7CertShard093_c1, s2]; rfl
  rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 4438 + 1 = 4439 from rfl, g7CertShard093_c0, s1]; rfl

end CubicGirth
