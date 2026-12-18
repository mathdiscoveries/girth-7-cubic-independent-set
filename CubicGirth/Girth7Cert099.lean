module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c0 : checkG7Range 4601 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c1 : checkG7Range 4602 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c2 : checkG7Range 4603 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c3 : checkG7Range 4604 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c4 : checkG7Range 4605 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c5 : checkG7Range 4606 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c6 : checkG7Range 4607 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c7 : checkG7Range 4608 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c8 : checkG7Range 4609 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c9 : checkG7Range 4610 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c10 : checkG7Range 4611 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c11 : checkG7Range 4612 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c12 : checkG7Range 4613 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c13 : checkG7Range 4614 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c14 : checkG7Range 4615 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c15 : checkG7Range 4616 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c16 : checkG7Range 4617 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c17 : checkG7Range 4618 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c18 : checkG7Range 4619 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c19 : checkG7Range 4620 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c20 : checkG7Range 4621 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c21 : checkG7Range 4622 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c22 : checkG7Range 4623 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c23 : checkG7Range 4624 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c24 : checkG7Range 4625 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c25 : checkG7Range 4626 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c26 : checkG7Range 4627 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c27 : checkG7Range 4628 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c28 : checkG7Range 4629 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c29 : checkG7Range 4630 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard099_c30 : checkG7Range 4631 1 = true := by decide +kernel

theorem g7CertShard099_ok : checkG7Range 4601 31 = true := by
  have s29 : checkG7Range 4630 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4630 + 1 = 4631 from rfl, g7CertShard099_c29, g7CertShard099_c30]; rfl
  have s28 : checkG7Range 4629 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4629 + 1 = 4630 from rfl, g7CertShard099_c28, s29]; rfl
  have s27 : checkG7Range 4628 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4628 + 1 = 4629 from rfl, g7CertShard099_c27, s28]; rfl
  have s26 : checkG7Range 4627 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4627 + 1 = 4628 from rfl, g7CertShard099_c26, s27]; rfl
  have s25 : checkG7Range 4626 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4626 + 1 = 4627 from rfl, g7CertShard099_c25, s26]; rfl
  have s24 : checkG7Range 4625 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4625 + 1 = 4626 from rfl, g7CertShard099_c24, s25]; rfl
  have s23 : checkG7Range 4624 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4624 + 1 = 4625 from rfl, g7CertShard099_c23, s24]; rfl
  have s22 : checkG7Range 4623 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4623 + 1 = 4624 from rfl, g7CertShard099_c22, s23]; rfl
  have s21 : checkG7Range 4622 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4622 + 1 = 4623 from rfl, g7CertShard099_c21, s22]; rfl
  have s20 : checkG7Range 4621 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4621 + 1 = 4622 from rfl, g7CertShard099_c20, s21]; rfl
  have s19 : checkG7Range 4620 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4620 + 1 = 4621 from rfl, g7CertShard099_c19, s20]; rfl
  have s18 : checkG7Range 4619 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4619 + 1 = 4620 from rfl, g7CertShard099_c18, s19]; rfl
  have s17 : checkG7Range 4618 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4618 + 1 = 4619 from rfl, g7CertShard099_c17, s18]; rfl
  have s16 : checkG7Range 4617 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4617 + 1 = 4618 from rfl, g7CertShard099_c16, s17]; rfl
  have s15 : checkG7Range 4616 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4616 + 1 = 4617 from rfl, g7CertShard099_c15, s16]; rfl
  have s14 : checkG7Range 4615 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4615 + 1 = 4616 from rfl, g7CertShard099_c14, s15]; rfl
  have s13 : checkG7Range 4614 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4614 + 1 = 4615 from rfl, g7CertShard099_c13, s14]; rfl
  have s12 : checkG7Range 4613 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4613 + 1 = 4614 from rfl, g7CertShard099_c12, s13]; rfl
  have s11 : checkG7Range 4612 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4612 + 1 = 4613 from rfl, g7CertShard099_c11, s12]; rfl
  have s10 : checkG7Range 4611 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4611 + 1 = 4612 from rfl, g7CertShard099_c10, s11]; rfl
  have s9 : checkG7Range 4610 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4610 + 1 = 4611 from rfl, g7CertShard099_c9, s10]; rfl
  have s8 : checkG7Range 4609 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4609 + 1 = 4610 from rfl, g7CertShard099_c8, s9]; rfl
  have s7 : checkG7Range 4608 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4608 + 1 = 4609 from rfl, g7CertShard099_c7, s8]; rfl
  have s6 : checkG7Range 4607 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4607 + 1 = 4608 from rfl, g7CertShard099_c6, s7]; rfl
  have s5 : checkG7Range 4606 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4606 + 1 = 4607 from rfl, g7CertShard099_c5, s6]; rfl
  have s4 : checkG7Range 4605 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4605 + 1 = 4606 from rfl, g7CertShard099_c4, s5]; rfl
  have s3 : checkG7Range 4604 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 4604 + 1 = 4605 from rfl, g7CertShard099_c3, s4]; rfl
  have s2 : checkG7Range 4603 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 4603 + 1 = 4604 from rfl, g7CertShard099_c2, s3]; rfl
  have s1 : checkG7Range 4602 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 4602 + 1 = 4603 from rfl, g7CertShard099_c1, s2]; rfl
  rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 4601 + 1 = 4602 from rfl, g7CertShard099_c0, s1]; rfl

end CubicGirth
