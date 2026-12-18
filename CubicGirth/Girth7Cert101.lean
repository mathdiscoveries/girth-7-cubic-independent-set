module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c0 : checkG7Range 4662 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c1 : checkG7Range 4663 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c2 : checkG7Range 4664 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c3 : checkG7Range 4665 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c4 : checkG7Range 4666 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c5 : checkG7Range 4667 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c6 : checkG7Range 4668 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c7 : checkG7Range 4669 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c8 : checkG7Range 4670 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c9 : checkG7Range 4671 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c10 : checkG7Range 4672 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c11 : checkG7Range 4673 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c12 : checkG7Range 4674 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c13 : checkG7Range 4675 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c14 : checkG7Range 4676 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c15 : checkG7Range 4677 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c16 : checkG7Range 4678 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c17 : checkG7Range 4679 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c18 : checkG7Range 4680 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c19 : checkG7Range 4681 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c20 : checkG7Range 4682 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c21 : checkG7Range 4683 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c22 : checkG7Range 4684 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c23 : checkG7Range 4685 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard101_c24 : checkG7Range 4686 1 = true := by decide +kernel

theorem g7CertShard101_ok : checkG7Range 4662 25 = true := by
  have s23 : checkG7Range 4685 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4685 + 1 = 4686 from rfl, g7CertShard101_c23, g7CertShard101_c24]; rfl
  have s22 : checkG7Range 4684 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4684 + 1 = 4685 from rfl, g7CertShard101_c22, s23]; rfl
  have s21 : checkG7Range 4683 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4683 + 1 = 4684 from rfl, g7CertShard101_c21, s22]; rfl
  have s20 : checkG7Range 4682 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4682 + 1 = 4683 from rfl, g7CertShard101_c20, s21]; rfl
  have s19 : checkG7Range 4681 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4681 + 1 = 4682 from rfl, g7CertShard101_c19, s20]; rfl
  have s18 : checkG7Range 4680 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4680 + 1 = 4681 from rfl, g7CertShard101_c18, s19]; rfl
  have s17 : checkG7Range 4679 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4679 + 1 = 4680 from rfl, g7CertShard101_c17, s18]; rfl
  have s16 : checkG7Range 4678 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4678 + 1 = 4679 from rfl, g7CertShard101_c16, s17]; rfl
  have s15 : checkG7Range 4677 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4677 + 1 = 4678 from rfl, g7CertShard101_c15, s16]; rfl
  have s14 : checkG7Range 4676 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4676 + 1 = 4677 from rfl, g7CertShard101_c14, s15]; rfl
  have s13 : checkG7Range 4675 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4675 + 1 = 4676 from rfl, g7CertShard101_c13, s14]; rfl
  have s12 : checkG7Range 4674 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4674 + 1 = 4675 from rfl, g7CertShard101_c12, s13]; rfl
  have s11 : checkG7Range 4673 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4673 + 1 = 4674 from rfl, g7CertShard101_c11, s12]; rfl
  have s10 : checkG7Range 4672 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4672 + 1 = 4673 from rfl, g7CertShard101_c10, s11]; rfl
  have s9 : checkG7Range 4671 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4671 + 1 = 4672 from rfl, g7CertShard101_c9, s10]; rfl
  have s8 : checkG7Range 4670 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4670 + 1 = 4671 from rfl, g7CertShard101_c8, s9]; rfl
  have s7 : checkG7Range 4669 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4669 + 1 = 4670 from rfl, g7CertShard101_c7, s8]; rfl
  have s6 : checkG7Range 4668 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4668 + 1 = 4669 from rfl, g7CertShard101_c6, s7]; rfl
  have s5 : checkG7Range 4667 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4667 + 1 = 4668 from rfl, g7CertShard101_c5, s6]; rfl
  have s4 : checkG7Range 4666 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4666 + 1 = 4667 from rfl, g7CertShard101_c4, s5]; rfl
  have s3 : checkG7Range 4665 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4665 + 1 = 4666 from rfl, g7CertShard101_c3, s4]; rfl
  have s2 : checkG7Range 4664 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4664 + 1 = 4665 from rfl, g7CertShard101_c2, s3]; rfl
  have s1 : checkG7Range 4663 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4663 + 1 = 4664 from rfl, g7CertShard101_c1, s2]; rfl
  rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4662 + 1 = 4663 from rfl, g7CertShard101_c0, s1]; rfl

end CubicGirth
