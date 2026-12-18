module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c0 : checkG7Range 4802 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c1 : checkG7Range 4803 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c2 : checkG7Range 4804 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c3 : checkG7Range 4805 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c4 : checkG7Range 4806 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c5 : checkG7Range 4807 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c6 : checkG7Range 4808 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c7 : checkG7Range 4809 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c8 : checkG7Range 4810 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c9 : checkG7Range 4811 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c10 : checkG7Range 4812 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c11 : checkG7Range 4813 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c12 : checkG7Range 4814 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c13 : checkG7Range 4815 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c14 : checkG7Range 4816 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c15 : checkG7Range 4817 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c16 : checkG7Range 4818 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c17 : checkG7Range 4819 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c18 : checkG7Range 4820 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c19 : checkG7Range 4821 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c20 : checkG7Range 4822 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c21 : checkG7Range 4823 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c22 : checkG7Range 4824 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard107_c23 : checkG7Range 4825 1 = true := by decide +kernel

theorem g7CertShard107_ok : checkG7Range 4802 24 = true := by
  have s22 : checkG7Range 4824 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4824 + 1 = 4825 from rfl, g7CertShard107_c22, g7CertShard107_c23]; rfl
  have s21 : checkG7Range 4823 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4823 + 1 = 4824 from rfl, g7CertShard107_c21, s22]; rfl
  have s20 : checkG7Range 4822 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4822 + 1 = 4823 from rfl, g7CertShard107_c20, s21]; rfl
  have s19 : checkG7Range 4821 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4821 + 1 = 4822 from rfl, g7CertShard107_c19, s20]; rfl
  have s18 : checkG7Range 4820 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4820 + 1 = 4821 from rfl, g7CertShard107_c18, s19]; rfl
  have s17 : checkG7Range 4819 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4819 + 1 = 4820 from rfl, g7CertShard107_c17, s18]; rfl
  have s16 : checkG7Range 4818 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4818 + 1 = 4819 from rfl, g7CertShard107_c16, s17]; rfl
  have s15 : checkG7Range 4817 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4817 + 1 = 4818 from rfl, g7CertShard107_c15, s16]; rfl
  have s14 : checkG7Range 4816 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4816 + 1 = 4817 from rfl, g7CertShard107_c14, s15]; rfl
  have s13 : checkG7Range 4815 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4815 + 1 = 4816 from rfl, g7CertShard107_c13, s14]; rfl
  have s12 : checkG7Range 4814 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4814 + 1 = 4815 from rfl, g7CertShard107_c12, s13]; rfl
  have s11 : checkG7Range 4813 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4813 + 1 = 4814 from rfl, g7CertShard107_c11, s12]; rfl
  have s10 : checkG7Range 4812 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4812 + 1 = 4813 from rfl, g7CertShard107_c10, s11]; rfl
  have s9 : checkG7Range 4811 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4811 + 1 = 4812 from rfl, g7CertShard107_c9, s10]; rfl
  have s8 : checkG7Range 4810 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4810 + 1 = 4811 from rfl, g7CertShard107_c8, s9]; rfl
  have s7 : checkG7Range 4809 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4809 + 1 = 4810 from rfl, g7CertShard107_c7, s8]; rfl
  have s6 : checkG7Range 4808 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4808 + 1 = 4809 from rfl, g7CertShard107_c6, s7]; rfl
  have s5 : checkG7Range 4807 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4807 + 1 = 4808 from rfl, g7CertShard107_c5, s6]; rfl
  have s4 : checkG7Range 4806 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4806 + 1 = 4807 from rfl, g7CertShard107_c4, s5]; rfl
  have s3 : checkG7Range 4805 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4805 + 1 = 4806 from rfl, g7CertShard107_c3, s4]; rfl
  have s2 : checkG7Range 4804 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4804 + 1 = 4805 from rfl, g7CertShard107_c2, s3]; rfl
  have s1 : checkG7Range 4803 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4803 + 1 = 4804 from rfl, g7CertShard107_c1, s2]; rfl
  rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4802 + 1 = 4803 from rfl, g7CertShard107_c0, s1]; rfl

end CubicGirth
