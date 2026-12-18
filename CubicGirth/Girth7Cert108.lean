module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c0 : checkG7Range 4826 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c1 : checkG7Range 4827 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c2 : checkG7Range 4828 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c3 : checkG7Range 4829 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c4 : checkG7Range 4830 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c5 : checkG7Range 4831 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c6 : checkG7Range 4832 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c7 : checkG7Range 4833 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c8 : checkG7Range 4834 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c9 : checkG7Range 4835 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c10 : checkG7Range 4836 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c11 : checkG7Range 4837 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c12 : checkG7Range 4838 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c13 : checkG7Range 4839 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c14 : checkG7Range 4840 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c15 : checkG7Range 4841 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c16 : checkG7Range 4842 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c17 : checkG7Range 4843 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c18 : checkG7Range 4844 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c19 : checkG7Range 4845 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c20 : checkG7Range 4846 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c21 : checkG7Range 4847 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c22 : checkG7Range 4848 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c23 : checkG7Range 4849 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c24 : checkG7Range 4850 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c25 : checkG7Range 4851 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard108_c26 : checkG7Range 4852 1 = true := by decide +kernel

theorem g7CertShard108_ok : checkG7Range 4826 27 = true := by
  have s25 : checkG7Range 4851 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4851 + 1 = 4852 from rfl, g7CertShard108_c25, g7CertShard108_c26]; rfl
  have s24 : checkG7Range 4850 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4850 + 1 = 4851 from rfl, g7CertShard108_c24, s25]; rfl
  have s23 : checkG7Range 4849 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4849 + 1 = 4850 from rfl, g7CertShard108_c23, s24]; rfl
  have s22 : checkG7Range 4848 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4848 + 1 = 4849 from rfl, g7CertShard108_c22, s23]; rfl
  have s21 : checkG7Range 4847 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4847 + 1 = 4848 from rfl, g7CertShard108_c21, s22]; rfl
  have s20 : checkG7Range 4846 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4846 + 1 = 4847 from rfl, g7CertShard108_c20, s21]; rfl
  have s19 : checkG7Range 4845 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4845 + 1 = 4846 from rfl, g7CertShard108_c19, s20]; rfl
  have s18 : checkG7Range 4844 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4844 + 1 = 4845 from rfl, g7CertShard108_c18, s19]; rfl
  have s17 : checkG7Range 4843 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4843 + 1 = 4844 from rfl, g7CertShard108_c17, s18]; rfl
  have s16 : checkG7Range 4842 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4842 + 1 = 4843 from rfl, g7CertShard108_c16, s17]; rfl
  have s15 : checkG7Range 4841 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4841 + 1 = 4842 from rfl, g7CertShard108_c15, s16]; rfl
  have s14 : checkG7Range 4840 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4840 + 1 = 4841 from rfl, g7CertShard108_c14, s15]; rfl
  have s13 : checkG7Range 4839 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4839 + 1 = 4840 from rfl, g7CertShard108_c13, s14]; rfl
  have s12 : checkG7Range 4838 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4838 + 1 = 4839 from rfl, g7CertShard108_c12, s13]; rfl
  have s11 : checkG7Range 4837 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4837 + 1 = 4838 from rfl, g7CertShard108_c11, s12]; rfl
  have s10 : checkG7Range 4836 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4836 + 1 = 4837 from rfl, g7CertShard108_c10, s11]; rfl
  have s9 : checkG7Range 4835 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4835 + 1 = 4836 from rfl, g7CertShard108_c9, s10]; rfl
  have s8 : checkG7Range 4834 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4834 + 1 = 4835 from rfl, g7CertShard108_c8, s9]; rfl
  have s7 : checkG7Range 4833 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4833 + 1 = 4834 from rfl, g7CertShard108_c7, s8]; rfl
  have s6 : checkG7Range 4832 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4832 + 1 = 4833 from rfl, g7CertShard108_c6, s7]; rfl
  have s5 : checkG7Range 4831 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4831 + 1 = 4832 from rfl, g7CertShard108_c5, s6]; rfl
  have s4 : checkG7Range 4830 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4830 + 1 = 4831 from rfl, g7CertShard108_c4, s5]; rfl
  have s3 : checkG7Range 4829 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4829 + 1 = 4830 from rfl, g7CertShard108_c3, s4]; rfl
  have s2 : checkG7Range 4828 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4828 + 1 = 4829 from rfl, g7CertShard108_c2, s3]; rfl
  have s1 : checkG7Range 4827 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4827 + 1 = 4828 from rfl, g7CertShard108_c1, s2]; rfl
  rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4826 + 1 = 4827 from rfl, g7CertShard108_c0, s1]; rfl

end CubicGirth
