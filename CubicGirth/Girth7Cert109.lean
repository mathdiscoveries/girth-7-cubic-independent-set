module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c0 : checkG7Range 4853 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c1 : checkG7Range 4854 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c2 : checkG7Range 4855 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c3 : checkG7Range 4856 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c4 : checkG7Range 4857 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c5 : checkG7Range 4858 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c6 : checkG7Range 4859 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c7 : checkG7Range 4860 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c8 : checkG7Range 4861 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c9 : checkG7Range 4862 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c10 : checkG7Range 4863 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c11 : checkG7Range 4864 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c12 : checkG7Range 4865 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c13 : checkG7Range 4866 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c14 : checkG7Range 4867 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c15 : checkG7Range 4868 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c16 : checkG7Range 4869 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c17 : checkG7Range 4870 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c18 : checkG7Range 4871 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c19 : checkG7Range 4872 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c20 : checkG7Range 4873 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c21 : checkG7Range 4874 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c22 : checkG7Range 4875 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard109_c23 : checkG7Range 4876 1 = true := by decide +kernel

theorem g7CertShard109_ok : checkG7Range 4853 24 = true := by
  have s22 : checkG7Range 4875 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4875 + 1 = 4876 from rfl, g7CertShard109_c22, g7CertShard109_c23]; rfl
  have s21 : checkG7Range 4874 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4874 + 1 = 4875 from rfl, g7CertShard109_c21, s22]; rfl
  have s20 : checkG7Range 4873 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4873 + 1 = 4874 from rfl, g7CertShard109_c20, s21]; rfl
  have s19 : checkG7Range 4872 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4872 + 1 = 4873 from rfl, g7CertShard109_c19, s20]; rfl
  have s18 : checkG7Range 4871 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4871 + 1 = 4872 from rfl, g7CertShard109_c18, s19]; rfl
  have s17 : checkG7Range 4870 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4870 + 1 = 4871 from rfl, g7CertShard109_c17, s18]; rfl
  have s16 : checkG7Range 4869 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4869 + 1 = 4870 from rfl, g7CertShard109_c16, s17]; rfl
  have s15 : checkG7Range 4868 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4868 + 1 = 4869 from rfl, g7CertShard109_c15, s16]; rfl
  have s14 : checkG7Range 4867 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4867 + 1 = 4868 from rfl, g7CertShard109_c14, s15]; rfl
  have s13 : checkG7Range 4866 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4866 + 1 = 4867 from rfl, g7CertShard109_c13, s14]; rfl
  have s12 : checkG7Range 4865 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4865 + 1 = 4866 from rfl, g7CertShard109_c12, s13]; rfl
  have s11 : checkG7Range 4864 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4864 + 1 = 4865 from rfl, g7CertShard109_c11, s12]; rfl
  have s10 : checkG7Range 4863 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4863 + 1 = 4864 from rfl, g7CertShard109_c10, s11]; rfl
  have s9 : checkG7Range 4862 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4862 + 1 = 4863 from rfl, g7CertShard109_c9, s10]; rfl
  have s8 : checkG7Range 4861 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4861 + 1 = 4862 from rfl, g7CertShard109_c8, s9]; rfl
  have s7 : checkG7Range 4860 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4860 + 1 = 4861 from rfl, g7CertShard109_c7, s8]; rfl
  have s6 : checkG7Range 4859 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4859 + 1 = 4860 from rfl, g7CertShard109_c6, s7]; rfl
  have s5 : checkG7Range 4858 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4858 + 1 = 4859 from rfl, g7CertShard109_c5, s6]; rfl
  have s4 : checkG7Range 4857 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4857 + 1 = 4858 from rfl, g7CertShard109_c4, s5]; rfl
  have s3 : checkG7Range 4856 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4856 + 1 = 4857 from rfl, g7CertShard109_c3, s4]; rfl
  have s2 : checkG7Range 4855 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4855 + 1 = 4856 from rfl, g7CertShard109_c2, s3]; rfl
  have s1 : checkG7Range 4854 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4854 + 1 = 4855 from rfl, g7CertShard109_c1, s2]; rfl
  rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4853 + 1 = 4854 from rfl, g7CertShard109_c0, s1]; rfl

end CubicGirth
