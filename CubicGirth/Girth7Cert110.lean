module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c0 : checkG7Range 4877 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c1 : checkG7Range 4878 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c2 : checkG7Range 4879 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c3 : checkG7Range 4880 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c4 : checkG7Range 4881 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c5 : checkG7Range 4882 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c6 : checkG7Range 4883 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c7 : checkG7Range 4884 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c8 : checkG7Range 4885 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c9 : checkG7Range 4886 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c10 : checkG7Range 4887 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c11 : checkG7Range 4888 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c12 : checkG7Range 4889 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c13 : checkG7Range 4890 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c14 : checkG7Range 4891 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c15 : checkG7Range 4892 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c16 : checkG7Range 4893 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c17 : checkG7Range 4894 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c18 : checkG7Range 4895 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c19 : checkG7Range 4896 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard110_c20 : checkG7Range 4897 1 = true := by decide +kernel

theorem g7CertShard110_ok : checkG7Range 4877 21 = true := by
  have s19 : checkG7Range 4896 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4896 + 1 = 4897 from rfl, g7CertShard110_c19, g7CertShard110_c20]; rfl
  have s18 : checkG7Range 4895 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4895 + 1 = 4896 from rfl, g7CertShard110_c18, s19]; rfl
  have s17 : checkG7Range 4894 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4894 + 1 = 4895 from rfl, g7CertShard110_c17, s18]; rfl
  have s16 : checkG7Range 4893 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4893 + 1 = 4894 from rfl, g7CertShard110_c16, s17]; rfl
  have s15 : checkG7Range 4892 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4892 + 1 = 4893 from rfl, g7CertShard110_c15, s16]; rfl
  have s14 : checkG7Range 4891 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4891 + 1 = 4892 from rfl, g7CertShard110_c14, s15]; rfl
  have s13 : checkG7Range 4890 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4890 + 1 = 4891 from rfl, g7CertShard110_c13, s14]; rfl
  have s12 : checkG7Range 4889 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4889 + 1 = 4890 from rfl, g7CertShard110_c12, s13]; rfl
  have s11 : checkG7Range 4888 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4888 + 1 = 4889 from rfl, g7CertShard110_c11, s12]; rfl
  have s10 : checkG7Range 4887 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4887 + 1 = 4888 from rfl, g7CertShard110_c10, s11]; rfl
  have s9 : checkG7Range 4886 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4886 + 1 = 4887 from rfl, g7CertShard110_c9, s10]; rfl
  have s8 : checkG7Range 4885 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4885 + 1 = 4886 from rfl, g7CertShard110_c8, s9]; rfl
  have s7 : checkG7Range 4884 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4884 + 1 = 4885 from rfl, g7CertShard110_c7, s8]; rfl
  have s6 : checkG7Range 4883 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4883 + 1 = 4884 from rfl, g7CertShard110_c6, s7]; rfl
  have s5 : checkG7Range 4882 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4882 + 1 = 4883 from rfl, g7CertShard110_c5, s6]; rfl
  have s4 : checkG7Range 4881 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4881 + 1 = 4882 from rfl, g7CertShard110_c4, s5]; rfl
  have s3 : checkG7Range 4880 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4880 + 1 = 4881 from rfl, g7CertShard110_c3, s4]; rfl
  have s2 : checkG7Range 4879 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4879 + 1 = 4880 from rfl, g7CertShard110_c2, s3]; rfl
  have s1 : checkG7Range 4878 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4878 + 1 = 4879 from rfl, g7CertShard110_c1, s2]; rfl
  rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4877 + 1 = 4878 from rfl, g7CertShard110_c0, s1]; rfl

end CubicGirth
