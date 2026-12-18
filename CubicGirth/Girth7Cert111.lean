module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c0 : checkG7Range 4898 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c1 : checkG7Range 4899 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c2 : checkG7Range 4900 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c3 : checkG7Range 4901 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c4 : checkG7Range 4902 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c5 : checkG7Range 4903 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c6 : checkG7Range 4904 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c7 : checkG7Range 4905 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c8 : checkG7Range 4906 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c9 : checkG7Range 4907 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c10 : checkG7Range 4908 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c11 : checkG7Range 4909 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c12 : checkG7Range 4910 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c13 : checkG7Range 4911 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c14 : checkG7Range 4912 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c15 : checkG7Range 4913 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c16 : checkG7Range 4914 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c17 : checkG7Range 4915 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c18 : checkG7Range 4916 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c19 : checkG7Range 4917 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard111_c20 : checkG7Range 4918 1 = true := by decide +kernel

theorem g7CertShard111_ok : checkG7Range 4898 21 = true := by
  have s19 : checkG7Range 4917 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4917 + 1 = 4918 from rfl, g7CertShard111_c19, g7CertShard111_c20]; rfl
  have s18 : checkG7Range 4916 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4916 + 1 = 4917 from rfl, g7CertShard111_c18, s19]; rfl
  have s17 : checkG7Range 4915 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4915 + 1 = 4916 from rfl, g7CertShard111_c17, s18]; rfl
  have s16 : checkG7Range 4914 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4914 + 1 = 4915 from rfl, g7CertShard111_c16, s17]; rfl
  have s15 : checkG7Range 4913 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4913 + 1 = 4914 from rfl, g7CertShard111_c15, s16]; rfl
  have s14 : checkG7Range 4912 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4912 + 1 = 4913 from rfl, g7CertShard111_c14, s15]; rfl
  have s13 : checkG7Range 4911 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4911 + 1 = 4912 from rfl, g7CertShard111_c13, s14]; rfl
  have s12 : checkG7Range 4910 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4910 + 1 = 4911 from rfl, g7CertShard111_c12, s13]; rfl
  have s11 : checkG7Range 4909 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4909 + 1 = 4910 from rfl, g7CertShard111_c11, s12]; rfl
  have s10 : checkG7Range 4908 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4908 + 1 = 4909 from rfl, g7CertShard111_c10, s11]; rfl
  have s9 : checkG7Range 4907 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4907 + 1 = 4908 from rfl, g7CertShard111_c9, s10]; rfl
  have s8 : checkG7Range 4906 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4906 + 1 = 4907 from rfl, g7CertShard111_c8, s9]; rfl
  have s7 : checkG7Range 4905 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4905 + 1 = 4906 from rfl, g7CertShard111_c7, s8]; rfl
  have s6 : checkG7Range 4904 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4904 + 1 = 4905 from rfl, g7CertShard111_c6, s7]; rfl
  have s5 : checkG7Range 4903 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4903 + 1 = 4904 from rfl, g7CertShard111_c5, s6]; rfl
  have s4 : checkG7Range 4902 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4902 + 1 = 4903 from rfl, g7CertShard111_c4, s5]; rfl
  have s3 : checkG7Range 4901 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4901 + 1 = 4902 from rfl, g7CertShard111_c3, s4]; rfl
  have s2 : checkG7Range 4900 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4900 + 1 = 4901 from rfl, g7CertShard111_c2, s3]; rfl
  have s1 : checkG7Range 4899 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4899 + 1 = 4900 from rfl, g7CertShard111_c1, s2]; rfl
  rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4898 + 1 = 4899 from rfl, g7CertShard111_c0, s1]; rfl

end CubicGirth
