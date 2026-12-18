module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c0 : checkG7Range 4939 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c1 : checkG7Range 4940 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c2 : checkG7Range 4941 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c3 : checkG7Range 4942 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c4 : checkG7Range 4943 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c5 : checkG7Range 4944 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c6 : checkG7Range 4945 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c7 : checkG7Range 4946 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c8 : checkG7Range 4947 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c9 : checkG7Range 4948 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c10 : checkG7Range 4949 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c11 : checkG7Range 4950 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c12 : checkG7Range 4951 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c13 : checkG7Range 4952 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c14 : checkG7Range 4953 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c15 : checkG7Range 4954 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c16 : checkG7Range 4955 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c17 : checkG7Range 4956 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c18 : checkG7Range 4957 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c19 : checkG7Range 4958 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c20 : checkG7Range 4959 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c21 : checkG7Range 4960 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c22 : checkG7Range 4961 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard113_c23 : checkG7Range 4962 1 = true := by decide +kernel

theorem g7CertShard113_ok : checkG7Range 4939 24 = true := by
  have s22 : checkG7Range 4961 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4961 + 1 = 4962 from rfl, g7CertShard113_c22, g7CertShard113_c23]; rfl
  have s21 : checkG7Range 4960 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4960 + 1 = 4961 from rfl, g7CertShard113_c21, s22]; rfl
  have s20 : checkG7Range 4959 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4959 + 1 = 4960 from rfl, g7CertShard113_c20, s21]; rfl
  have s19 : checkG7Range 4958 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4958 + 1 = 4959 from rfl, g7CertShard113_c19, s20]; rfl
  have s18 : checkG7Range 4957 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4957 + 1 = 4958 from rfl, g7CertShard113_c18, s19]; rfl
  have s17 : checkG7Range 4956 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4956 + 1 = 4957 from rfl, g7CertShard113_c17, s18]; rfl
  have s16 : checkG7Range 4955 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4955 + 1 = 4956 from rfl, g7CertShard113_c16, s17]; rfl
  have s15 : checkG7Range 4954 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4954 + 1 = 4955 from rfl, g7CertShard113_c15, s16]; rfl
  have s14 : checkG7Range 4953 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4953 + 1 = 4954 from rfl, g7CertShard113_c14, s15]; rfl
  have s13 : checkG7Range 4952 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4952 + 1 = 4953 from rfl, g7CertShard113_c13, s14]; rfl
  have s12 : checkG7Range 4951 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4951 + 1 = 4952 from rfl, g7CertShard113_c12, s13]; rfl
  have s11 : checkG7Range 4950 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4950 + 1 = 4951 from rfl, g7CertShard113_c11, s12]; rfl
  have s10 : checkG7Range 4949 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4949 + 1 = 4950 from rfl, g7CertShard113_c10, s11]; rfl
  have s9 : checkG7Range 4948 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4948 + 1 = 4949 from rfl, g7CertShard113_c9, s10]; rfl
  have s8 : checkG7Range 4947 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4947 + 1 = 4948 from rfl, g7CertShard113_c8, s9]; rfl
  have s7 : checkG7Range 4946 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4946 + 1 = 4947 from rfl, g7CertShard113_c7, s8]; rfl
  have s6 : checkG7Range 4945 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4945 + 1 = 4946 from rfl, g7CertShard113_c6, s7]; rfl
  have s5 : checkG7Range 4944 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4944 + 1 = 4945 from rfl, g7CertShard113_c5, s6]; rfl
  have s4 : checkG7Range 4943 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4943 + 1 = 4944 from rfl, g7CertShard113_c4, s5]; rfl
  have s3 : checkG7Range 4942 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4942 + 1 = 4943 from rfl, g7CertShard113_c3, s4]; rfl
  have s2 : checkG7Range 4941 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4941 + 1 = 4942 from rfl, g7CertShard113_c2, s3]; rfl
  have s1 : checkG7Range 4940 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4940 + 1 = 4941 from rfl, g7CertShard113_c1, s2]; rfl
  rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4939 + 1 = 4940 from rfl, g7CertShard113_c0, s1]; rfl

end CubicGirth
