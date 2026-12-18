module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c0 : checkG7Range 5035 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c1 : checkG7Range 5036 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c2 : checkG7Range 5037 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c3 : checkG7Range 5038 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c4 : checkG7Range 5039 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c5 : checkG7Range 5040 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c6 : checkG7Range 5041 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c7 : checkG7Range 5042 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c8 : checkG7Range 5043 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c9 : checkG7Range 5044 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c10 : checkG7Range 5045 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c11 : checkG7Range 5046 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c12 : checkG7Range 5047 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c13 : checkG7Range 5048 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c14 : checkG7Range 5049 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c15 : checkG7Range 5050 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c16 : checkG7Range 5051 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c17 : checkG7Range 5052 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c18 : checkG7Range 5053 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c19 : checkG7Range 5054 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard118_c20 : checkG7Range 5055 1 = true := by decide +kernel

theorem g7CertShard118_ok : checkG7Range 5035 21 = true := by
  have s19 : checkG7Range 5054 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 5054 + 1 = 5055 from rfl, g7CertShard118_c19, g7CertShard118_c20]; rfl
  have s18 : checkG7Range 5053 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 5053 + 1 = 5054 from rfl, g7CertShard118_c18, s19]; rfl
  have s17 : checkG7Range 5052 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 5052 + 1 = 5053 from rfl, g7CertShard118_c17, s18]; rfl
  have s16 : checkG7Range 5051 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 5051 + 1 = 5052 from rfl, g7CertShard118_c16, s17]; rfl
  have s15 : checkG7Range 5050 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 5050 + 1 = 5051 from rfl, g7CertShard118_c15, s16]; rfl
  have s14 : checkG7Range 5049 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 5049 + 1 = 5050 from rfl, g7CertShard118_c14, s15]; rfl
  have s13 : checkG7Range 5048 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 5048 + 1 = 5049 from rfl, g7CertShard118_c13, s14]; rfl
  have s12 : checkG7Range 5047 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 5047 + 1 = 5048 from rfl, g7CertShard118_c12, s13]; rfl
  have s11 : checkG7Range 5046 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 5046 + 1 = 5047 from rfl, g7CertShard118_c11, s12]; rfl
  have s10 : checkG7Range 5045 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 5045 + 1 = 5046 from rfl, g7CertShard118_c10, s11]; rfl
  have s9 : checkG7Range 5044 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 5044 + 1 = 5045 from rfl, g7CertShard118_c9, s10]; rfl
  have s8 : checkG7Range 5043 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 5043 + 1 = 5044 from rfl, g7CertShard118_c8, s9]; rfl
  have s7 : checkG7Range 5042 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 5042 + 1 = 5043 from rfl, g7CertShard118_c7, s8]; rfl
  have s6 : checkG7Range 5041 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 5041 + 1 = 5042 from rfl, g7CertShard118_c6, s7]; rfl
  have s5 : checkG7Range 5040 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 5040 + 1 = 5041 from rfl, g7CertShard118_c5, s6]; rfl
  have s4 : checkG7Range 5039 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 5039 + 1 = 5040 from rfl, g7CertShard118_c4, s5]; rfl
  have s3 : checkG7Range 5038 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 5038 + 1 = 5039 from rfl, g7CertShard118_c3, s4]; rfl
  have s2 : checkG7Range 5037 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 5037 + 1 = 5038 from rfl, g7CertShard118_c2, s3]; rfl
  have s1 : checkG7Range 5036 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 5036 + 1 = 5037 from rfl, g7CertShard118_c1, s2]; rfl
  rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 5035 + 1 = 5036 from rfl, g7CertShard118_c0, s1]; rfl

end CubicGirth
