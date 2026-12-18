module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard123_c0 : checkG7Range 5126 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard123_c1 : checkG7Range 5127 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard123_c2 : checkG7Range 5128 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard123_c3 : checkG7Range 5129 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard123_c4 : checkG7Range 5130 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard123_c5 : checkG7Range 5131 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard123_c6 : checkG7Range 5132 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard123_c7 : checkG7Range 5133 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard123_c8 : checkG7Range 5134 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard123_c9 : checkG7Range 5135 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard123_c10 : checkG7Range 5136 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard123_c11 : checkG7Range 5137 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard123_c12 : checkG7Range 5138 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard123_c13 : checkG7Range 5139 1 = true := by decide +kernel

theorem g7CertShard123_ok : checkG7Range 5126 14 = true := by
  have s12 : checkG7Range 5138 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 5138 + 1 = 5139 from rfl, g7CertShard123_c12, g7CertShard123_c13]; rfl
  have s11 : checkG7Range 5137 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 5137 + 1 = 5138 from rfl, g7CertShard123_c11, s12]; rfl
  have s10 : checkG7Range 5136 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 5136 + 1 = 5137 from rfl, g7CertShard123_c10, s11]; rfl
  have s9 : checkG7Range 5135 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 5135 + 1 = 5136 from rfl, g7CertShard123_c9, s10]; rfl
  have s8 : checkG7Range 5134 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 5134 + 1 = 5135 from rfl, g7CertShard123_c8, s9]; rfl
  have s7 : checkG7Range 5133 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 5133 + 1 = 5134 from rfl, g7CertShard123_c7, s8]; rfl
  have s6 : checkG7Range 5132 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 5132 + 1 = 5133 from rfl, g7CertShard123_c6, s7]; rfl
  have s5 : checkG7Range 5131 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 5131 + 1 = 5132 from rfl, g7CertShard123_c5, s6]; rfl
  have s4 : checkG7Range 5130 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 5130 + 1 = 5131 from rfl, g7CertShard123_c4, s5]; rfl
  have s3 : checkG7Range 5129 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 5129 + 1 = 5130 from rfl, g7CertShard123_c3, s4]; rfl
  have s2 : checkG7Range 5128 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 5128 + 1 = 5129 from rfl, g7CertShard123_c2, s3]; rfl
  have s1 : checkG7Range 5127 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 5127 + 1 = 5128 from rfl, g7CertShard123_c1, s2]; rfl
  rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 5126 + 1 = 5127 from rfl, g7CertShard123_c0, s1]; rfl

end CubicGirth
