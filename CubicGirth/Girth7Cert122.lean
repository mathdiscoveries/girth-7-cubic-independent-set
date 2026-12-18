module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard122_c0 : checkG7Range 5111 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard122_c1 : checkG7Range 5112 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard122_c2 : checkG7Range 5113 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard122_c3 : checkG7Range 5114 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard122_c4 : checkG7Range 5115 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard122_c5 : checkG7Range 5116 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard122_c6 : checkG7Range 5117 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard122_c7 : checkG7Range 5118 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard122_c8 : checkG7Range 5119 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard122_c9 : checkG7Range 5120 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard122_c10 : checkG7Range 5121 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard122_c11 : checkG7Range 5122 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard122_c12 : checkG7Range 5123 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard122_c13 : checkG7Range 5124 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard122_c14 : checkG7Range 5125 1 = true := by decide +kernel

theorem g7CertShard122_ok : checkG7Range 5111 15 = true := by
  have s13 : checkG7Range 5124 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 5124 + 1 = 5125 from rfl, g7CertShard122_c13, g7CertShard122_c14]; rfl
  have s12 : checkG7Range 5123 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 5123 + 1 = 5124 from rfl, g7CertShard122_c12, s13]; rfl
  have s11 : checkG7Range 5122 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 5122 + 1 = 5123 from rfl, g7CertShard122_c11, s12]; rfl
  have s10 : checkG7Range 5121 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 5121 + 1 = 5122 from rfl, g7CertShard122_c10, s11]; rfl
  have s9 : checkG7Range 5120 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 5120 + 1 = 5121 from rfl, g7CertShard122_c9, s10]; rfl
  have s8 : checkG7Range 5119 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 5119 + 1 = 5120 from rfl, g7CertShard122_c8, s9]; rfl
  have s7 : checkG7Range 5118 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 5118 + 1 = 5119 from rfl, g7CertShard122_c7, s8]; rfl
  have s6 : checkG7Range 5117 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 5117 + 1 = 5118 from rfl, g7CertShard122_c6, s7]; rfl
  have s5 : checkG7Range 5116 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 5116 + 1 = 5117 from rfl, g7CertShard122_c5, s6]; rfl
  have s4 : checkG7Range 5115 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 5115 + 1 = 5116 from rfl, g7CertShard122_c4, s5]; rfl
  have s3 : checkG7Range 5114 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 5114 + 1 = 5115 from rfl, g7CertShard122_c3, s4]; rfl
  have s2 : checkG7Range 5113 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 5113 + 1 = 5114 from rfl, g7CertShard122_c2, s3]; rfl
  have s1 : checkG7Range 5112 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 5112 + 1 = 5113 from rfl, g7CertShard122_c1, s2]; rfl
  rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 5111 + 1 = 5112 from rfl, g7CertShard122_c0, s1]; rfl

end CubicGirth
