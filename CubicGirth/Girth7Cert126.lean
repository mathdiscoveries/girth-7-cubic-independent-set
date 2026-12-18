module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard126_c0 : checkG7Range 5168 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard126_c1 : checkG7Range 5169 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard126_c2 : checkG7Range 5170 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard126_c3 : checkG7Range 5171 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard126_c4 : checkG7Range 5172 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard126_c5 : checkG7Range 5173 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard126_c6 : checkG7Range 5174 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard126_c7 : checkG7Range 5175 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard126_c8 : checkG7Range 5176 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard126_c9 : checkG7Range 5177 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard126_c10 : checkG7Range 5178 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard126_c11 : checkG7Range 5179 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard126_c12 : checkG7Range 5180 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard126_c13 : checkG7Range 5181 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard126_c14 : checkG7Range 5182 1 = true := by decide +kernel

theorem g7CertShard126_ok : checkG7Range 5168 15 = true := by
  have s13 : checkG7Range 5181 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 5181 + 1 = 5182 from rfl, g7CertShard126_c13, g7CertShard126_c14]; rfl
  have s12 : checkG7Range 5180 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 5180 + 1 = 5181 from rfl, g7CertShard126_c12, s13]; rfl
  have s11 : checkG7Range 5179 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 5179 + 1 = 5180 from rfl, g7CertShard126_c11, s12]; rfl
  have s10 : checkG7Range 5178 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 5178 + 1 = 5179 from rfl, g7CertShard126_c10, s11]; rfl
  have s9 : checkG7Range 5177 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 5177 + 1 = 5178 from rfl, g7CertShard126_c9, s10]; rfl
  have s8 : checkG7Range 5176 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 5176 + 1 = 5177 from rfl, g7CertShard126_c8, s9]; rfl
  have s7 : checkG7Range 5175 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 5175 + 1 = 5176 from rfl, g7CertShard126_c7, s8]; rfl
  have s6 : checkG7Range 5174 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 5174 + 1 = 5175 from rfl, g7CertShard126_c6, s7]; rfl
  have s5 : checkG7Range 5173 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 5173 + 1 = 5174 from rfl, g7CertShard126_c5, s6]; rfl
  have s4 : checkG7Range 5172 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 5172 + 1 = 5173 from rfl, g7CertShard126_c4, s5]; rfl
  have s3 : checkG7Range 5171 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 5171 + 1 = 5172 from rfl, g7CertShard126_c3, s4]; rfl
  have s2 : checkG7Range 5170 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 5170 + 1 = 5171 from rfl, g7CertShard126_c2, s3]; rfl
  have s1 : checkG7Range 5169 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 5169 + 1 = 5170 from rfl, g7CertShard126_c1, s2]; rfl
  rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 5168 + 1 = 5169 from rfl, g7CertShard126_c0, s1]; rfl

end CubicGirth
