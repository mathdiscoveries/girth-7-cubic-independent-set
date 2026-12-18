module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard125_c0 : checkG7Range 5154 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard125_c1 : checkG7Range 5155 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard125_c2 : checkG7Range 5156 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard125_c3 : checkG7Range 5157 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard125_c4 : checkG7Range 5158 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard125_c5 : checkG7Range 5159 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard125_c6 : checkG7Range 5160 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard125_c7 : checkG7Range 5161 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard125_c8 : checkG7Range 5162 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard125_c9 : checkG7Range 5163 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard125_c10 : checkG7Range 5164 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard125_c11 : checkG7Range 5165 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard125_c12 : checkG7Range 5166 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard125_c13 : checkG7Range 5167 1 = true := by decide +kernel

theorem g7CertShard125_ok : checkG7Range 5154 14 = true := by
  have s12 : checkG7Range 5166 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 5166 + 1 = 5167 from rfl, g7CertShard125_c12, g7CertShard125_c13]; rfl
  have s11 : checkG7Range 5165 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 5165 + 1 = 5166 from rfl, g7CertShard125_c11, s12]; rfl
  have s10 : checkG7Range 5164 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 5164 + 1 = 5165 from rfl, g7CertShard125_c10, s11]; rfl
  have s9 : checkG7Range 5163 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 5163 + 1 = 5164 from rfl, g7CertShard125_c9, s10]; rfl
  have s8 : checkG7Range 5162 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 5162 + 1 = 5163 from rfl, g7CertShard125_c8, s9]; rfl
  have s7 : checkG7Range 5161 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 5161 + 1 = 5162 from rfl, g7CertShard125_c7, s8]; rfl
  have s6 : checkG7Range 5160 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 5160 + 1 = 5161 from rfl, g7CertShard125_c6, s7]; rfl
  have s5 : checkG7Range 5159 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 5159 + 1 = 5160 from rfl, g7CertShard125_c5, s6]; rfl
  have s4 : checkG7Range 5158 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 5158 + 1 = 5159 from rfl, g7CertShard125_c4, s5]; rfl
  have s3 : checkG7Range 5157 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 5157 + 1 = 5158 from rfl, g7CertShard125_c3, s4]; rfl
  have s2 : checkG7Range 5156 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 5156 + 1 = 5157 from rfl, g7CertShard125_c2, s3]; rfl
  have s1 : checkG7Range 5155 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 5155 + 1 = 5156 from rfl, g7CertShard125_c1, s2]; rfl
  rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 5154 + 1 = 5155 from rfl, g7CertShard125_c0, s1]; rfl

end CubicGirth
