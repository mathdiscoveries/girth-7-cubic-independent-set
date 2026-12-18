module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard121_c0 : checkG7Range 5096 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard121_c1 : checkG7Range 5097 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard121_c2 : checkG7Range 5098 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard121_c3 : checkG7Range 5099 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard121_c4 : checkG7Range 5100 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard121_c5 : checkG7Range 5101 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard121_c6 : checkG7Range 5102 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard121_c7 : checkG7Range 5103 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard121_c8 : checkG7Range 5104 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard121_c9 : checkG7Range 5105 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard121_c10 : checkG7Range 5106 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard121_c11 : checkG7Range 5107 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard121_c12 : checkG7Range 5108 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard121_c13 : checkG7Range 5109 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard121_c14 : checkG7Range 5110 1 = true := by decide +kernel

theorem g7CertShard121_ok : checkG7Range 5096 15 = true := by
  have s13 : checkG7Range 5109 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 5109 + 1 = 5110 from rfl, g7CertShard121_c13, g7CertShard121_c14]; rfl
  have s12 : checkG7Range 5108 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 5108 + 1 = 5109 from rfl, g7CertShard121_c12, s13]; rfl
  have s11 : checkG7Range 5107 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 5107 + 1 = 5108 from rfl, g7CertShard121_c11, s12]; rfl
  have s10 : checkG7Range 5106 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 5106 + 1 = 5107 from rfl, g7CertShard121_c10, s11]; rfl
  have s9 : checkG7Range 5105 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 5105 + 1 = 5106 from rfl, g7CertShard121_c9, s10]; rfl
  have s8 : checkG7Range 5104 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 5104 + 1 = 5105 from rfl, g7CertShard121_c8, s9]; rfl
  have s7 : checkG7Range 5103 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 5103 + 1 = 5104 from rfl, g7CertShard121_c7, s8]; rfl
  have s6 : checkG7Range 5102 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 5102 + 1 = 5103 from rfl, g7CertShard121_c6, s7]; rfl
  have s5 : checkG7Range 5101 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 5101 + 1 = 5102 from rfl, g7CertShard121_c5, s6]; rfl
  have s4 : checkG7Range 5100 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 5100 + 1 = 5101 from rfl, g7CertShard121_c4, s5]; rfl
  have s3 : checkG7Range 5099 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 5099 + 1 = 5100 from rfl, g7CertShard121_c3, s4]; rfl
  have s2 : checkG7Range 5098 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 5098 + 1 = 5099 from rfl, g7CertShard121_c2, s3]; rfl
  have s1 : checkG7Range 5097 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 5097 + 1 = 5098 from rfl, g7CertShard121_c1, s2]; rfl
  rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 5096 + 1 = 5097 from rfl, g7CertShard121_c0, s1]; rfl

end CubicGirth
