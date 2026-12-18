module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard115_c0 : checkG7Range 4980 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard115_c1 : checkG7Range 4981 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard115_c2 : checkG7Range 4982 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard115_c3 : checkG7Range 4983 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard115_c4 : checkG7Range 4984 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard115_c5 : checkG7Range 4985 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard115_c6 : checkG7Range 4986 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard115_c7 : checkG7Range 4987 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard115_c8 : checkG7Range 4988 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard115_c9 : checkG7Range 4989 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard115_c10 : checkG7Range 4990 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard115_c11 : checkG7Range 4991 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard115_c12 : checkG7Range 4992 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard115_c13 : checkG7Range 4993 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard115_c14 : checkG7Range 4994 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard115_c15 : checkG7Range 4995 1 = true := by decide +kernel

theorem g7CertShard115_ok : checkG7Range 4980 16 = true := by
  have s14 : checkG7Range 4994 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4994 + 1 = 4995 from rfl, g7CertShard115_c14, g7CertShard115_c15]; rfl
  have s13 : checkG7Range 4993 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4993 + 1 = 4994 from rfl, g7CertShard115_c13, s14]; rfl
  have s12 : checkG7Range 4992 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4992 + 1 = 4993 from rfl, g7CertShard115_c12, s13]; rfl
  have s11 : checkG7Range 4991 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4991 + 1 = 4992 from rfl, g7CertShard115_c11, s12]; rfl
  have s10 : checkG7Range 4990 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4990 + 1 = 4991 from rfl, g7CertShard115_c10, s11]; rfl
  have s9 : checkG7Range 4989 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4989 + 1 = 4990 from rfl, g7CertShard115_c9, s10]; rfl
  have s8 : checkG7Range 4988 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4988 + 1 = 4989 from rfl, g7CertShard115_c8, s9]; rfl
  have s7 : checkG7Range 4987 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4987 + 1 = 4988 from rfl, g7CertShard115_c7, s8]; rfl
  have s6 : checkG7Range 4986 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4986 + 1 = 4987 from rfl, g7CertShard115_c6, s7]; rfl
  have s5 : checkG7Range 4985 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4985 + 1 = 4986 from rfl, g7CertShard115_c5, s6]; rfl
  have s4 : checkG7Range 4984 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4984 + 1 = 4985 from rfl, g7CertShard115_c4, s5]; rfl
  have s3 : checkG7Range 4983 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4983 + 1 = 4984 from rfl, g7CertShard115_c3, s4]; rfl
  have s2 : checkG7Range 4982 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4982 + 1 = 4983 from rfl, g7CertShard115_c2, s3]; rfl
  have s1 : checkG7Range 4981 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4981 + 1 = 4982 from rfl, g7CertShard115_c1, s2]; rfl
  rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4980 + 1 = 4981 from rfl, g7CertShard115_c0, s1]; rfl

end CubicGirth
