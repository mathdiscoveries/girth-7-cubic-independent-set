module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c0 : checkG7Range 4736 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c1 : checkG7Range 4737 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c2 : checkG7Range 4738 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c3 : checkG7Range 4739 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c4 : checkG7Range 4740 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c5 : checkG7Range 4741 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c6 : checkG7Range 4742 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c7 : checkG7Range 4743 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c8 : checkG7Range 4744 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c9 : checkG7Range 4745 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c10 : checkG7Range 4746 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c11 : checkG7Range 4747 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c12 : checkG7Range 4748 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c13 : checkG7Range 4749 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c14 : checkG7Range 4750 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c15 : checkG7Range 4751 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c16 : checkG7Range 4752 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c17 : checkG7Range 4753 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c18 : checkG7Range 4754 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard104_c19 : checkG7Range 4755 1 = true := by decide +kernel

theorem g7CertShard104_ok : checkG7Range 4736 20 = true := by
  have s18 : checkG7Range 4754 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4754 + 1 = 4755 from rfl, g7CertShard104_c18, g7CertShard104_c19]; rfl
  have s17 : checkG7Range 4753 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4753 + 1 = 4754 from rfl, g7CertShard104_c17, s18]; rfl
  have s16 : checkG7Range 4752 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4752 + 1 = 4753 from rfl, g7CertShard104_c16, s17]; rfl
  have s15 : checkG7Range 4751 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4751 + 1 = 4752 from rfl, g7CertShard104_c15, s16]; rfl
  have s14 : checkG7Range 4750 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4750 + 1 = 4751 from rfl, g7CertShard104_c14, s15]; rfl
  have s13 : checkG7Range 4749 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4749 + 1 = 4750 from rfl, g7CertShard104_c13, s14]; rfl
  have s12 : checkG7Range 4748 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4748 + 1 = 4749 from rfl, g7CertShard104_c12, s13]; rfl
  have s11 : checkG7Range 4747 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4747 + 1 = 4748 from rfl, g7CertShard104_c11, s12]; rfl
  have s10 : checkG7Range 4746 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4746 + 1 = 4747 from rfl, g7CertShard104_c10, s11]; rfl
  have s9 : checkG7Range 4745 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4745 + 1 = 4746 from rfl, g7CertShard104_c9, s10]; rfl
  have s8 : checkG7Range 4744 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4744 + 1 = 4745 from rfl, g7CertShard104_c8, s9]; rfl
  have s7 : checkG7Range 4743 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4743 + 1 = 4744 from rfl, g7CertShard104_c7, s8]; rfl
  have s6 : checkG7Range 4742 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4742 + 1 = 4743 from rfl, g7CertShard104_c6, s7]; rfl
  have s5 : checkG7Range 4741 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4741 + 1 = 4742 from rfl, g7CertShard104_c5, s6]; rfl
  have s4 : checkG7Range 4740 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4740 + 1 = 4741 from rfl, g7CertShard104_c4, s5]; rfl
  have s3 : checkG7Range 4739 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4739 + 1 = 4740 from rfl, g7CertShard104_c3, s4]; rfl
  have s2 : checkG7Range 4738 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4738 + 1 = 4739 from rfl, g7CertShard104_c2, s3]; rfl
  have s1 : checkG7Range 4737 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4737 + 1 = 4738 from rfl, g7CertShard104_c1, s2]; rfl
  rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4736 + 1 = 4737 from rfl, g7CertShard104_c0, s1]; rfl

end CubicGirth
