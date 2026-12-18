module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c0 : checkG7Range 4780 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c1 : checkG7Range 4781 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c2 : checkG7Range 4782 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c3 : checkG7Range 4783 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c4 : checkG7Range 4784 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c5 : checkG7Range 4785 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c6 : checkG7Range 4786 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c7 : checkG7Range 4787 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c8 : checkG7Range 4788 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c9 : checkG7Range 4789 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c10 : checkG7Range 4790 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c11 : checkG7Range 4791 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c12 : checkG7Range 4792 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c13 : checkG7Range 4793 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c14 : checkG7Range 4794 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c15 : checkG7Range 4795 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c16 : checkG7Range 4796 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c17 : checkG7Range 4797 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c18 : checkG7Range 4798 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c19 : checkG7Range 4799 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c20 : checkG7Range 4800 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard106_c21 : checkG7Range 4801 1 = true := by decide +kernel

theorem g7CertShard106_ok : checkG7Range 4780 22 = true := by
  have s20 : checkG7Range 4800 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4800 + 1 = 4801 from rfl, g7CertShard106_c20, g7CertShard106_c21]; rfl
  have s19 : checkG7Range 4799 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4799 + 1 = 4800 from rfl, g7CertShard106_c19, s20]; rfl
  have s18 : checkG7Range 4798 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4798 + 1 = 4799 from rfl, g7CertShard106_c18, s19]; rfl
  have s17 : checkG7Range 4797 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4797 + 1 = 4798 from rfl, g7CertShard106_c17, s18]; rfl
  have s16 : checkG7Range 4796 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4796 + 1 = 4797 from rfl, g7CertShard106_c16, s17]; rfl
  have s15 : checkG7Range 4795 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4795 + 1 = 4796 from rfl, g7CertShard106_c15, s16]; rfl
  have s14 : checkG7Range 4794 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4794 + 1 = 4795 from rfl, g7CertShard106_c14, s15]; rfl
  have s13 : checkG7Range 4793 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4793 + 1 = 4794 from rfl, g7CertShard106_c13, s14]; rfl
  have s12 : checkG7Range 4792 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4792 + 1 = 4793 from rfl, g7CertShard106_c12, s13]; rfl
  have s11 : checkG7Range 4791 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4791 + 1 = 4792 from rfl, g7CertShard106_c11, s12]; rfl
  have s10 : checkG7Range 4790 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4790 + 1 = 4791 from rfl, g7CertShard106_c10, s11]; rfl
  have s9 : checkG7Range 4789 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4789 + 1 = 4790 from rfl, g7CertShard106_c9, s10]; rfl
  have s8 : checkG7Range 4788 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4788 + 1 = 4789 from rfl, g7CertShard106_c8, s9]; rfl
  have s7 : checkG7Range 4787 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4787 + 1 = 4788 from rfl, g7CertShard106_c7, s8]; rfl
  have s6 : checkG7Range 4786 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4786 + 1 = 4787 from rfl, g7CertShard106_c6, s7]; rfl
  have s5 : checkG7Range 4785 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4785 + 1 = 4786 from rfl, g7CertShard106_c5, s6]; rfl
  have s4 : checkG7Range 4784 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4784 + 1 = 4785 from rfl, g7CertShard106_c4, s5]; rfl
  have s3 : checkG7Range 4783 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4783 + 1 = 4784 from rfl, g7CertShard106_c3, s4]; rfl
  have s2 : checkG7Range 4782 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4782 + 1 = 4783 from rfl, g7CertShard106_c2, s3]; rfl
  have s1 : checkG7Range 4781 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4781 + 1 = 4782 from rfl, g7CertShard106_c1, s2]; rfl
  rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4780 + 1 = 4781 from rfl, g7CertShard106_c0, s1]; rfl

end CubicGirth
