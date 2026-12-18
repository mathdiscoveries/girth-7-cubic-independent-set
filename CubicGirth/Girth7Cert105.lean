module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c0 : checkG7Range 4756 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c1 : checkG7Range 4757 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c2 : checkG7Range 4758 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c3 : checkG7Range 4759 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c4 : checkG7Range 4760 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c5 : checkG7Range 4761 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c6 : checkG7Range 4762 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c7 : checkG7Range 4763 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c8 : checkG7Range 4764 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c9 : checkG7Range 4765 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c10 : checkG7Range 4766 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c11 : checkG7Range 4767 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c12 : checkG7Range 4768 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c13 : checkG7Range 4769 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c14 : checkG7Range 4770 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c15 : checkG7Range 4771 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c16 : checkG7Range 4772 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c17 : checkG7Range 4773 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c18 : checkG7Range 4774 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c19 : checkG7Range 4775 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c20 : checkG7Range 4776 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c21 : checkG7Range 4777 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c22 : checkG7Range 4778 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard105_c23 : checkG7Range 4779 1 = true := by decide +kernel

theorem g7CertShard105_ok : checkG7Range 4756 24 = true := by
  have s22 : checkG7Range 4778 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4778 + 1 = 4779 from rfl, g7CertShard105_c22, g7CertShard105_c23]; rfl
  have s21 : checkG7Range 4777 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4777 + 1 = 4778 from rfl, g7CertShard105_c21, s22]; rfl
  have s20 : checkG7Range 4776 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4776 + 1 = 4777 from rfl, g7CertShard105_c20, s21]; rfl
  have s19 : checkG7Range 4775 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4775 + 1 = 4776 from rfl, g7CertShard105_c19, s20]; rfl
  have s18 : checkG7Range 4774 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4774 + 1 = 4775 from rfl, g7CertShard105_c18, s19]; rfl
  have s17 : checkG7Range 4773 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4773 + 1 = 4774 from rfl, g7CertShard105_c17, s18]; rfl
  have s16 : checkG7Range 4772 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4772 + 1 = 4773 from rfl, g7CertShard105_c16, s17]; rfl
  have s15 : checkG7Range 4771 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4771 + 1 = 4772 from rfl, g7CertShard105_c15, s16]; rfl
  have s14 : checkG7Range 4770 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4770 + 1 = 4771 from rfl, g7CertShard105_c14, s15]; rfl
  have s13 : checkG7Range 4769 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4769 + 1 = 4770 from rfl, g7CertShard105_c13, s14]; rfl
  have s12 : checkG7Range 4768 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4768 + 1 = 4769 from rfl, g7CertShard105_c12, s13]; rfl
  have s11 : checkG7Range 4767 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4767 + 1 = 4768 from rfl, g7CertShard105_c11, s12]; rfl
  have s10 : checkG7Range 4766 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4766 + 1 = 4767 from rfl, g7CertShard105_c10, s11]; rfl
  have s9 : checkG7Range 4765 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4765 + 1 = 4766 from rfl, g7CertShard105_c9, s10]; rfl
  have s8 : checkG7Range 4764 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4764 + 1 = 4765 from rfl, g7CertShard105_c8, s9]; rfl
  have s7 : checkG7Range 4763 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4763 + 1 = 4764 from rfl, g7CertShard105_c7, s8]; rfl
  have s6 : checkG7Range 4762 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4762 + 1 = 4763 from rfl, g7CertShard105_c6, s7]; rfl
  have s5 : checkG7Range 4761 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4761 + 1 = 4762 from rfl, g7CertShard105_c5, s6]; rfl
  have s4 : checkG7Range 4760 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4760 + 1 = 4761 from rfl, g7CertShard105_c4, s5]; rfl
  have s3 : checkG7Range 4759 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4759 + 1 = 4760 from rfl, g7CertShard105_c3, s4]; rfl
  have s2 : checkG7Range 4758 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4758 + 1 = 4759 from rfl, g7CertShard105_c2, s3]; rfl
  have s1 : checkG7Range 4757 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4757 + 1 = 4758 from rfl, g7CertShard105_c1, s2]; rfl
  rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4756 + 1 = 4757 from rfl, g7CertShard105_c0, s1]; rfl

end CubicGirth
