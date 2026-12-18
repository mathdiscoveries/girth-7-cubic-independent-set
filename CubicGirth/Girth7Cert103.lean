module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c0 : checkG7Range 4712 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c1 : checkG7Range 4713 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c2 : checkG7Range 4714 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c3 : checkG7Range 4715 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c4 : checkG7Range 4716 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c5 : checkG7Range 4717 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c6 : checkG7Range 4718 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c7 : checkG7Range 4719 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c8 : checkG7Range 4720 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c9 : checkG7Range 4721 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c10 : checkG7Range 4722 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c11 : checkG7Range 4723 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c12 : checkG7Range 4724 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c13 : checkG7Range 4725 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c14 : checkG7Range 4726 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c15 : checkG7Range 4727 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c16 : checkG7Range 4728 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c17 : checkG7Range 4729 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c18 : checkG7Range 4730 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c19 : checkG7Range 4731 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c20 : checkG7Range 4732 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c21 : checkG7Range 4733 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c22 : checkG7Range 4734 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard103_c23 : checkG7Range 4735 1 = true := by decide +kernel

theorem g7CertShard103_ok : checkG7Range 4712 24 = true := by
  have s22 : checkG7Range 4734 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4734 + 1 = 4735 from rfl, g7CertShard103_c22, g7CertShard103_c23]; rfl
  have s21 : checkG7Range 4733 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4733 + 1 = 4734 from rfl, g7CertShard103_c21, s22]; rfl
  have s20 : checkG7Range 4732 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4732 + 1 = 4733 from rfl, g7CertShard103_c20, s21]; rfl
  have s19 : checkG7Range 4731 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4731 + 1 = 4732 from rfl, g7CertShard103_c19, s20]; rfl
  have s18 : checkG7Range 4730 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4730 + 1 = 4731 from rfl, g7CertShard103_c18, s19]; rfl
  have s17 : checkG7Range 4729 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4729 + 1 = 4730 from rfl, g7CertShard103_c17, s18]; rfl
  have s16 : checkG7Range 4728 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4728 + 1 = 4729 from rfl, g7CertShard103_c16, s17]; rfl
  have s15 : checkG7Range 4727 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4727 + 1 = 4728 from rfl, g7CertShard103_c15, s16]; rfl
  have s14 : checkG7Range 4726 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4726 + 1 = 4727 from rfl, g7CertShard103_c14, s15]; rfl
  have s13 : checkG7Range 4725 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4725 + 1 = 4726 from rfl, g7CertShard103_c13, s14]; rfl
  have s12 : checkG7Range 4724 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4724 + 1 = 4725 from rfl, g7CertShard103_c12, s13]; rfl
  have s11 : checkG7Range 4723 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4723 + 1 = 4724 from rfl, g7CertShard103_c11, s12]; rfl
  have s10 : checkG7Range 4722 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4722 + 1 = 4723 from rfl, g7CertShard103_c10, s11]; rfl
  have s9 : checkG7Range 4721 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4721 + 1 = 4722 from rfl, g7CertShard103_c9, s10]; rfl
  have s8 : checkG7Range 4720 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4720 + 1 = 4721 from rfl, g7CertShard103_c8, s9]; rfl
  have s7 : checkG7Range 4719 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4719 + 1 = 4720 from rfl, g7CertShard103_c7, s8]; rfl
  have s6 : checkG7Range 4718 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4718 + 1 = 4719 from rfl, g7CertShard103_c6, s7]; rfl
  have s5 : checkG7Range 4717 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4717 + 1 = 4718 from rfl, g7CertShard103_c5, s6]; rfl
  have s4 : checkG7Range 4716 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4716 + 1 = 4717 from rfl, g7CertShard103_c4, s5]; rfl
  have s3 : checkG7Range 4715 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4715 + 1 = 4716 from rfl, g7CertShard103_c3, s4]; rfl
  have s2 : checkG7Range 4714 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4714 + 1 = 4715 from rfl, g7CertShard103_c2, s3]; rfl
  have s1 : checkG7Range 4713 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4713 + 1 = 4714 from rfl, g7CertShard103_c1, s2]; rfl
  rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4712 + 1 = 4713 from rfl, g7CertShard103_c0, s1]; rfl

end CubicGirth
