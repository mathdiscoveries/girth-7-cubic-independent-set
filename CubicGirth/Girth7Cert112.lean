module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c0 : checkG7Range 4919 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c1 : checkG7Range 4920 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c2 : checkG7Range 4921 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c3 : checkG7Range 4922 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c4 : checkG7Range 4923 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c5 : checkG7Range 4924 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c6 : checkG7Range 4925 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c7 : checkG7Range 4926 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c8 : checkG7Range 4927 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c9 : checkG7Range 4928 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c10 : checkG7Range 4929 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c11 : checkG7Range 4930 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c12 : checkG7Range 4931 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c13 : checkG7Range 4932 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c14 : checkG7Range 4933 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c15 : checkG7Range 4934 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c16 : checkG7Range 4935 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c17 : checkG7Range 4936 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c18 : checkG7Range 4937 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard112_c19 : checkG7Range 4938 1 = true := by decide +kernel

theorem g7CertShard112_ok : checkG7Range 4919 20 = true := by
  have s18 : checkG7Range 4937 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4937 + 1 = 4938 from rfl, g7CertShard112_c18, g7CertShard112_c19]; rfl
  have s17 : checkG7Range 4936 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4936 + 1 = 4937 from rfl, g7CertShard112_c17, s18]; rfl
  have s16 : checkG7Range 4935 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4935 + 1 = 4936 from rfl, g7CertShard112_c16, s17]; rfl
  have s15 : checkG7Range 4934 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4934 + 1 = 4935 from rfl, g7CertShard112_c15, s16]; rfl
  have s14 : checkG7Range 4933 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4933 + 1 = 4934 from rfl, g7CertShard112_c14, s15]; rfl
  have s13 : checkG7Range 4932 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4932 + 1 = 4933 from rfl, g7CertShard112_c13, s14]; rfl
  have s12 : checkG7Range 4931 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4931 + 1 = 4932 from rfl, g7CertShard112_c12, s13]; rfl
  have s11 : checkG7Range 4930 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4930 + 1 = 4931 from rfl, g7CertShard112_c11, s12]; rfl
  have s10 : checkG7Range 4929 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4929 + 1 = 4930 from rfl, g7CertShard112_c10, s11]; rfl
  have s9 : checkG7Range 4928 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4928 + 1 = 4929 from rfl, g7CertShard112_c9, s10]; rfl
  have s8 : checkG7Range 4927 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4927 + 1 = 4928 from rfl, g7CertShard112_c8, s9]; rfl
  have s7 : checkG7Range 4926 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4926 + 1 = 4927 from rfl, g7CertShard112_c7, s8]; rfl
  have s6 : checkG7Range 4925 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4925 + 1 = 4926 from rfl, g7CertShard112_c6, s7]; rfl
  have s5 : checkG7Range 4924 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4924 + 1 = 4925 from rfl, g7CertShard112_c5, s6]; rfl
  have s4 : checkG7Range 4923 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4923 + 1 = 4924 from rfl, g7CertShard112_c4, s5]; rfl
  have s3 : checkG7Range 4922 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4922 + 1 = 4923 from rfl, g7CertShard112_c3, s4]; rfl
  have s2 : checkG7Range 4921 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4921 + 1 = 4922 from rfl, g7CertShard112_c2, s3]; rfl
  have s1 : checkG7Range 4920 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4920 + 1 = 4921 from rfl, g7CertShard112_c1, s2]; rfl
  rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4919 + 1 = 4920 from rfl, g7CertShard112_c0, s1]; rfl

end CubicGirth
