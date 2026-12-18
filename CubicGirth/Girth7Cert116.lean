module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c0 : checkG7Range 4996 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c1 : checkG7Range 4997 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c2 : checkG7Range 4998 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c3 : checkG7Range 4999 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c4 : checkG7Range 5000 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c5 : checkG7Range 5001 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c6 : checkG7Range 5002 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c7 : checkG7Range 5003 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c8 : checkG7Range 5004 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c9 : checkG7Range 5005 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c10 : checkG7Range 5006 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c11 : checkG7Range 5007 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c12 : checkG7Range 5008 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c13 : checkG7Range 5009 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c14 : checkG7Range 5010 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c15 : checkG7Range 5011 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c16 : checkG7Range 5012 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c17 : checkG7Range 5013 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c18 : checkG7Range 5014 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c19 : checkG7Range 5015 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c20 : checkG7Range 5016 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c21 : checkG7Range 5017 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard116_c22 : checkG7Range 5018 1 = true := by decide +kernel

theorem g7CertShard116_ok : checkG7Range 4996 23 = true := by
  have s21 : checkG7Range 5017 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 5017 + 1 = 5018 from rfl, g7CertShard116_c21, g7CertShard116_c22]; rfl
  have s20 : checkG7Range 5016 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 5016 + 1 = 5017 from rfl, g7CertShard116_c20, s21]; rfl
  have s19 : checkG7Range 5015 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 5015 + 1 = 5016 from rfl, g7CertShard116_c19, s20]; rfl
  have s18 : checkG7Range 5014 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 5014 + 1 = 5015 from rfl, g7CertShard116_c18, s19]; rfl
  have s17 : checkG7Range 5013 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 5013 + 1 = 5014 from rfl, g7CertShard116_c17, s18]; rfl
  have s16 : checkG7Range 5012 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 5012 + 1 = 5013 from rfl, g7CertShard116_c16, s17]; rfl
  have s15 : checkG7Range 5011 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 5011 + 1 = 5012 from rfl, g7CertShard116_c15, s16]; rfl
  have s14 : checkG7Range 5010 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 5010 + 1 = 5011 from rfl, g7CertShard116_c14, s15]; rfl
  have s13 : checkG7Range 5009 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 5009 + 1 = 5010 from rfl, g7CertShard116_c13, s14]; rfl
  have s12 : checkG7Range 5008 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 5008 + 1 = 5009 from rfl, g7CertShard116_c12, s13]; rfl
  have s11 : checkG7Range 5007 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 5007 + 1 = 5008 from rfl, g7CertShard116_c11, s12]; rfl
  have s10 : checkG7Range 5006 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 5006 + 1 = 5007 from rfl, g7CertShard116_c10, s11]; rfl
  have s9 : checkG7Range 5005 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 5005 + 1 = 5006 from rfl, g7CertShard116_c9, s10]; rfl
  have s8 : checkG7Range 5004 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 5004 + 1 = 5005 from rfl, g7CertShard116_c8, s9]; rfl
  have s7 : checkG7Range 5003 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 5003 + 1 = 5004 from rfl, g7CertShard116_c7, s8]; rfl
  have s6 : checkG7Range 5002 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 5002 + 1 = 5003 from rfl, g7CertShard116_c6, s7]; rfl
  have s5 : checkG7Range 5001 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 5001 + 1 = 5002 from rfl, g7CertShard116_c5, s6]; rfl
  have s4 : checkG7Range 5000 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 5000 + 1 = 5001 from rfl, g7CertShard116_c4, s5]; rfl
  have s3 : checkG7Range 4999 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4999 + 1 = 5000 from rfl, g7CertShard116_c3, s4]; rfl
  have s2 : checkG7Range 4998 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4998 + 1 = 4999 from rfl, g7CertShard116_c2, s3]; rfl
  have s1 : checkG7Range 4997 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4997 + 1 = 4998 from rfl, g7CertShard116_c1, s2]; rfl
  rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4996 + 1 = 4997 from rfl, g7CertShard116_c0, s1]; rfl

end CubicGirth
