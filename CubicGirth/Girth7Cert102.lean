module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c0 : checkG7Range 4687 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c1 : checkG7Range 4688 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c2 : checkG7Range 4689 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c3 : checkG7Range 4690 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c4 : checkG7Range 4691 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c5 : checkG7Range 4692 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c6 : checkG7Range 4693 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c7 : checkG7Range 4694 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c8 : checkG7Range 4695 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c9 : checkG7Range 4696 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c10 : checkG7Range 4697 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c11 : checkG7Range 4698 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c12 : checkG7Range 4699 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c13 : checkG7Range 4700 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c14 : checkG7Range 4701 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c15 : checkG7Range 4702 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c16 : checkG7Range 4703 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c17 : checkG7Range 4704 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c18 : checkG7Range 4705 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c19 : checkG7Range 4706 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c20 : checkG7Range 4707 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c21 : checkG7Range 4708 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c22 : checkG7Range 4709 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c23 : checkG7Range 4710 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard102_c24 : checkG7Range 4711 1 = true := by decide +kernel

theorem g7CertShard102_ok : checkG7Range 4687 25 = true := by
  have s23 : checkG7Range 4710 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4710 + 1 = 4711 from rfl, g7CertShard102_c23, g7CertShard102_c24]; rfl
  have s22 : checkG7Range 4709 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4709 + 1 = 4710 from rfl, g7CertShard102_c22, s23]; rfl
  have s21 : checkG7Range 4708 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4708 + 1 = 4709 from rfl, g7CertShard102_c21, s22]; rfl
  have s20 : checkG7Range 4707 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4707 + 1 = 4708 from rfl, g7CertShard102_c20, s21]; rfl
  have s19 : checkG7Range 4706 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4706 + 1 = 4707 from rfl, g7CertShard102_c19, s20]; rfl
  have s18 : checkG7Range 4705 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4705 + 1 = 4706 from rfl, g7CertShard102_c18, s19]; rfl
  have s17 : checkG7Range 4704 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4704 + 1 = 4705 from rfl, g7CertShard102_c17, s18]; rfl
  have s16 : checkG7Range 4703 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4703 + 1 = 4704 from rfl, g7CertShard102_c16, s17]; rfl
  have s15 : checkG7Range 4702 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4702 + 1 = 4703 from rfl, g7CertShard102_c15, s16]; rfl
  have s14 : checkG7Range 4701 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4701 + 1 = 4702 from rfl, g7CertShard102_c14, s15]; rfl
  have s13 : checkG7Range 4700 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4700 + 1 = 4701 from rfl, g7CertShard102_c13, s14]; rfl
  have s12 : checkG7Range 4699 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4699 + 1 = 4700 from rfl, g7CertShard102_c12, s13]; rfl
  have s11 : checkG7Range 4698 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4698 + 1 = 4699 from rfl, g7CertShard102_c11, s12]; rfl
  have s10 : checkG7Range 4697 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4697 + 1 = 4698 from rfl, g7CertShard102_c10, s11]; rfl
  have s9 : checkG7Range 4696 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4696 + 1 = 4697 from rfl, g7CertShard102_c9, s10]; rfl
  have s8 : checkG7Range 4695 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4695 + 1 = 4696 from rfl, g7CertShard102_c8, s9]; rfl
  have s7 : checkG7Range 4694 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4694 + 1 = 4695 from rfl, g7CertShard102_c7, s8]; rfl
  have s6 : checkG7Range 4693 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4693 + 1 = 4694 from rfl, g7CertShard102_c6, s7]; rfl
  have s5 : checkG7Range 4692 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4692 + 1 = 4693 from rfl, g7CertShard102_c5, s6]; rfl
  have s4 : checkG7Range 4691 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4691 + 1 = 4692 from rfl, g7CertShard102_c4, s5]; rfl
  have s3 : checkG7Range 4690 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4690 + 1 = 4691 from rfl, g7CertShard102_c3, s4]; rfl
  have s2 : checkG7Range 4689 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4689 + 1 = 4690 from rfl, g7CertShard102_c2, s3]; rfl
  have s1 : checkG7Range 4688 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4688 + 1 = 4689 from rfl, g7CertShard102_c1, s2]; rfl
  rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4687 + 1 = 4688 from rfl, g7CertShard102_c0, s1]; rfl

end CubicGirth
