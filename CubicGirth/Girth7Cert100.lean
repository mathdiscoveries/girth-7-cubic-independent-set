module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c0 : checkG7Range 4632 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c1 : checkG7Range 4633 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c2 : checkG7Range 4634 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c3 : checkG7Range 4635 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c4 : checkG7Range 4636 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c5 : checkG7Range 4637 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c6 : checkG7Range 4638 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c7 : checkG7Range 4639 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c8 : checkG7Range 4640 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c9 : checkG7Range 4641 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c10 : checkG7Range 4642 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c11 : checkG7Range 4643 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c12 : checkG7Range 4644 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c13 : checkG7Range 4645 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c14 : checkG7Range 4646 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c15 : checkG7Range 4647 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c16 : checkG7Range 4648 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c17 : checkG7Range 4649 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c18 : checkG7Range 4650 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c19 : checkG7Range 4651 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c20 : checkG7Range 4652 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c21 : checkG7Range 4653 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c22 : checkG7Range 4654 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c23 : checkG7Range 4655 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c24 : checkG7Range 4656 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c25 : checkG7Range 4657 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c26 : checkG7Range 4658 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c27 : checkG7Range 4659 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c28 : checkG7Range 4660 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard100_c29 : checkG7Range 4661 1 = true := by decide +kernel

theorem g7CertShard100_ok : checkG7Range 4632 30 = true := by
  have s28 : checkG7Range 4660 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4660 + 1 = 4661 from rfl, g7CertShard100_c28, g7CertShard100_c29]; rfl
  have s27 : checkG7Range 4659 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4659 + 1 = 4660 from rfl, g7CertShard100_c27, s28]; rfl
  have s26 : checkG7Range 4658 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4658 + 1 = 4659 from rfl, g7CertShard100_c26, s27]; rfl
  have s25 : checkG7Range 4657 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4657 + 1 = 4658 from rfl, g7CertShard100_c25, s26]; rfl
  have s24 : checkG7Range 4656 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4656 + 1 = 4657 from rfl, g7CertShard100_c24, s25]; rfl
  have s23 : checkG7Range 4655 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4655 + 1 = 4656 from rfl, g7CertShard100_c23, s24]; rfl
  have s22 : checkG7Range 4654 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4654 + 1 = 4655 from rfl, g7CertShard100_c22, s23]; rfl
  have s21 : checkG7Range 4653 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4653 + 1 = 4654 from rfl, g7CertShard100_c21, s22]; rfl
  have s20 : checkG7Range 4652 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4652 + 1 = 4653 from rfl, g7CertShard100_c20, s21]; rfl
  have s19 : checkG7Range 4651 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4651 + 1 = 4652 from rfl, g7CertShard100_c19, s20]; rfl
  have s18 : checkG7Range 4650 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4650 + 1 = 4651 from rfl, g7CertShard100_c18, s19]; rfl
  have s17 : checkG7Range 4649 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4649 + 1 = 4650 from rfl, g7CertShard100_c17, s18]; rfl
  have s16 : checkG7Range 4648 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4648 + 1 = 4649 from rfl, g7CertShard100_c16, s17]; rfl
  have s15 : checkG7Range 4647 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4647 + 1 = 4648 from rfl, g7CertShard100_c15, s16]; rfl
  have s14 : checkG7Range 4646 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4646 + 1 = 4647 from rfl, g7CertShard100_c14, s15]; rfl
  have s13 : checkG7Range 4645 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4645 + 1 = 4646 from rfl, g7CertShard100_c13, s14]; rfl
  have s12 : checkG7Range 4644 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4644 + 1 = 4645 from rfl, g7CertShard100_c12, s13]; rfl
  have s11 : checkG7Range 4643 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4643 + 1 = 4644 from rfl, g7CertShard100_c11, s12]; rfl
  have s10 : checkG7Range 4642 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4642 + 1 = 4643 from rfl, g7CertShard100_c10, s11]; rfl
  have s9 : checkG7Range 4641 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4641 + 1 = 4642 from rfl, g7CertShard100_c9, s10]; rfl
  have s8 : checkG7Range 4640 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4640 + 1 = 4641 from rfl, g7CertShard100_c8, s9]; rfl
  have s7 : checkG7Range 4639 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4639 + 1 = 4640 from rfl, g7CertShard100_c7, s8]; rfl
  have s6 : checkG7Range 4638 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4638 + 1 = 4639 from rfl, g7CertShard100_c6, s7]; rfl
  have s5 : checkG7Range 4637 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4637 + 1 = 4638 from rfl, g7CertShard100_c5, s6]; rfl
  have s4 : checkG7Range 4636 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4636 + 1 = 4637 from rfl, g7CertShard100_c4, s5]; rfl
  have s3 : checkG7Range 4635 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4635 + 1 = 4636 from rfl, g7CertShard100_c3, s4]; rfl
  have s2 : checkG7Range 4634 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 4634 + 1 = 4635 from rfl, g7CertShard100_c2, s3]; rfl
  have s1 : checkG7Range 4633 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 4633 + 1 = 4634 from rfl, g7CertShard100_c1, s2]; rfl
  rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 4632 + 1 = 4633 from rfl, g7CertShard100_c0, s1]; rfl

end CubicGirth
