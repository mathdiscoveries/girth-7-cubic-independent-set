module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c0 : checkG7Range 4575 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c1 : checkG7Range 4576 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c2 : checkG7Range 4577 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c3 : checkG7Range 4578 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c4 : checkG7Range 4579 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c5 : checkG7Range 4580 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c6 : checkG7Range 4581 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c7 : checkG7Range 4582 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c8 : checkG7Range 4583 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c9 : checkG7Range 4584 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c10 : checkG7Range 4585 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c11 : checkG7Range 4586 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c12 : checkG7Range 4587 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c13 : checkG7Range 4588 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c14 : checkG7Range 4589 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c15 : checkG7Range 4590 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c16 : checkG7Range 4591 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c17 : checkG7Range 4592 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c18 : checkG7Range 4593 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c19 : checkG7Range 4594 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c20 : checkG7Range 4595 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c21 : checkG7Range 4596 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c22 : checkG7Range 4597 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c23 : checkG7Range 4598 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c24 : checkG7Range 4599 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard098_c25 : checkG7Range 4600 1 = true := by decide +kernel

theorem g7CertShard098_ok : checkG7Range 4575 26 = true := by
  have s24 : checkG7Range 4599 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4599 + 1 = 4600 from rfl, g7CertShard098_c24, g7CertShard098_c25]; rfl
  have s23 : checkG7Range 4598 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4598 + 1 = 4599 from rfl, g7CertShard098_c23, s24]; rfl
  have s22 : checkG7Range 4597 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4597 + 1 = 4598 from rfl, g7CertShard098_c22, s23]; rfl
  have s21 : checkG7Range 4596 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4596 + 1 = 4597 from rfl, g7CertShard098_c21, s22]; rfl
  have s20 : checkG7Range 4595 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4595 + 1 = 4596 from rfl, g7CertShard098_c20, s21]; rfl
  have s19 : checkG7Range 4594 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4594 + 1 = 4595 from rfl, g7CertShard098_c19, s20]; rfl
  have s18 : checkG7Range 4593 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4593 + 1 = 4594 from rfl, g7CertShard098_c18, s19]; rfl
  have s17 : checkG7Range 4592 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4592 + 1 = 4593 from rfl, g7CertShard098_c17, s18]; rfl
  have s16 : checkG7Range 4591 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4591 + 1 = 4592 from rfl, g7CertShard098_c16, s17]; rfl
  have s15 : checkG7Range 4590 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4590 + 1 = 4591 from rfl, g7CertShard098_c15, s16]; rfl
  have s14 : checkG7Range 4589 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4589 + 1 = 4590 from rfl, g7CertShard098_c14, s15]; rfl
  have s13 : checkG7Range 4588 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4588 + 1 = 4589 from rfl, g7CertShard098_c13, s14]; rfl
  have s12 : checkG7Range 4587 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4587 + 1 = 4588 from rfl, g7CertShard098_c12, s13]; rfl
  have s11 : checkG7Range 4586 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4586 + 1 = 4587 from rfl, g7CertShard098_c11, s12]; rfl
  have s10 : checkG7Range 4585 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4585 + 1 = 4586 from rfl, g7CertShard098_c10, s11]; rfl
  have s9 : checkG7Range 4584 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4584 + 1 = 4585 from rfl, g7CertShard098_c9, s10]; rfl
  have s8 : checkG7Range 4583 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4583 + 1 = 4584 from rfl, g7CertShard098_c8, s9]; rfl
  have s7 : checkG7Range 4582 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4582 + 1 = 4583 from rfl, g7CertShard098_c7, s8]; rfl
  have s6 : checkG7Range 4581 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4581 + 1 = 4582 from rfl, g7CertShard098_c6, s7]; rfl
  have s5 : checkG7Range 4580 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4580 + 1 = 4581 from rfl, g7CertShard098_c5, s6]; rfl
  have s4 : checkG7Range 4579 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4579 + 1 = 4580 from rfl, g7CertShard098_c4, s5]; rfl
  have s3 : checkG7Range 4578 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4578 + 1 = 4579 from rfl, g7CertShard098_c3, s4]; rfl
  have s2 : checkG7Range 4577 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4577 + 1 = 4578 from rfl, g7CertShard098_c2, s3]; rfl
  have s1 : checkG7Range 4576 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4576 + 1 = 4577 from rfl, g7CertShard098_c1, s2]; rfl
  rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4575 + 1 = 4576 from rfl, g7CertShard098_c0, s1]; rfl

end CubicGirth
