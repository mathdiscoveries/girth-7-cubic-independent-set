module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c0 : checkG7Range 4325 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c1 : checkG7Range 4326 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c2 : checkG7Range 4327 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c3 : checkG7Range 4328 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c4 : checkG7Range 4329 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c5 : checkG7Range 4330 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c6 : checkG7Range 4331 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c7 : checkG7Range 4332 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c8 : checkG7Range 4333 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c9 : checkG7Range 4334 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c10 : checkG7Range 4335 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c11 : checkG7Range 4336 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c12 : checkG7Range 4337 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c13 : checkG7Range 4338 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c14 : checkG7Range 4339 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c15 : checkG7Range 4340 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c16 : checkG7Range 4341 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c17 : checkG7Range 4342 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c18 : checkG7Range 4343 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c19 : checkG7Range 4344 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c20 : checkG7Range 4345 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c21 : checkG7Range 4346 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c22 : checkG7Range 4347 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c23 : checkG7Range 4348 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c24 : checkG7Range 4349 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c25 : checkG7Range 4350 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c26 : checkG7Range 4351 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard089_c27 : checkG7Range 4352 1 = true := by decide +kernel

theorem g7CertShard089_ok : checkG7Range 4325 28 = true := by
  have s26 : checkG7Range 4351 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4351 + 1 = 4352 from rfl, g7CertShard089_c26, g7CertShard089_c27]; rfl
  have s25 : checkG7Range 4350 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4350 + 1 = 4351 from rfl, g7CertShard089_c25, s26]; rfl
  have s24 : checkG7Range 4349 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4349 + 1 = 4350 from rfl, g7CertShard089_c24, s25]; rfl
  have s23 : checkG7Range 4348 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4348 + 1 = 4349 from rfl, g7CertShard089_c23, s24]; rfl
  have s22 : checkG7Range 4347 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4347 + 1 = 4348 from rfl, g7CertShard089_c22, s23]; rfl
  have s21 : checkG7Range 4346 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4346 + 1 = 4347 from rfl, g7CertShard089_c21, s22]; rfl
  have s20 : checkG7Range 4345 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4345 + 1 = 4346 from rfl, g7CertShard089_c20, s21]; rfl
  have s19 : checkG7Range 4344 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4344 + 1 = 4345 from rfl, g7CertShard089_c19, s20]; rfl
  have s18 : checkG7Range 4343 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4343 + 1 = 4344 from rfl, g7CertShard089_c18, s19]; rfl
  have s17 : checkG7Range 4342 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4342 + 1 = 4343 from rfl, g7CertShard089_c17, s18]; rfl
  have s16 : checkG7Range 4341 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4341 + 1 = 4342 from rfl, g7CertShard089_c16, s17]; rfl
  have s15 : checkG7Range 4340 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4340 + 1 = 4341 from rfl, g7CertShard089_c15, s16]; rfl
  have s14 : checkG7Range 4339 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4339 + 1 = 4340 from rfl, g7CertShard089_c14, s15]; rfl
  have s13 : checkG7Range 4338 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4338 + 1 = 4339 from rfl, g7CertShard089_c13, s14]; rfl
  have s12 : checkG7Range 4337 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4337 + 1 = 4338 from rfl, g7CertShard089_c12, s13]; rfl
  have s11 : checkG7Range 4336 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4336 + 1 = 4337 from rfl, g7CertShard089_c11, s12]; rfl
  have s10 : checkG7Range 4335 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4335 + 1 = 4336 from rfl, g7CertShard089_c10, s11]; rfl
  have s9 : checkG7Range 4334 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4334 + 1 = 4335 from rfl, g7CertShard089_c9, s10]; rfl
  have s8 : checkG7Range 4333 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4333 + 1 = 4334 from rfl, g7CertShard089_c8, s9]; rfl
  have s7 : checkG7Range 4332 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4332 + 1 = 4333 from rfl, g7CertShard089_c7, s8]; rfl
  have s6 : checkG7Range 4331 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4331 + 1 = 4332 from rfl, g7CertShard089_c6, s7]; rfl
  have s5 : checkG7Range 4330 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4330 + 1 = 4331 from rfl, g7CertShard089_c5, s6]; rfl
  have s4 : checkG7Range 4329 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4329 + 1 = 4330 from rfl, g7CertShard089_c4, s5]; rfl
  have s3 : checkG7Range 4328 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4328 + 1 = 4329 from rfl, g7CertShard089_c3, s4]; rfl
  have s2 : checkG7Range 4327 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4327 + 1 = 4328 from rfl, g7CertShard089_c2, s3]; rfl
  have s1 : checkG7Range 4326 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4326 + 1 = 4327 from rfl, g7CertShard089_c1, s2]; rfl
  rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 4325 + 1 = 4326 from rfl, g7CertShard089_c0, s1]; rfl

end CubicGirth
