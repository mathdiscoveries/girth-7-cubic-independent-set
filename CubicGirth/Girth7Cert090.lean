module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c0 : checkG7Range 4353 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c1 : checkG7Range 4354 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c2 : checkG7Range 4355 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c3 : checkG7Range 4356 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c4 : checkG7Range 4357 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c5 : checkG7Range 4358 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c6 : checkG7Range 4359 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c7 : checkG7Range 4360 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c8 : checkG7Range 4361 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c9 : checkG7Range 4362 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c10 : checkG7Range 4363 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c11 : checkG7Range 4364 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c12 : checkG7Range 4365 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c13 : checkG7Range 4366 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c14 : checkG7Range 4367 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c15 : checkG7Range 4368 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c16 : checkG7Range 4369 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c17 : checkG7Range 4370 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c18 : checkG7Range 4371 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c19 : checkG7Range 4372 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c20 : checkG7Range 4373 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c21 : checkG7Range 4374 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c22 : checkG7Range 4375 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c23 : checkG7Range 4376 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c24 : checkG7Range 4377 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c25 : checkG7Range 4378 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c26 : checkG7Range 4379 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c27 : checkG7Range 4380 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c28 : checkG7Range 4381 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c29 : checkG7Range 4382 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard090_c30 : checkG7Range 4383 1 = true := by decide +kernel

theorem g7CertShard090_ok : checkG7Range 4353 31 = true := by
  have s29 : checkG7Range 4382 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4382 + 1 = 4383 from rfl, g7CertShard090_c29, g7CertShard090_c30]; rfl
  have s28 : checkG7Range 4381 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4381 + 1 = 4382 from rfl, g7CertShard090_c28, s29]; rfl
  have s27 : checkG7Range 4380 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4380 + 1 = 4381 from rfl, g7CertShard090_c27, s28]; rfl
  have s26 : checkG7Range 4379 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4379 + 1 = 4380 from rfl, g7CertShard090_c26, s27]; rfl
  have s25 : checkG7Range 4378 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4378 + 1 = 4379 from rfl, g7CertShard090_c25, s26]; rfl
  have s24 : checkG7Range 4377 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4377 + 1 = 4378 from rfl, g7CertShard090_c24, s25]; rfl
  have s23 : checkG7Range 4376 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4376 + 1 = 4377 from rfl, g7CertShard090_c23, s24]; rfl
  have s22 : checkG7Range 4375 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4375 + 1 = 4376 from rfl, g7CertShard090_c22, s23]; rfl
  have s21 : checkG7Range 4374 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4374 + 1 = 4375 from rfl, g7CertShard090_c21, s22]; rfl
  have s20 : checkG7Range 4373 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4373 + 1 = 4374 from rfl, g7CertShard090_c20, s21]; rfl
  have s19 : checkG7Range 4372 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4372 + 1 = 4373 from rfl, g7CertShard090_c19, s20]; rfl
  have s18 : checkG7Range 4371 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4371 + 1 = 4372 from rfl, g7CertShard090_c18, s19]; rfl
  have s17 : checkG7Range 4370 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4370 + 1 = 4371 from rfl, g7CertShard090_c17, s18]; rfl
  have s16 : checkG7Range 4369 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4369 + 1 = 4370 from rfl, g7CertShard090_c16, s17]; rfl
  have s15 : checkG7Range 4368 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4368 + 1 = 4369 from rfl, g7CertShard090_c15, s16]; rfl
  have s14 : checkG7Range 4367 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4367 + 1 = 4368 from rfl, g7CertShard090_c14, s15]; rfl
  have s13 : checkG7Range 4366 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4366 + 1 = 4367 from rfl, g7CertShard090_c13, s14]; rfl
  have s12 : checkG7Range 4365 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4365 + 1 = 4366 from rfl, g7CertShard090_c12, s13]; rfl
  have s11 : checkG7Range 4364 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4364 + 1 = 4365 from rfl, g7CertShard090_c11, s12]; rfl
  have s10 : checkG7Range 4363 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4363 + 1 = 4364 from rfl, g7CertShard090_c10, s11]; rfl
  have s9 : checkG7Range 4362 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4362 + 1 = 4363 from rfl, g7CertShard090_c9, s10]; rfl
  have s8 : checkG7Range 4361 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4361 + 1 = 4362 from rfl, g7CertShard090_c8, s9]; rfl
  have s7 : checkG7Range 4360 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4360 + 1 = 4361 from rfl, g7CertShard090_c7, s8]; rfl
  have s6 : checkG7Range 4359 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4359 + 1 = 4360 from rfl, g7CertShard090_c6, s7]; rfl
  have s5 : checkG7Range 4358 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4358 + 1 = 4359 from rfl, g7CertShard090_c5, s6]; rfl
  have s4 : checkG7Range 4357 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4357 + 1 = 4358 from rfl, g7CertShard090_c4, s5]; rfl
  have s3 : checkG7Range 4356 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 4356 + 1 = 4357 from rfl, g7CertShard090_c3, s4]; rfl
  have s2 : checkG7Range 4355 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 4355 + 1 = 4356 from rfl, g7CertShard090_c2, s3]; rfl
  have s1 : checkG7Range 4354 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 4354 + 1 = 4355 from rfl, g7CertShard090_c1, s2]; rfl
  rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 4353 + 1 = 4354 from rfl, g7CertShard090_c0, s1]; rfl

end CubicGirth
