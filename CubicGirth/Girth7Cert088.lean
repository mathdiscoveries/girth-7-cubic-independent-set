module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c0 : checkG7Range 4288 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c1 : checkG7Range 4289 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c2 : checkG7Range 4290 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c3 : checkG7Range 4291 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c4 : checkG7Range 4292 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c5 : checkG7Range 4293 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c6 : checkG7Range 4294 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c7 : checkG7Range 4295 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c8 : checkG7Range 4296 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c9 : checkG7Range 4297 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c10 : checkG7Range 4298 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c11 : checkG7Range 4299 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c12 : checkG7Range 4300 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c13 : checkG7Range 4301 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c14 : checkG7Range 4302 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c15 : checkG7Range 4303 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c16 : checkG7Range 4304 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c17 : checkG7Range 4305 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c18 : checkG7Range 4306 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c19 : checkG7Range 4307 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c20 : checkG7Range 4308 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c21 : checkG7Range 4309 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c22 : checkG7Range 4310 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c23 : checkG7Range 4311 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c24 : checkG7Range 4312 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c25 : checkG7Range 4313 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c26 : checkG7Range 4314 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c27 : checkG7Range 4315 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c28 : checkG7Range 4316 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c29 : checkG7Range 4317 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c30 : checkG7Range 4318 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c31 : checkG7Range 4319 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c32 : checkG7Range 4320 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c33 : checkG7Range 4321 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c34 : checkG7Range 4322 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c35 : checkG7Range 4323 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard088_c36 : checkG7Range 4324 1 = true := by decide +kernel

theorem g7CertShard088_ok : checkG7Range 4288 37 = true := by
  have s35 : checkG7Range 4323 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4323 + 1 = 4324 from rfl, g7CertShard088_c35, g7CertShard088_c36]; rfl
  have s34 : checkG7Range 4322 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4322 + 1 = 4323 from rfl, g7CertShard088_c34, s35]; rfl
  have s33 : checkG7Range 4321 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4321 + 1 = 4322 from rfl, g7CertShard088_c33, s34]; rfl
  have s32 : checkG7Range 4320 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4320 + 1 = 4321 from rfl, g7CertShard088_c32, s33]; rfl
  have s31 : checkG7Range 4319 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4319 + 1 = 4320 from rfl, g7CertShard088_c31, s32]; rfl
  have s30 : checkG7Range 4318 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4318 + 1 = 4319 from rfl, g7CertShard088_c30, s31]; rfl
  have s29 : checkG7Range 4317 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4317 + 1 = 4318 from rfl, g7CertShard088_c29, s30]; rfl
  have s28 : checkG7Range 4316 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4316 + 1 = 4317 from rfl, g7CertShard088_c28, s29]; rfl
  have s27 : checkG7Range 4315 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4315 + 1 = 4316 from rfl, g7CertShard088_c27, s28]; rfl
  have s26 : checkG7Range 4314 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4314 + 1 = 4315 from rfl, g7CertShard088_c26, s27]; rfl
  have s25 : checkG7Range 4313 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4313 + 1 = 4314 from rfl, g7CertShard088_c25, s26]; rfl
  have s24 : checkG7Range 4312 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4312 + 1 = 4313 from rfl, g7CertShard088_c24, s25]; rfl
  have s23 : checkG7Range 4311 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4311 + 1 = 4312 from rfl, g7CertShard088_c23, s24]; rfl
  have s22 : checkG7Range 4310 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4310 + 1 = 4311 from rfl, g7CertShard088_c22, s23]; rfl
  have s21 : checkG7Range 4309 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4309 + 1 = 4310 from rfl, g7CertShard088_c21, s22]; rfl
  have s20 : checkG7Range 4308 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4308 + 1 = 4309 from rfl, g7CertShard088_c20, s21]; rfl
  have s19 : checkG7Range 4307 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4307 + 1 = 4308 from rfl, g7CertShard088_c19, s20]; rfl
  have s18 : checkG7Range 4306 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4306 + 1 = 4307 from rfl, g7CertShard088_c18, s19]; rfl
  have s17 : checkG7Range 4305 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4305 + 1 = 4306 from rfl, g7CertShard088_c17, s18]; rfl
  have s16 : checkG7Range 4304 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4304 + 1 = 4305 from rfl, g7CertShard088_c16, s17]; rfl
  have s15 : checkG7Range 4303 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4303 + 1 = 4304 from rfl, g7CertShard088_c15, s16]; rfl
  have s14 : checkG7Range 4302 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4302 + 1 = 4303 from rfl, g7CertShard088_c14, s15]; rfl
  have s13 : checkG7Range 4301 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4301 + 1 = 4302 from rfl, g7CertShard088_c13, s14]; rfl
  have s12 : checkG7Range 4300 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4300 + 1 = 4301 from rfl, g7CertShard088_c12, s13]; rfl
  have s11 : checkG7Range 4299 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4299 + 1 = 4300 from rfl, g7CertShard088_c11, s12]; rfl
  have s10 : checkG7Range 4298 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4298 + 1 = 4299 from rfl, g7CertShard088_c10, s11]; rfl
  have s9 : checkG7Range 4297 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 4297 + 1 = 4298 from rfl, g7CertShard088_c9, s10]; rfl
  have s8 : checkG7Range 4296 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 4296 + 1 = 4297 from rfl, g7CertShard088_c8, s9]; rfl
  have s7 : checkG7Range 4295 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 4295 + 1 = 4296 from rfl, g7CertShard088_c7, s8]; rfl
  have s6 : checkG7Range 4294 31 = true := by rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 4294 + 1 = 4295 from rfl, g7CertShard088_c6, s7]; rfl
  have s5 : checkG7Range 4293 32 = true := by rw [show (32 : ℕ) = 1 + 31 from rfl, checkG7Range_add, show 4293 + 1 = 4294 from rfl, g7CertShard088_c5, s6]; rfl
  have s4 : checkG7Range 4292 33 = true := by rw [show (33 : ℕ) = 1 + 32 from rfl, checkG7Range_add, show 4292 + 1 = 4293 from rfl, g7CertShard088_c4, s5]; rfl
  have s3 : checkG7Range 4291 34 = true := by rw [show (34 : ℕ) = 1 + 33 from rfl, checkG7Range_add, show 4291 + 1 = 4292 from rfl, g7CertShard088_c3, s4]; rfl
  have s2 : checkG7Range 4290 35 = true := by rw [show (35 : ℕ) = 1 + 34 from rfl, checkG7Range_add, show 4290 + 1 = 4291 from rfl, g7CertShard088_c2, s3]; rfl
  have s1 : checkG7Range 4289 36 = true := by rw [show (36 : ℕ) = 1 + 35 from rfl, checkG7Range_add, show 4289 + 1 = 4290 from rfl, g7CertShard088_c1, s2]; rfl
  rw [show (37 : ℕ) = 1 + 36 from rfl, checkG7Range_add, show 4288 + 1 = 4289 from rfl, g7CertShard088_c0, s1]; rfl

end CubicGirth
