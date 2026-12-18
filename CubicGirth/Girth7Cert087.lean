module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c0 : checkG7Range 4253 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c1 : checkG7Range 4254 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c2 : checkG7Range 4255 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c3 : checkG7Range 4256 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c4 : checkG7Range 4257 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c5 : checkG7Range 4258 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c6 : checkG7Range 4259 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c7 : checkG7Range 4260 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c8 : checkG7Range 4261 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c9 : checkG7Range 4262 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c10 : checkG7Range 4263 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c11 : checkG7Range 4264 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c12 : checkG7Range 4265 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c13 : checkG7Range 4266 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c14 : checkG7Range 4267 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c15 : checkG7Range 4268 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c16 : checkG7Range 4269 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c17 : checkG7Range 4270 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c18 : checkG7Range 4271 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c19 : checkG7Range 4272 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c20 : checkG7Range 4273 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c21 : checkG7Range 4274 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c22 : checkG7Range 4275 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c23 : checkG7Range 4276 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c24 : checkG7Range 4277 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c25 : checkG7Range 4278 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c26 : checkG7Range 4279 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c27 : checkG7Range 4280 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c28 : checkG7Range 4281 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c29 : checkG7Range 4282 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c30 : checkG7Range 4283 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c31 : checkG7Range 4284 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c32 : checkG7Range 4285 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c33 : checkG7Range 4286 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard087_c34 : checkG7Range 4287 1 = true := by decide +kernel

theorem g7CertShard087_ok : checkG7Range 4253 35 = true := by
  have s33 : checkG7Range 4286 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4286 + 1 = 4287 from rfl, g7CertShard087_c33, g7CertShard087_c34]; rfl
  have s32 : checkG7Range 4285 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4285 + 1 = 4286 from rfl, g7CertShard087_c32, s33]; rfl
  have s31 : checkG7Range 4284 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4284 + 1 = 4285 from rfl, g7CertShard087_c31, s32]; rfl
  have s30 : checkG7Range 4283 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4283 + 1 = 4284 from rfl, g7CertShard087_c30, s31]; rfl
  have s29 : checkG7Range 4282 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4282 + 1 = 4283 from rfl, g7CertShard087_c29, s30]; rfl
  have s28 : checkG7Range 4281 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4281 + 1 = 4282 from rfl, g7CertShard087_c28, s29]; rfl
  have s27 : checkG7Range 4280 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4280 + 1 = 4281 from rfl, g7CertShard087_c27, s28]; rfl
  have s26 : checkG7Range 4279 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4279 + 1 = 4280 from rfl, g7CertShard087_c26, s27]; rfl
  have s25 : checkG7Range 4278 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4278 + 1 = 4279 from rfl, g7CertShard087_c25, s26]; rfl
  have s24 : checkG7Range 4277 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4277 + 1 = 4278 from rfl, g7CertShard087_c24, s25]; rfl
  have s23 : checkG7Range 4276 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4276 + 1 = 4277 from rfl, g7CertShard087_c23, s24]; rfl
  have s22 : checkG7Range 4275 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4275 + 1 = 4276 from rfl, g7CertShard087_c22, s23]; rfl
  have s21 : checkG7Range 4274 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4274 + 1 = 4275 from rfl, g7CertShard087_c21, s22]; rfl
  have s20 : checkG7Range 4273 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4273 + 1 = 4274 from rfl, g7CertShard087_c20, s21]; rfl
  have s19 : checkG7Range 4272 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4272 + 1 = 4273 from rfl, g7CertShard087_c19, s20]; rfl
  have s18 : checkG7Range 4271 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4271 + 1 = 4272 from rfl, g7CertShard087_c18, s19]; rfl
  have s17 : checkG7Range 4270 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4270 + 1 = 4271 from rfl, g7CertShard087_c17, s18]; rfl
  have s16 : checkG7Range 4269 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4269 + 1 = 4270 from rfl, g7CertShard087_c16, s17]; rfl
  have s15 : checkG7Range 4268 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4268 + 1 = 4269 from rfl, g7CertShard087_c15, s16]; rfl
  have s14 : checkG7Range 4267 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4267 + 1 = 4268 from rfl, g7CertShard087_c14, s15]; rfl
  have s13 : checkG7Range 4266 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4266 + 1 = 4267 from rfl, g7CertShard087_c13, s14]; rfl
  have s12 : checkG7Range 4265 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4265 + 1 = 4266 from rfl, g7CertShard087_c12, s13]; rfl
  have s11 : checkG7Range 4264 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4264 + 1 = 4265 from rfl, g7CertShard087_c11, s12]; rfl
  have s10 : checkG7Range 4263 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4263 + 1 = 4264 from rfl, g7CertShard087_c10, s11]; rfl
  have s9 : checkG7Range 4262 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4262 + 1 = 4263 from rfl, g7CertShard087_c9, s10]; rfl
  have s8 : checkG7Range 4261 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4261 + 1 = 4262 from rfl, g7CertShard087_c8, s9]; rfl
  have s7 : checkG7Range 4260 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 4260 + 1 = 4261 from rfl, g7CertShard087_c7, s8]; rfl
  have s6 : checkG7Range 4259 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 4259 + 1 = 4260 from rfl, g7CertShard087_c6, s7]; rfl
  have s5 : checkG7Range 4258 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 4258 + 1 = 4259 from rfl, g7CertShard087_c5, s6]; rfl
  have s4 : checkG7Range 4257 31 = true := by rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 4257 + 1 = 4258 from rfl, g7CertShard087_c4, s5]; rfl
  have s3 : checkG7Range 4256 32 = true := by rw [show (32 : ℕ) = 1 + 31 from rfl, checkG7Range_add, show 4256 + 1 = 4257 from rfl, g7CertShard087_c3, s4]; rfl
  have s2 : checkG7Range 4255 33 = true := by rw [show (33 : ℕ) = 1 + 32 from rfl, checkG7Range_add, show 4255 + 1 = 4256 from rfl, g7CertShard087_c2, s3]; rfl
  have s1 : checkG7Range 4254 34 = true := by rw [show (34 : ℕ) = 1 + 33 from rfl, checkG7Range_add, show 4254 + 1 = 4255 from rfl, g7CertShard087_c1, s2]; rfl
  rw [show (35 : ℕ) = 1 + 34 from rfl, checkG7Range_add, show 4253 + 1 = 4254 from rfl, g7CertShard087_c0, s1]; rfl

end CubicGirth
