module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c0 : checkG7Range 4189 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c1 : checkG7Range 4190 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c2 : checkG7Range 4191 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c3 : checkG7Range 4192 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c4 : checkG7Range 4193 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c5 : checkG7Range 4194 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c6 : checkG7Range 4195 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c7 : checkG7Range 4196 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c8 : checkG7Range 4197 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c9 : checkG7Range 4198 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c10 : checkG7Range 4199 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c11 : checkG7Range 4200 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c12 : checkG7Range 4201 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c13 : checkG7Range 4202 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c14 : checkG7Range 4203 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c15 : checkG7Range 4204 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c16 : checkG7Range 4205 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c17 : checkG7Range 4206 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c18 : checkG7Range 4207 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c19 : checkG7Range 4208 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c20 : checkG7Range 4209 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c21 : checkG7Range 4210 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c22 : checkG7Range 4211 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c23 : checkG7Range 4212 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c24 : checkG7Range 4213 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c25 : checkG7Range 4214 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c26 : checkG7Range 4215 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c27 : checkG7Range 4216 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c28 : checkG7Range 4217 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c29 : checkG7Range 4218 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard085_c30 : checkG7Range 4219 1 = true := by decide +kernel

theorem g7CertShard085_ok : checkG7Range 4189 31 = true := by
  have s29 : checkG7Range 4218 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4218 + 1 = 4219 from rfl, g7CertShard085_c29, g7CertShard085_c30]; rfl
  have s28 : checkG7Range 4217 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4217 + 1 = 4218 from rfl, g7CertShard085_c28, s29]; rfl
  have s27 : checkG7Range 4216 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4216 + 1 = 4217 from rfl, g7CertShard085_c27, s28]; rfl
  have s26 : checkG7Range 4215 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4215 + 1 = 4216 from rfl, g7CertShard085_c26, s27]; rfl
  have s25 : checkG7Range 4214 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4214 + 1 = 4215 from rfl, g7CertShard085_c25, s26]; rfl
  have s24 : checkG7Range 4213 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4213 + 1 = 4214 from rfl, g7CertShard085_c24, s25]; rfl
  have s23 : checkG7Range 4212 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4212 + 1 = 4213 from rfl, g7CertShard085_c23, s24]; rfl
  have s22 : checkG7Range 4211 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4211 + 1 = 4212 from rfl, g7CertShard085_c22, s23]; rfl
  have s21 : checkG7Range 4210 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4210 + 1 = 4211 from rfl, g7CertShard085_c21, s22]; rfl
  have s20 : checkG7Range 4209 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4209 + 1 = 4210 from rfl, g7CertShard085_c20, s21]; rfl
  have s19 : checkG7Range 4208 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4208 + 1 = 4209 from rfl, g7CertShard085_c19, s20]; rfl
  have s18 : checkG7Range 4207 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4207 + 1 = 4208 from rfl, g7CertShard085_c18, s19]; rfl
  have s17 : checkG7Range 4206 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4206 + 1 = 4207 from rfl, g7CertShard085_c17, s18]; rfl
  have s16 : checkG7Range 4205 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4205 + 1 = 4206 from rfl, g7CertShard085_c16, s17]; rfl
  have s15 : checkG7Range 4204 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4204 + 1 = 4205 from rfl, g7CertShard085_c15, s16]; rfl
  have s14 : checkG7Range 4203 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4203 + 1 = 4204 from rfl, g7CertShard085_c14, s15]; rfl
  have s13 : checkG7Range 4202 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4202 + 1 = 4203 from rfl, g7CertShard085_c13, s14]; rfl
  have s12 : checkG7Range 4201 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4201 + 1 = 4202 from rfl, g7CertShard085_c12, s13]; rfl
  have s11 : checkG7Range 4200 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4200 + 1 = 4201 from rfl, g7CertShard085_c11, s12]; rfl
  have s10 : checkG7Range 4199 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4199 + 1 = 4200 from rfl, g7CertShard085_c10, s11]; rfl
  have s9 : checkG7Range 4198 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4198 + 1 = 4199 from rfl, g7CertShard085_c9, s10]; rfl
  have s8 : checkG7Range 4197 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4197 + 1 = 4198 from rfl, g7CertShard085_c8, s9]; rfl
  have s7 : checkG7Range 4196 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4196 + 1 = 4197 from rfl, g7CertShard085_c7, s8]; rfl
  have s6 : checkG7Range 4195 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4195 + 1 = 4196 from rfl, g7CertShard085_c6, s7]; rfl
  have s5 : checkG7Range 4194 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4194 + 1 = 4195 from rfl, g7CertShard085_c5, s6]; rfl
  have s4 : checkG7Range 4193 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4193 + 1 = 4194 from rfl, g7CertShard085_c4, s5]; rfl
  have s3 : checkG7Range 4192 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 4192 + 1 = 4193 from rfl, g7CertShard085_c3, s4]; rfl
  have s2 : checkG7Range 4191 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 4191 + 1 = 4192 from rfl, g7CertShard085_c2, s3]; rfl
  have s1 : checkG7Range 4190 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 4190 + 1 = 4191 from rfl, g7CertShard085_c1, s2]; rfl
  rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 4189 + 1 = 4190 from rfl, g7CertShard085_c0, s1]; rfl

end CubicGirth
