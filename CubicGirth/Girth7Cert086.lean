module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c0 : checkG7Range 4220 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c1 : checkG7Range 4221 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c2 : checkG7Range 4222 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c3 : checkG7Range 4223 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c4 : checkG7Range 4224 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c5 : checkG7Range 4225 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c6 : checkG7Range 4226 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c7 : checkG7Range 4227 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c8 : checkG7Range 4228 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c9 : checkG7Range 4229 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c10 : checkG7Range 4230 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c11 : checkG7Range 4231 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c12 : checkG7Range 4232 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c13 : checkG7Range 4233 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c14 : checkG7Range 4234 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c15 : checkG7Range 4235 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c16 : checkG7Range 4236 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c17 : checkG7Range 4237 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c18 : checkG7Range 4238 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c19 : checkG7Range 4239 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c20 : checkG7Range 4240 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c21 : checkG7Range 4241 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c22 : checkG7Range 4242 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c23 : checkG7Range 4243 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c24 : checkG7Range 4244 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c25 : checkG7Range 4245 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c26 : checkG7Range 4246 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c27 : checkG7Range 4247 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c28 : checkG7Range 4248 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c29 : checkG7Range 4249 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c30 : checkG7Range 4250 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c31 : checkG7Range 4251 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard086_c32 : checkG7Range 4252 1 = true := by decide +kernel

theorem g7CertShard086_ok : checkG7Range 4220 33 = true := by
  have s31 : checkG7Range 4251 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4251 + 1 = 4252 from rfl, g7CertShard086_c31, g7CertShard086_c32]; rfl
  have s30 : checkG7Range 4250 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4250 + 1 = 4251 from rfl, g7CertShard086_c30, s31]; rfl
  have s29 : checkG7Range 4249 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4249 + 1 = 4250 from rfl, g7CertShard086_c29, s30]; rfl
  have s28 : checkG7Range 4248 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4248 + 1 = 4249 from rfl, g7CertShard086_c28, s29]; rfl
  have s27 : checkG7Range 4247 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4247 + 1 = 4248 from rfl, g7CertShard086_c27, s28]; rfl
  have s26 : checkG7Range 4246 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4246 + 1 = 4247 from rfl, g7CertShard086_c26, s27]; rfl
  have s25 : checkG7Range 4245 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4245 + 1 = 4246 from rfl, g7CertShard086_c25, s26]; rfl
  have s24 : checkG7Range 4244 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4244 + 1 = 4245 from rfl, g7CertShard086_c24, s25]; rfl
  have s23 : checkG7Range 4243 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4243 + 1 = 4244 from rfl, g7CertShard086_c23, s24]; rfl
  have s22 : checkG7Range 4242 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4242 + 1 = 4243 from rfl, g7CertShard086_c22, s23]; rfl
  have s21 : checkG7Range 4241 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4241 + 1 = 4242 from rfl, g7CertShard086_c21, s22]; rfl
  have s20 : checkG7Range 4240 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4240 + 1 = 4241 from rfl, g7CertShard086_c20, s21]; rfl
  have s19 : checkG7Range 4239 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4239 + 1 = 4240 from rfl, g7CertShard086_c19, s20]; rfl
  have s18 : checkG7Range 4238 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4238 + 1 = 4239 from rfl, g7CertShard086_c18, s19]; rfl
  have s17 : checkG7Range 4237 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4237 + 1 = 4238 from rfl, g7CertShard086_c17, s18]; rfl
  have s16 : checkG7Range 4236 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4236 + 1 = 4237 from rfl, g7CertShard086_c16, s17]; rfl
  have s15 : checkG7Range 4235 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4235 + 1 = 4236 from rfl, g7CertShard086_c15, s16]; rfl
  have s14 : checkG7Range 4234 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4234 + 1 = 4235 from rfl, g7CertShard086_c14, s15]; rfl
  have s13 : checkG7Range 4233 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4233 + 1 = 4234 from rfl, g7CertShard086_c13, s14]; rfl
  have s12 : checkG7Range 4232 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4232 + 1 = 4233 from rfl, g7CertShard086_c12, s13]; rfl
  have s11 : checkG7Range 4231 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4231 + 1 = 4232 from rfl, g7CertShard086_c11, s12]; rfl
  have s10 : checkG7Range 4230 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4230 + 1 = 4231 from rfl, g7CertShard086_c10, s11]; rfl
  have s9 : checkG7Range 4229 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4229 + 1 = 4230 from rfl, g7CertShard086_c9, s10]; rfl
  have s8 : checkG7Range 4228 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4228 + 1 = 4229 from rfl, g7CertShard086_c8, s9]; rfl
  have s7 : checkG7Range 4227 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4227 + 1 = 4228 from rfl, g7CertShard086_c7, s8]; rfl
  have s6 : checkG7Range 4226 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4226 + 1 = 4227 from rfl, g7CertShard086_c6, s7]; rfl
  have s5 : checkG7Range 4225 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 4225 + 1 = 4226 from rfl, g7CertShard086_c5, s6]; rfl
  have s4 : checkG7Range 4224 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 4224 + 1 = 4225 from rfl, g7CertShard086_c4, s5]; rfl
  have s3 : checkG7Range 4223 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 4223 + 1 = 4224 from rfl, g7CertShard086_c3, s4]; rfl
  have s2 : checkG7Range 4222 31 = true := by rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 4222 + 1 = 4223 from rfl, g7CertShard086_c2, s3]; rfl
  have s1 : checkG7Range 4221 32 = true := by rw [show (32 : ℕ) = 1 + 31 from rfl, checkG7Range_add, show 4221 + 1 = 4222 from rfl, g7CertShard086_c1, s2]; rfl
  rw [show (33 : ℕ) = 1 + 32 from rfl, checkG7Range_add, show 4220 + 1 = 4221 from rfl, g7CertShard086_c0, s1]; rfl

end CubicGirth
