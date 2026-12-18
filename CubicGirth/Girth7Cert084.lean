module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c0 : checkG7Range 4157 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c1 : checkG7Range 4158 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c2 : checkG7Range 4159 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c3 : checkG7Range 4160 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c4 : checkG7Range 4161 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c5 : checkG7Range 4162 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c6 : checkG7Range 4163 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c7 : checkG7Range 4164 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c8 : checkG7Range 4165 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c9 : checkG7Range 4166 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c10 : checkG7Range 4167 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c11 : checkG7Range 4168 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c12 : checkG7Range 4169 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c13 : checkG7Range 4170 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c14 : checkG7Range 4171 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c15 : checkG7Range 4172 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c16 : checkG7Range 4173 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c17 : checkG7Range 4174 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c18 : checkG7Range 4175 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c19 : checkG7Range 4176 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c20 : checkG7Range 4177 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c21 : checkG7Range 4178 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c22 : checkG7Range 4179 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c23 : checkG7Range 4180 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c24 : checkG7Range 4181 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c25 : checkG7Range 4182 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c26 : checkG7Range 4183 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c27 : checkG7Range 4184 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c28 : checkG7Range 4185 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c29 : checkG7Range 4186 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c30 : checkG7Range 4187 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard084_c31 : checkG7Range 4188 1 = true := by decide +kernel

theorem g7CertShard084_ok : checkG7Range 4157 32 = true := by
  have s30 : checkG7Range 4187 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 4187 + 1 = 4188 from rfl, g7CertShard084_c30, g7CertShard084_c31]; rfl
  have s29 : checkG7Range 4186 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 4186 + 1 = 4187 from rfl, g7CertShard084_c29, s30]; rfl
  have s28 : checkG7Range 4185 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 4185 + 1 = 4186 from rfl, g7CertShard084_c28, s29]; rfl
  have s27 : checkG7Range 4184 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 4184 + 1 = 4185 from rfl, g7CertShard084_c27, s28]; rfl
  have s26 : checkG7Range 4183 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 4183 + 1 = 4184 from rfl, g7CertShard084_c26, s27]; rfl
  have s25 : checkG7Range 4182 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 4182 + 1 = 4183 from rfl, g7CertShard084_c25, s26]; rfl
  have s24 : checkG7Range 4181 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 4181 + 1 = 4182 from rfl, g7CertShard084_c24, s25]; rfl
  have s23 : checkG7Range 4180 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 4180 + 1 = 4181 from rfl, g7CertShard084_c23, s24]; rfl
  have s22 : checkG7Range 4179 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 4179 + 1 = 4180 from rfl, g7CertShard084_c22, s23]; rfl
  have s21 : checkG7Range 4178 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 4178 + 1 = 4179 from rfl, g7CertShard084_c21, s22]; rfl
  have s20 : checkG7Range 4177 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 4177 + 1 = 4178 from rfl, g7CertShard084_c20, s21]; rfl
  have s19 : checkG7Range 4176 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 4176 + 1 = 4177 from rfl, g7CertShard084_c19, s20]; rfl
  have s18 : checkG7Range 4175 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 4175 + 1 = 4176 from rfl, g7CertShard084_c18, s19]; rfl
  have s17 : checkG7Range 4174 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 4174 + 1 = 4175 from rfl, g7CertShard084_c17, s18]; rfl
  have s16 : checkG7Range 4173 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 4173 + 1 = 4174 from rfl, g7CertShard084_c16, s17]; rfl
  have s15 : checkG7Range 4172 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 4172 + 1 = 4173 from rfl, g7CertShard084_c15, s16]; rfl
  have s14 : checkG7Range 4171 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 4171 + 1 = 4172 from rfl, g7CertShard084_c14, s15]; rfl
  have s13 : checkG7Range 4170 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 4170 + 1 = 4171 from rfl, g7CertShard084_c13, s14]; rfl
  have s12 : checkG7Range 4169 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 4169 + 1 = 4170 from rfl, g7CertShard084_c12, s13]; rfl
  have s11 : checkG7Range 4168 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 4168 + 1 = 4169 from rfl, g7CertShard084_c11, s12]; rfl
  have s10 : checkG7Range 4167 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 4167 + 1 = 4168 from rfl, g7CertShard084_c10, s11]; rfl
  have s9 : checkG7Range 4166 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 4166 + 1 = 4167 from rfl, g7CertShard084_c9, s10]; rfl
  have s8 : checkG7Range 4165 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 4165 + 1 = 4166 from rfl, g7CertShard084_c8, s9]; rfl
  have s7 : checkG7Range 4164 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 4164 + 1 = 4165 from rfl, g7CertShard084_c7, s8]; rfl
  have s6 : checkG7Range 4163 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 4163 + 1 = 4164 from rfl, g7CertShard084_c6, s7]; rfl
  have s5 : checkG7Range 4162 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 4162 + 1 = 4163 from rfl, g7CertShard084_c5, s6]; rfl
  have s4 : checkG7Range 4161 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 4161 + 1 = 4162 from rfl, g7CertShard084_c4, s5]; rfl
  have s3 : checkG7Range 4160 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 4160 + 1 = 4161 from rfl, g7CertShard084_c3, s4]; rfl
  have s2 : checkG7Range 4159 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 4159 + 1 = 4160 from rfl, g7CertShard084_c2, s3]; rfl
  have s1 : checkG7Range 4158 31 = true := by rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 4158 + 1 = 4159 from rfl, g7CertShard084_c1, s2]; rfl
  rw [show (32 : ℕ) = 1 + 31 from rfl, checkG7Range_add, show 4157 + 1 = 4158 from rfl, g7CertShard084_c0, s1]; rfl

end CubicGirth
