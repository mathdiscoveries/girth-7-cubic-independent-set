module

public import CubicGirth.Girth7Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c0 : checkG7Range 3112 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c1 : checkG7Range 3113 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c2 : checkG7Range 3114 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c3 : checkG7Range 3115 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c4 : checkG7Range 3116 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c5 : checkG7Range 3117 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c6 : checkG7Range 3118 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c7 : checkG7Range 3119 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c8 : checkG7Range 3120 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c9 : checkG7Range 3121 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c10 : checkG7Range 3122 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c11 : checkG7Range 3123 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c12 : checkG7Range 3124 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c13 : checkG7Range 3125 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c14 : checkG7Range 3126 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c15 : checkG7Range 3127 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c16 : checkG7Range 3128 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c17 : checkG7Range 3129 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c18 : checkG7Range 3130 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c19 : checkG7Range 3131 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c20 : checkG7Range 3132 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c21 : checkG7Range 3133 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c22 : checkG7Range 3134 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c23 : checkG7Range 3135 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c24 : checkG7Range 3136 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c25 : checkG7Range 3137 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c26 : checkG7Range 3138 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c27 : checkG7Range 3139 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c28 : checkG7Range 3140 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c29 : checkG7Range 3141 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c30 : checkG7Range 3142 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c31 : checkG7Range 3143 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c32 : checkG7Range 3144 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c33 : checkG7Range 3145 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c34 : checkG7Range 3146 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c35 : checkG7Range 3147 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c36 : checkG7Range 3148 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c37 : checkG7Range 3149 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem g7CertShard056_c38 : checkG7Range 3150 1 = true := by decide +kernel

theorem g7CertShard056_ok : checkG7Range 3112 39 = true := by
  have s37 : checkG7Range 3149 2 = true := by rw [show (2 : ℕ) = 1 + 1 from rfl, checkG7Range_add, show 3149 + 1 = 3150 from rfl, g7CertShard056_c37, g7CertShard056_c38]; rfl
  have s36 : checkG7Range 3148 3 = true := by rw [show (3 : ℕ) = 1 + 2 from rfl, checkG7Range_add, show 3148 + 1 = 3149 from rfl, g7CertShard056_c36, s37]; rfl
  have s35 : checkG7Range 3147 4 = true := by rw [show (4 : ℕ) = 1 + 3 from rfl, checkG7Range_add, show 3147 + 1 = 3148 from rfl, g7CertShard056_c35, s36]; rfl
  have s34 : checkG7Range 3146 5 = true := by rw [show (5 : ℕ) = 1 + 4 from rfl, checkG7Range_add, show 3146 + 1 = 3147 from rfl, g7CertShard056_c34, s35]; rfl
  have s33 : checkG7Range 3145 6 = true := by rw [show (6 : ℕ) = 1 + 5 from rfl, checkG7Range_add, show 3145 + 1 = 3146 from rfl, g7CertShard056_c33, s34]; rfl
  have s32 : checkG7Range 3144 7 = true := by rw [show (7 : ℕ) = 1 + 6 from rfl, checkG7Range_add, show 3144 + 1 = 3145 from rfl, g7CertShard056_c32, s33]; rfl
  have s31 : checkG7Range 3143 8 = true := by rw [show (8 : ℕ) = 1 + 7 from rfl, checkG7Range_add, show 3143 + 1 = 3144 from rfl, g7CertShard056_c31, s32]; rfl
  have s30 : checkG7Range 3142 9 = true := by rw [show (9 : ℕ) = 1 + 8 from rfl, checkG7Range_add, show 3142 + 1 = 3143 from rfl, g7CertShard056_c30, s31]; rfl
  have s29 : checkG7Range 3141 10 = true := by rw [show (10 : ℕ) = 1 + 9 from rfl, checkG7Range_add, show 3141 + 1 = 3142 from rfl, g7CertShard056_c29, s30]; rfl
  have s28 : checkG7Range 3140 11 = true := by rw [show (11 : ℕ) = 1 + 10 from rfl, checkG7Range_add, show 3140 + 1 = 3141 from rfl, g7CertShard056_c28, s29]; rfl
  have s27 : checkG7Range 3139 12 = true := by rw [show (12 : ℕ) = 1 + 11 from rfl, checkG7Range_add, show 3139 + 1 = 3140 from rfl, g7CertShard056_c27, s28]; rfl
  have s26 : checkG7Range 3138 13 = true := by rw [show (13 : ℕ) = 1 + 12 from rfl, checkG7Range_add, show 3138 + 1 = 3139 from rfl, g7CertShard056_c26, s27]; rfl
  have s25 : checkG7Range 3137 14 = true := by rw [show (14 : ℕ) = 1 + 13 from rfl, checkG7Range_add, show 3137 + 1 = 3138 from rfl, g7CertShard056_c25, s26]; rfl
  have s24 : checkG7Range 3136 15 = true := by rw [show (15 : ℕ) = 1 + 14 from rfl, checkG7Range_add, show 3136 + 1 = 3137 from rfl, g7CertShard056_c24, s25]; rfl
  have s23 : checkG7Range 3135 16 = true := by rw [show (16 : ℕ) = 1 + 15 from rfl, checkG7Range_add, show 3135 + 1 = 3136 from rfl, g7CertShard056_c23, s24]; rfl
  have s22 : checkG7Range 3134 17 = true := by rw [show (17 : ℕ) = 1 + 16 from rfl, checkG7Range_add, show 3134 + 1 = 3135 from rfl, g7CertShard056_c22, s23]; rfl
  have s21 : checkG7Range 3133 18 = true := by rw [show (18 : ℕ) = 1 + 17 from rfl, checkG7Range_add, show 3133 + 1 = 3134 from rfl, g7CertShard056_c21, s22]; rfl
  have s20 : checkG7Range 3132 19 = true := by rw [show (19 : ℕ) = 1 + 18 from rfl, checkG7Range_add, show 3132 + 1 = 3133 from rfl, g7CertShard056_c20, s21]; rfl
  have s19 : checkG7Range 3131 20 = true := by rw [show (20 : ℕ) = 1 + 19 from rfl, checkG7Range_add, show 3131 + 1 = 3132 from rfl, g7CertShard056_c19, s20]; rfl
  have s18 : checkG7Range 3130 21 = true := by rw [show (21 : ℕ) = 1 + 20 from rfl, checkG7Range_add, show 3130 + 1 = 3131 from rfl, g7CertShard056_c18, s19]; rfl
  have s17 : checkG7Range 3129 22 = true := by rw [show (22 : ℕ) = 1 + 21 from rfl, checkG7Range_add, show 3129 + 1 = 3130 from rfl, g7CertShard056_c17, s18]; rfl
  have s16 : checkG7Range 3128 23 = true := by rw [show (23 : ℕ) = 1 + 22 from rfl, checkG7Range_add, show 3128 + 1 = 3129 from rfl, g7CertShard056_c16, s17]; rfl
  have s15 : checkG7Range 3127 24 = true := by rw [show (24 : ℕ) = 1 + 23 from rfl, checkG7Range_add, show 3127 + 1 = 3128 from rfl, g7CertShard056_c15, s16]; rfl
  have s14 : checkG7Range 3126 25 = true := by rw [show (25 : ℕ) = 1 + 24 from rfl, checkG7Range_add, show 3126 + 1 = 3127 from rfl, g7CertShard056_c14, s15]; rfl
  have s13 : checkG7Range 3125 26 = true := by rw [show (26 : ℕ) = 1 + 25 from rfl, checkG7Range_add, show 3125 + 1 = 3126 from rfl, g7CertShard056_c13, s14]; rfl
  have s12 : checkG7Range 3124 27 = true := by rw [show (27 : ℕ) = 1 + 26 from rfl, checkG7Range_add, show 3124 + 1 = 3125 from rfl, g7CertShard056_c12, s13]; rfl
  have s11 : checkG7Range 3123 28 = true := by rw [show (28 : ℕ) = 1 + 27 from rfl, checkG7Range_add, show 3123 + 1 = 3124 from rfl, g7CertShard056_c11, s12]; rfl
  have s10 : checkG7Range 3122 29 = true := by rw [show (29 : ℕ) = 1 + 28 from rfl, checkG7Range_add, show 3122 + 1 = 3123 from rfl, g7CertShard056_c10, s11]; rfl
  have s9 : checkG7Range 3121 30 = true := by rw [show (30 : ℕ) = 1 + 29 from rfl, checkG7Range_add, show 3121 + 1 = 3122 from rfl, g7CertShard056_c9, s10]; rfl
  have s8 : checkG7Range 3120 31 = true := by rw [show (31 : ℕ) = 1 + 30 from rfl, checkG7Range_add, show 3120 + 1 = 3121 from rfl, g7CertShard056_c8, s9]; rfl
  have s7 : checkG7Range 3119 32 = true := by rw [show (32 : ℕ) = 1 + 31 from rfl, checkG7Range_add, show 3119 + 1 = 3120 from rfl, g7CertShard056_c7, s8]; rfl
  have s6 : checkG7Range 3118 33 = true := by rw [show (33 : ℕ) = 1 + 32 from rfl, checkG7Range_add, show 3118 + 1 = 3119 from rfl, g7CertShard056_c6, s7]; rfl
  have s5 : checkG7Range 3117 34 = true := by rw [show (34 : ℕ) = 1 + 33 from rfl, checkG7Range_add, show 3117 + 1 = 3118 from rfl, g7CertShard056_c5, s6]; rfl
  have s4 : checkG7Range 3116 35 = true := by rw [show (35 : ℕ) = 1 + 34 from rfl, checkG7Range_add, show 3116 + 1 = 3117 from rfl, g7CertShard056_c4, s5]; rfl
  have s3 : checkG7Range 3115 36 = true := by rw [show (36 : ℕ) = 1 + 35 from rfl, checkG7Range_add, show 3115 + 1 = 3116 from rfl, g7CertShard056_c3, s4]; rfl
  have s2 : checkG7Range 3114 37 = true := by rw [show (37 : ℕ) = 1 + 36 from rfl, checkG7Range_add, show 3114 + 1 = 3115 from rfl, g7CertShard056_c2, s3]; rfl
  have s1 : checkG7Range 3113 38 = true := by rw [show (38 : ℕ) = 1 + 37 from rfl, checkG7Range_add, show 3113 + 1 = 3114 from rfl, g7CertShard056_c1, s2]; rfl
  rw [show (39 : ℕ) = 1 + 38 from rfl, checkG7Range_add, show 3112 + 1 = 3113 from rfl, g7CertShard056_c0, s1]; rfl

end CubicGirth
