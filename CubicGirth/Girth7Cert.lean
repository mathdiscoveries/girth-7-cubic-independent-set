module

public import CubicGirth.Girth7Active
public import CubicGirth.Girth7Canon
public import CubicGirth.Girth8Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

open Finset

/-! ## Exact 13-interval zero-bisection Bernstein certificate for girth `≥ 7`

Covers all 5,195 tabulated `(F, E)` representatives on `[1/32, 1]` using degree-4 `u(t)` and degree-2 `ν_j(t)`
with `D = 10^10`, precomputed literal `20 × 20` homogeneous Bernstein matrices verified against
`bernsteinEntry`, and linear-pass `dotIntNatNonneg` evaluation (`0 native_decide`, `0 sorry`).
-/

def g7Certs : Array Deg4IntervalCert := #[
  { A := 1, B := 2, Q := 32, D := 10000000000, u := [327578, 9962018848, -38188249088, 144487677952, -335260155904], nu := #[[-39568422, 1713554656, -17267082240], [-6036017, 241673056, -2282222592], [-272453, 9340992, -39358464], [306423, -15243456, 225000448], [251226, -14427168, 245398528], [547838, -23496128, 254823424], [-380178, 14661088, -117045248], [69988, -4972192, 101020672], [176220, -10327680, 178812928], [30757, -1359616, 15009792], [7498, -1390112, 40603648], [115540, -6859104, 119719936], [18076, -1749824, 42525696], [107057, -6429632, 113890304], [46238, -2925344, 54200320]] },
  { A := 2, B := 3, Q := 32, D := 10000000000, u := [2643419, 9818569440, -34765992960, 107209031680, -179009748992], nu := #[[-16642385, 409712192, -2437764096], [-61275, -6415808, 141675520], [537188, -18767008, 207799296], [505002, -21125888, 268708864], [858115, -32734688, 384905216], [2118959, -55259392, 380209152], [91343, -4991392, 77361152], [221340, -11197984, 160757760], [662280, -24881632, 289002496], [-288781, 6626912, -35088384], [99632, -5464992, 81665024], [465480, -17354496, 199217152], [82770, -4756320, 73288704], [407659, -15547936, 183768064], [176057, -7099360, 87901184]] },
  { A := 3, B := 4, Q := 32, D := 10000000000, u := [9070894, 9550870368, -30532930560, 77072367616, -97488207872], nu := #[[1871833, -38187264, 234648576], [23857593, -430367264, 2006898688], [3332868, -68537536, 429753344], [27940, -15170336, 258035712], [1678953, -49791296, 473924608], [4068683, -79391104, 417930240], [369727, -11645760, 117154816], [-319359, -3826688, 142193664], [1452879, -40570848, 367093760], [-652217, 10521952, -37569536], [-62101, -3841600, 82866176], [1131001, -30441696, 263482368], [270031, -9406176, 101324800], [746473, -22533024, 219950080], [313114, -10197152, 105336832]] },
  { A := 2, B := 3, Q := 16, D := 10000000000, u := [23156695, 9130832192, -25810592256, 53348163584, -52552335360], nu := #[[5346734, -75375744, 321233920], [23441413, -289766752, 1013450496], [1011272, -29410112, 264227584], [2331599, -52521824, 411524352], [2620813, -64092672, 528597248], [-2516802, 22615840, 10186240], [832160, -18897824, 145928960], [1575677, -34908368, 271185408], [1796860, -45468336, 384222208], [609329, -9796224, 44596480], [1055506, -21807456, 156475648], [1271861, -32234160, 268429056], [453869, -12553104, 114557696], [1075014, -27573840, 239461888], [515311, -13462224, 118627584]] },
  { A := 3, B := 4, Q := 16, D := 10000000000, u := [57507237, 8394635792, -19861358080, 31861960704, -23289987072], nu := #[[77285982, -740345168, 1847902720], [191547988, -1792104320, 4337501952], [936690, -29235360, 265952256], [7275009, -97534000, 513403904], [2071981, -58746704, 515687680], [-30731540, 278043440, -563491840], [1617071, -25967520, 161767424], [5886284, -74460864, 361321472], [-321532, -25571440, 337757696], [-1679902, 11971968, -7435520], [5353718, -61616256, 248407296], [-1907426, -2865840, 201022208], [-1247383, 3644912, 76033024], [1511595, -31318192, 247289600], [736398, -15193248, 121754624]] },
  { A := 4, B := 5, Q := 16, D := 10000000000, u := [101285597, 7685995296, -15573444608, 20367118336, -11772362752], nu := #[[225347141, -1680577808, 3217487104], [182310218, -1312262912, 2526622976], [-655140, -17967072, 246294016], [13802925, -131067776, 542286080], [-1287126, -32234512, 463332096], [-52672195, 372108800, -583437056], [268863, -14364304, 136447488], [11585807, -104170112, 388162048], [-6480170, 16920432, 266533632], [2352279, -23274944, 69670656], [8748567, -76105968, 251367168], [-9309881, 44824704, 129046784], [-4570447, 25323312, 42646528], [2241372, -33256640, 243219712], [843563, -13578384, 113470976]] },
  { A := 5, B := 6, Q := 16, D := 10000000000, u := [161728209, 6934163264, -12080930304, 13196656640, -6292570112], nu := #[[202310012, -1215309488, 1914455552], [-41647384, 227792704, -132393728], [6224884, -57316608, 301766912], [5449118, -59505984, 396387840], [-7325703, 6288976, 401838592], [-21406372, 121898048, -94919168], [7040108, -53385216, 191932928], [3961999, -41154864, 262565120], [-10234638, 33786192, 251866624], [5858796, -41680448, 92398080], [3773689, -35001040, 169431296], [-11290591, 45615728, 148244736], [-6810850, 34216048, 37720320], [1001331, -19013376, 209676288], [-3654930, 17385488, 60004864]] },
  { A := 6, B := 7, Q := 16, D := 10000000000, u := [225191406, 6286548368, -9608439040, 9015394304, -3653304320], nu := #[[954439165, -4797511888, 6121912320], [-8087349, 23612976, 177163008], [-1319395, -8924704, 225527808], [-11711362, 39609776, 252953600], [-16357297, 54624928, 337105920], [-4355094, 18582112, 61342464], [2423106, -21796224, 139827968], [-8361780, 29476992, 161044736], [-12402210, 42189328, 245308160], [3435841, -25383168, 65804032], [-3929036, 9137120, 105969664], [-8254755, 23883648, 185410816], [-3800966, 15470112, 66757120], [-10372139, 45899040, 116781056], [-8907824, 45785680, 21507328]] },
  { A := 7, B := 8, Q := 16, D := 10000000000, u := [287085314, 5744332864, -7831686656, 6436564992, -2255945728], nu := #[[-42999099, 186915856, -110287104], [-764079, -8558208, 212664832], [-5372816, 14725632, 192319488], [-21498262, 84624064, 201130496], [-27739700, 106843936, 277174016], [-2880716, 12807584, 66833408], [-62568, -6264208, 117041408], [-15014193, 59387088, 127429376], [-20009032, 77016000, 205432576], [3256827, -22969824, 61122048], [-8099121, 27623856, 85508864], [-12898882, 45056032, 161288704], [-5010666, 21684496, 58846720], [-18787932, 84488224, 72485888], [-15236312, 74500560, -11082240]] },
  { A := 4, B := 5, Q := 8, D := 10000000000, u := [533375208, 3984028992, -3121185408, 847109120, 223285248], nu := #[[-26918670, 100885608, -1643648], [-4284808, 11763664, 186641600], [-13764221, 53425248, 148372032], [-35328134, 138162576, 149298432], [-47655721, 184978304, 200494272], [-8225773, 36170000, 41570624], [-4443330, 15051552, 91839168], [-24359855, 94656288, 94215104], [-34915720, 135783456, 147461248], [1376222, -14073784, 50821568], [-13826857, 48754896, 66091392], [-24184525, 89839896, 116809408], [-8723008, 37312776, 42389760], [-32624018, 138002104, 20664512], [-27584525, 121968584, -56800064]] },
  { A := 5, B := 6, Q := 8, D := 10000000000, u := [776670540, 2731272880, -827553152, -850805760, 605040640], nu := #[[175627150, -535320528, 498595520], [-24104654, 77914344, 131501504], [-28213547, 105923504, 100971840], [-53876814, 197345856, 102000192], [-79366852, 287160384, 118052608], [-15635455, 61354656, 20250304], [-12462789, 44960752, 64242240], [-36788288, 133308176, 64173760], [-60484270, 218396360, 80636160], [-2085211, -1862576, 40074240], [-22519005, 75509248, 45520704], [-45110339, 157843776, 61493056], [-15011720, 58954552, 23748672], [-54086075, 205998472, -33254784], [-46581002, 182075528, -104414016]] },
  { A := 6, B := 7, Q := 8, D := 10000000000, u := [1056229952, 1586098976, 777383808, -1669760512, 674672640], nu := #[[160148977, -416318360, 362510144], [-26590613, 83021824, 129310720], [-42039391, 146914312, 70723776], [-75317678, 254208968, 64250816], [-113557104, 378892096, 56457920], [-19165009, 72586096, 11536192], [-20396475, 68800680, 46443840], [-51814568, 172466736, 38663104], [-87354079, 290838384, 31763584], [-6904669, 11577616, 30691264], [-32946988, 102531584, 28022144], [-68532597, 221577568, 18094976], [-20844571, 75980840, 11351296], [-78610775, 270168864, -75238528], [-69405174, 242471688, -144421568]] },
  { A := 7, B := 8, Q := 8, D := 10000000000, u := [1318403134, 755184072, 1572417088, -1794230272, 571559936], nu := #[[123355316, -272148736, 242858368], [-30274353, 91074856, 124995712], [-56624315, 182753288, 48735808], [-92521971, 293340152, 41983104], [-147895222, 457812824, 11075072], [-28715651, 95597344, -2306624], [-29326986, 90788344, 32927360], [-64294553, 200420256, 23013760], [-117469484, 360266208, -8283072], [-12369897, 24174352, 23427136], [-43314340, 126000680, 14728000], [-97019978, 287429104, -19990656], [-30088287, 98004864, -1784256], [-97293167, 311990616, -98634624], [-91293813, 292128744, -172613184]] }
]

/-- `g7Certs` shares the exact same 13 interval endpoints `[A/Q, B/Q]` as `g8Certs`,
so `bernMats13` and `bernMats13_ok` from `Girth8Cert` apply verbatim without duplication. -/
theorem g7Certs_endpoints_eq :
    ∀ iv : Fin 13,
      (g7Certs[iv.val]!).A = (g8Certs[iv.val]!).A ∧
      (g7Certs[iv.val]!).B = (g8Certs[iv.val]!).B ∧
      (g7Certs[iv.val]!).Q = (g8Certs[iv.val]!).Q := by
  decide

/-- Exact integer slack polynomial `D * (u(t) Z - Zv - ∑ nu_j(t) D_j)` for a `Row17`. -/
def rowSlackPoly (cert : Deg4IntervalCert) (row : Row17) : List ℤ :=
  let step (acc : List ℤ) (j : ℕ) (p : List ℤ) : List ℤ :=
    if p.isEmpty then acc else polySub acc (polyMul (cert.nu.getD j []) p)
  let acc := polySub (polyMul cert.u row.pZ) (polyScale cert.D row.pZv)
  let acc := step acc 0  row.pD.d0
  let acc := step acc 1  row.pD.d1
  let acc := step acc 2  row.pD.d2
  let acc := step acc 3  row.pD.d3
  let acc := step acc 4  row.pD.d4
  let acc := step acc 5  row.pD.d5
  let acc := step acc 6  row.pD.d6
  let acc := step acc 7  row.pD.d7
  let acc := step acc 8  row.pD.d8
  let acc := step acc 9  row.pD.d9
  let acc := step acc 10 row.pD.d10
  let acc := step acc 11 row.pD.d11
  let acc := step acc 12 row.pD.d12
  let acc := step acc 13 row.pD.d13
  step acc 14 row.pD.d14

theorem polyEvalInt_rowSlackPoly (cert : Deg4IntervalCert) (row : Row17) (t : ℝ)
    (hD : (0 : ℝ) < (cert.D : ℝ)) :
    polyEvalInt (rowSlackPoly cert row) t =
      (cert.D : ℝ) * rowEvalReal row t (polyEvalInt cert.u t / (cert.D : ℝ))
        (fun j => polyEvalInt (cert.nu.getD j.val []) t / (cert.D : ℝ)) := by
  have hstep : ∀ (acc p : List ℤ) (j : ℕ),
      polyEvalInt (if p.isEmpty then acc else polySub acc (polyMul (cert.nu.getD j []) p)) t =
      polyEvalInt acc t - polyEvalInt (cert.nu.getD j []) t * polyEvalInt p t := by
    intro acc p j
    by_cases hp : p.isEmpty = true
    · rw [List.isEmpty_iff.mp hp]; simp only [List.isEmpty_nil, ↓reduceIte, polyEvalInt_nil]; ring
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, polyEvalInt_sub, polyEvalInt_mul]
  unfold rowSlackPoly rowEvalReal
  dsimp only
  repeat rw [hstep]
  rw [polyEvalInt_sub, polyEvalInt_mul, polyEvalInt_scale]
  have hDne : (cert.D : ℝ) ≠ 0 := ne_of_gt hD
  have hsum15 :
      ∑ j : Fin 15, (polyEvalInt (cert.nu.getD j.val []) t / (cert.D : ℝ)) *
        polyEvalInt (row.pD.get j) t =
      (polyEvalInt (cert.nu.getD 0  []) t * polyEvalInt row.pD.d0  t +
       polyEvalInt (cert.nu.getD 1  []) t * polyEvalInt row.pD.d1  t +
       polyEvalInt (cert.nu.getD 2  []) t * polyEvalInt row.pD.d2  t +
       polyEvalInt (cert.nu.getD 3  []) t * polyEvalInt row.pD.d3  t +
       polyEvalInt (cert.nu.getD 4  []) t * polyEvalInt row.pD.d4  t +
       polyEvalInt (cert.nu.getD 5  []) t * polyEvalInt row.pD.d5  t +
       polyEvalInt (cert.nu.getD 6  []) t * polyEvalInt row.pD.d6  t +
       polyEvalInt (cert.nu.getD 7  []) t * polyEvalInt row.pD.d7  t +
       polyEvalInt (cert.nu.getD 8  []) t * polyEvalInt row.pD.d8  t +
       polyEvalInt (cert.nu.getD 9  []) t * polyEvalInt row.pD.d9  t +
       polyEvalInt (cert.nu.getD 10 []) t * polyEvalInt row.pD.d10 t +
       polyEvalInt (cert.nu.getD 11 []) t * polyEvalInt row.pD.d11 t +
       polyEvalInt (cert.nu.getD 12 []) t * polyEvalInt row.pD.d12 t +
       polyEvalInt (cert.nu.getD 13 []) t * polyEvalInt row.pD.d13 t +
       polyEvalInt (cert.nu.getD 14 []) t * polyEvalInt row.pD.d14 t) / (cert.D : ℝ) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, PolyVec15.get, Fin.val_zero,
      Fin.val_succ]
    field_simp [hDne]
    ring
  rw [hsum15]
  field_simp [hDne]
  ring

/-- Strict normalization of all 17 integer polynomials of a `Row17` before 13-interval checking. -/
def forceRow17 (r : Row17) (k : Row17 → Bool) : Bool :=
  forceIntList r.pZ fun pZ =>
  forceIntList r.pZv fun pZv =>
  forceIntList r.pD.d0 fun d0 => forceIntList r.pD.d1 fun d1 => forceIntList r.pD.d2 fun d2 =>
  forceIntList r.pD.d3 fun d3 => forceIntList r.pD.d4 fun d4 => forceIntList r.pD.d5 fun d5 =>
  forceIntList r.pD.d6 fun d6 => forceIntList r.pD.d7 fun d7 => forceIntList r.pD.d8 fun d8 =>
  forceIntList r.pD.d9 fun d9 => forceIntList r.pD.d10 fun d10 => forceIntList r.pD.d11 fun d11 =>
  forceIntList r.pD.d12 fun d12 => forceIntList r.pD.d13 fun d13 => forceIntList r.pD.d14 fun d14 =>
    k { pZ := pZ, pZv := pZv, pD := ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14⟩ }

theorem forceRow17_eq (r : Row17) (k : Row17 → Bool) :
    forceRow17 r k = k r := by
  rcases r with ⟨pZ, pZv, ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14⟩⟩
  unfold forceRow17
  simp only [forceIntList_eq]

/-- Check a single `Row17` against one interval `(cert, M)`. -/
def checkRowInterval (cert : Deg4IntervalCert) (M : List (List ℕ)) (row : Row17) : Bool :=
  let sp := rowSlackPoly cert row
  decide (sp.length ≤ 20) && forceIntList sp (fun spF => M.all fun Mi => dotIntNatNonneg spF Mi 0 0)

/-- Check a single `Row17` against all 13 intervals in `g7Certs` / `bernMats13`. -/
def checkRowAll13 (row : Row17) : Bool :=
  let rec go (iv : ℕ) : List (List (List ℕ)) → Bool
    | [] => true
    | M :: rest => checkRowInterval g7Certs[iv]! M row && go (iv + 1) rest
  go 0 bernMats13

/-- Compute `evalActiveRow F E` once for a canonical orbit and verify all 13 Bernstein intervals. -/
def checkOrbitG7 (Fmask Emask : ℕ) : Bool :=
  forceRow17 (evalActiveRow Fmask Emask) checkRowAll13

/-- Check `n` consecutive canonical orbits starting at `lo`. -/
def checkG7Range (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let (F, E) := canonTree.get lo
    checkOrbitG7 F E && checkG7Range (lo + 1) n

theorem checkG7Range_add (lo a b : ℕ) :
    checkG7Range lo (a + b) = (checkG7Range lo a && checkG7Range (lo + a) b) := by
  induction a generalizing lo with
  | zero => simp [checkG7Range]
  | succ k ih =>
    have h1 : k + 1 + b = (k + b) + 1 := by omega
    have h2 : lo + 1 + k = lo + (k + 1) := by omega
    rw [h1]
    simp only [checkG7Range, Bool.and_assoc]
    rw [ih (lo + 1), h2]

theorem checkG7Range_get (lo n : ℕ) (h : checkG7Range lo n = true) (r : ℕ)
    (hlo : lo ≤ r) (hhi : r < lo + n) :
    checkOrbitG7 (canonTree.get r).1 (canonTree.get r).2 = true := by
  induction n generalizing lo with
  | zero => omega
  | succ k ih =>
    unfold checkG7Range at h
    simp only [Bool.and_eq_true] at h
    by_cases heq : r = lo
    · subst heq; exact h.1
    · exact ih (lo + 1) h.2 (by omega) (by omega)

theorem checkRowAll13_get (row : Row17) (h : checkRowAll13 row = true) (iv : Fin 13) :
    checkRowInterval g7Certs[iv.val]! (bernMats13.getD iv.val []) row = true := by
  unfold checkRowAll13 at h
  have hgo : ∀ (start : ℕ) (ms : List (List (List ℕ))),
      checkRowAll13.go row start ms = true →
      ∀ j < ms.length, checkRowInterval g7Certs[start + j]! (ms.getD j []) row = true := by
    intro start ms
    induction ms generalizing start with
    | nil => intro _ j hj; simp at hj
    | cons M rest ih =>
      intro hms j hj
      change (checkRowInterval g7Certs[start]! M row &&
        checkRowAll13.go row (start + 1) rest) = true at hms
      simp only [Bool.and_eq_true] at hms
      cases j with
      | zero => simpa using hms.1
      | succ j' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
        have := ih (start + 1) hms.2 j' hj
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this
  have hlen : bernMats13.length = 13 := by decide
  have := hgo 0 bernMats13 h iv.val (by omega)
  simpa using this

/-- Soundness: if `checkOrbitG7 Fmask Emask = true`, then for every interval `iv : Fin 13` and
every real `t ∈ [A/Q, B/Q]`, `configSlackReal (FOfMask Fmask) (EOfMask Emask) t u_iv nu_iv ≥ 0`. -/
theorem configSlackReal_nonneg_of_checkOrbitG7 (Fmask Emask : ℕ)
    (hchk : checkOrbitG7 Fmask Emask = true) (iv : Fin 13)
    {t : ℝ}
    (hta : ((g7Certs[iv.val]!).A : ℝ) / ((g7Certs[iv.val]!).Q : ℝ) ≤ t)
    (htb : t ≤ ((g7Certs[iv.val]!).B : ℝ) / ((g7Certs[iv.val]!).Q : ℝ)) :
    0 ≤ configSlackReal (FOfMask Fmask) (EOfMask Emask) t
          (polyEvalInt (g7Certs[iv.val]!).u t / ((g7Certs[iv.val]!).D : ℝ))
          (fun j => polyEvalInt ((g7Certs[iv.val]!).nu.getD j.val []) t / ((g7Certs[iv.val]!).D : ℝ)) := by
  let cert := g7Certs[iv.val]!
  have hQ : 0 < cert.Q := by
    have : ∀ k : Fin 13, 0 < (g7Certs[k.val]!).Q := by decide
    exact this iv
  have hAB : cert.A ≤ cert.B := by
    have : ∀ k : Fin 13, (g7Certs[k.val]!).A ≤ (g7Certs[k.val]!).B := by decide
    exact this iv
  have hD : (0 : ℤ) < cert.D := by
    have : ∀ k : Fin 13, (0 : ℤ) < (g7Certs[k.val]!).D := by decide
    exact this iv
  have hDpos : (0 : ℝ) < (cert.D : ℝ) := Int.cast_pos.mpr hD
  unfold checkOrbitG7 at hchk
  rw [forceRow17_eq] at hchk
  have hci := checkRowAll13_get (evalActiveRow Fmask Emask) hchk iv
  unfold checkRowInterval at hci
  simp only [forceIntList_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hci
  rcases hci with ⟨hlen, hdots⟩
  have hbm := bernMats13_ok
  unfold checkBernMats13 at hbm
  rw [List.all_eq_true] at hbm
  have hbm_iv := hbm iv.val (List.mem_range.mpr iv.isLt)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hbm_iv
  rcases hbm_iv with ⟨hMlen, hMrows⟩
  let row := evalActiveRow Fmask Emask
  let sp := rowSlackPoly cert row
  have hsp_nn : 0 ≤ polyEvalInt sp t := by
    rw [polyEvalInt_eq_sum sp 19 hlen]
    refine poly_nonneg_of_bernstein_nonneg cert.A cert.B cert.Q 19 hQ hAB (polyAt sp) ?_ hta htb
    intro i hi
    have hi_lt : i < 20 := Finset.mem_range.mp hi
    have hrow_i := hMrows i (List.mem_range.mpr hi_lt)
    rcases hrow_i with ⟨hMilen, hMentries⟩
    have hmem_Mi : (bernMats13.getD iv.val []).getD i [] ∈ bernMats13.getD iv.val [] :=
      list_getD_mem_of_lt _ i [] (by omega)
    have hdot_nn := dotIntNatNonneg_spec sp _ hlen hMilen (hdots _ hmem_Mi)
    refine le_trans hdot_nn (le_of_eq ?_)
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_lt : m < 20 := Finset.mem_range.mp hm
    have hep := g7Certs_endpoints_eq iv
    dsimp only [cert]
    rw [hMentries m (List.mem_range.mpr hm_lt), bernsteinEntryFast_eq, ← hep.1, ← hep.2.1, ← hep.2.2]
  rw [← evalActiveRow_eq_configSlackReal]
  have hmul := polyEvalInt_rowSlackPoly cert row t hDpos
  exact nonneg_of_mul_nonneg_right (hmul.symm ▸ hsp_nn) hDpos

/-- Exact rational arithmetic closure for Theorem 2 (`girthSevenBound`):
`headUpperRat + ∑_{i < 13} g8IntervalUpperRat g7Certs[i] ≤ fhLowerRat + 8586237239455637230 / 10^24`. -/
theorem g7TotalUpper_le_target :
    headUpperRat +
      (g8IntervalUpperRat g7Certs[0]! + g8IntervalUpperRat g7Certs[1]! +
       g8IntervalUpperRat g7Certs[2]! + g8IntervalUpperRat g7Certs[3]! +
       g8IntervalUpperRat g7Certs[4]! + g8IntervalUpperRat g7Certs[5]! +
       g8IntervalUpperRat g7Certs[6]! + g8IntervalUpperRat g7Certs[7]! +
       g8IntervalUpperRat g7Certs[8]! + g8IntervalUpperRat g7Certs[9]! +
       g8IntervalUpperRat g7Certs[10]! + g8IntervalUpperRat g7Certs[11]! +
       g8IntervalUpperRat g7Certs[12]!) ≤
      fhLowerRat + (8586237239455637230 : ℚ) / (10 ^ 24 : ℚ) := by
  have hhead := headUpperRat_le
  have hfh := fhLowerRat_ge
  have h0  := g8IntervalUpperRat_le_of_qLe g7Certs[0]!  264689979683784448019880 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1  := g8IntervalUpperRat_le_of_qLe g7Certs[1]!  240971192087276844296795 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2  := g8IntervalUpperRat_le_of_qLe g7Certs[2]!  221654869751577091580919 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3  := g8IntervalUpperRat_le_of_qLe g7Certs[3]!  397467256258269472455947 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4  := g8IntervalUpperRat_le_of_qLe g7Certs[4]!  350057310371135736931177 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5  := g8IntervalUpperRat_le_of_qLe g7Certs[5]!  313759226144893203030297 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6  := g8IntervalUpperRat_le_of_qLe g7Certs[6]!  284942800759044730391186 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7  := g8IntervalUpperRat_le_of_qLe g7Certs[7]!  261435535242822801335558 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8  := g8IntervalUpperRat_le_of_qLe g7Certs[8]!  241848735530468361366072 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9  := g8IntervalUpperRat_le_of_qLe g7Certs[9]!  436235040679408635175811 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10 := g8IntervalUpperRat_le_of_qLe g7Certs[10]! 386268424218801408275513 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11 := g8IntervalUpperRat_le_of_qLe g7Certs[11]! 347476873238045740368208 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 := g8IntervalUpperRat_le_of_qLe g7Certs[12]! 316432287106888444943375 (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith

end CubicGirth
