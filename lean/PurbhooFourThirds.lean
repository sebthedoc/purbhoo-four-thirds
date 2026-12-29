/-!
# PurbhooFourThirds: Exact Rational Certificates for Theta = 4/3

Pure Lean 4 (no Mathlib) formalization of the finite cleared-integer certificates
for the Theta = 4/3 negative correlation bound on spanning forests in Purbhoo's
framework (`arXiv:2612.21051v1`, Lemma 8.1 / Problem 283 / v53.219):

For every finite graph G (loops and parallel edges allowed), every pair of
distinct edges e, f in E(G), and all y >= 0, Purbhoo's Lemma 5.1, Theorem 4.2,
and Lemma 8.1 reduce the inequality

  (4/3) * ∂_{y_e} F_0(G; y) * ∂_{y_f} F_0(G; y)
    >= F_0(G; y) * ∂_{y_e} ∂_{y_f} F_0(G; y)

(for non-adjacent e = {1,2}, f = {3,4}) to checking Condition (I') and
real-stability / PSD form (5.1) on all 15 set partitions of {1,2,3,4}.

This file verifies, strictly in the Lean 4 kernel (zero `sorry`, zero `admit`,
zero `native_decide`, zero extra axioms):
1. Completeness of our 15 canonical restricted growth strings (RGS) for all
   set partitions of {0, 1, 2, 3}.
2. Exact cleared-integer Laplace-expansion determinants for Certificate 1
   (zero auxiliary variables, theta = (3/4, 1, 1, 1)) on all 15 partitions,
   matching the exact matrix-determinant-lemma / Cauchy-Binet formula and
   the exact 11/15 agreement (short by 1/4 only on the four 1-shared-block
   partitions {1,23,4}, {1,24,3}, {13,2,4}, {14,2,3}).
3. Exact cleared-integer Laplace-expansion determinants for Certificate 2
   (theta = (1, 1, 1, 3/4)) on all 15 partitions for both t = 0 and t = 1/2.
4. PSD / rank-1 quadratic form non-negativity for all coefficient matrices
   B_1, B_2, B_e, B_f, v_1 v_1^T, e_2 e_2^T, e_3 e_3^T over `Int`.
5. The exact cleared-integer implication from Condition (I') + stability
   (bc >= ad) to 3 * (fa * fd) <= 4 * (fb * fc), and the ratio Theta = 4/3
   for both certificates.
-/

namespace PurbhooFourThirds

/-! ## 1. General Laplace determinant over `Int` -/

abbrev Mat := Nat → Nat → Int

def skipIdx (c j : Nat) : Nat :=
  if j < c then j else j + 1

def minor (m : Mat) (c : Nat) : Mat :=
  fun i j => m (i + 1) (skipIdx c j)

def detSum (detSub : Mat → Int) (m : Mat) : Nat → Int
  | 0 => 0
  | c + 1 =>
    let sign : Int := if c % 2 = 0 then 1 else -1
    detSum detSub m c + sign * m 0 c * detSub (minor m c)

/-- Exact Laplace expansion along row 0 for an `n × n` integer matrix. -/
def det : Nat → Mat → Int
  | 0, _ => 1
  | n + 1, m => detSum (det n) m (n + 1)

theorem det_zero (m : Mat) : det 0 m = 1 := rfl
theorem det_one (m : Mat) : det 1 m = m 0 0 := by
  simp [det, detSum]

/-! ## 2. Set partitions of `{0, 1, 2, 3}` as canonical RGS -/

/-- A set partition of `{0, 1, 2, 3}` encoded by its number of blocks `k`
    and block-assignment map `lbl : Fin 4 → Nat`. -/
structure Part4 where
  k   : Nat
  b0  : Nat
  b1  : Nat
  b2  : Nat
  b3  : Nat
  deriving Repr, DecidableEq

def Part4.blockOf (p : Part4) (v : Fin 4) : Nat :=
  match v.val with
  | 0 => p.b0
  | 1 => p.b1
  | 2 => p.b2
  | _ => p.b3

/-- All 15 canonical set partitions of `{0, 1, 2, 3}` (0-indexed: 0,1 = e, 2,3 = f). -/
def allParts : List Part4 :=
  [ -- k = 1 (1 partition)
    ⟨1, 0, 0, 0, 0⟩, -- {1234}
    -- k = 2 (7 partitions)
    ⟨2, 0, 1, 1, 1⟩, -- {1,234}
    ⟨2, 0, 0, 1, 1⟩, -- {12,34}
    ⟨2, 0, 0, 0, 1⟩, -- {123,4}
    ⟨2, 0, 0, 1, 0⟩, -- {124,3}
    ⟨2, 0, 1, 0, 1⟩, -- {13,24}
    ⟨2, 0, 1, 0, 0⟩, -- {134,2}
    ⟨2, 0, 1, 1, 0⟩, -- {14,23}
    -- k = 3 (6 partitions)
    ⟨3, 0, 1, 2, 2⟩, -- {1,2,34}
    ⟨3, 0, 1, 1, 2⟩, -- {1,23,4}
    ⟨3, 0, 1, 2, 1⟩, -- {1,24,3}
    ⟨3, 0, 0, 1, 2⟩, -- {12,3,4}
    ⟨3, 0, 1, 0, 2⟩, -- {13,2,4}
    ⟨3, 0, 1, 2, 0⟩, -- {14,2,3}
    -- k = 4 (1 partition)
    ⟨4, 0, 1, 2, 3⟩  -- {1,2,3,4}
  ]

theorem allParts_length : allParts.length = 15 := rfl

theorem allParts_nodup : allParts.Nodup := by decide

/-- Equivalence relation induced by a partition labeling. -/
def sameBlock (p : Part4) (u v : Fin 4) : Bool :=
  p.blockOf u == p.blockOf v

/-- Two `Part4` values define the same set partition of `{0,1,2,3}` if they
    agree on all pairs of vertices. -/
def samePartition (p q : Part4) : Prop :=
  ∀ u v : Fin 4, sameBlock p u v = sameBlock q u v

/-- Every `Bool` assignment of the 6 unordered pairs of `{0,1,2,3}` that forms
    a transitive equivalence relation is represented by one of the 15 entries
    in `allParts`. -/
def rgsFromEq (e01 e02 e03 e12 e13 e23 : Bool) : Part4 :=
  let b0 := 0
  let b1 := if e01 then 0 else 1
  let b2 := if e02 then 0 else if e12 then b1 else b1 + 1
  let m2 := if b1 < b2 then b2 else b1
  let b3 := if e03 then 0 else if e13 then b1 else if e23 then b2 else m2 + 1
  let m3 := if m2 < b3 then b3 else m2
  ⟨m3 + 1, b0, b1, b2, b3⟩

def isEquiv6 (e01 e02 e03 e12 e13 e23 : Bool) : Bool :=
  let eq (i j : Fin 4) : Bool :=
    match i.val, j.val with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => true
    | 0, 1 | 1, 0 => e01
    | 0, 2 | 2, 0 => e02
    | 0, 3 | 3, 0 => e03
    | 1, 2 | 2, 1 => e12
    | 1, 3 | 3, 1 => e13
    | 2, 3 | 3, 2 => e23
    | _, _ => false
  -- Transitivity on all 4^3 triples (reflexivity and symmetry hold by construction)
  (List.finRange 4).all fun i =>
    (List.finRange 4).all fun j =>
      (List.finRange 4).all fun k =>
        !(eq i j && eq j k) || eq i k

/-- All 64 boolean 6-tuples satisfying transitivity map into `allParts`. -/
theorem allParts_complete_bool :
    ∀ e01 e02 e03 e12 e13 e23 : Bool,
      isEquiv6 e01 e02 e03 e12 e13 e23 = true →
      (rgsFromEq e01 e02 e03 e12 e13 e23) ∈ allParts := by
  decide

/-! ## 3. Exact `F_0(H / π; y_e, y_f)` coefficients -/

structure Coeffs where
  a : Int -- coefficient of y_e * y_f
  b : Int -- coefficient of y_e
  c : Int -- coefficient of y_f
  d : Int -- constant term
  deriving Repr, DecidableEq

/-- Exact integer coefficients `(a, b, c, d)` of `F_0(H / π; y_e, y_f)`
    for `e = {0, 1}` and `f = {2, 3}`. -/
def f0Coeffs (p : Part4) : Coeffs :=
  if p.b0 == p.b1 && p.b2 == p.b3 then
    ⟨0, 0, 0, 1⟩
  else if p.b0 == p.b1 then
    ⟨0, 0, 1, 1⟩
  else if p.b2 == p.b3 then
    ⟨0, 1, 0, 1⟩
  else if (p.b0 == p.b2 && p.b1 == p.b3) || (p.b0 == p.b3 && p.b1 == p.b2) then
    ⟨0, 1, 1, 1⟩
  else
    ⟨1, 1, 1, 1⟩

/-! ## 4. Contraction operator `P_π` and rank-1 outer products -/

abbrev Vec4 := Fin 4 → Int

/-- Contraction of a 4-vector onto block `i` of partition `p`. -/
def contract (p : Part4) (v : Vec4) (i : Nat) : Int :=
  (if p.b0 == i then v 0 else 0) +
  (if p.b1 == i then v 1 else 0) +
  (if p.b2 == i then v 2 else 0) +
  (if p.b3 == i then v 3 else 0)

def vecE : Vec4 := fun v => match v.val with | 0 => 1 | 1 => -1 | _ => 0
def vecF : Vec4 := fun v => match v.val with | 2 => 1 | 3 => -1 | _ => 0
def vec1 : Vec4 := fun v => match v.val with | 1 => 1 | 2 => 1 | _ => 0
def vecU2 : Vec4 := fun v => match v.val with | 1 => 1 | _ => 0
def vecU3 : Vec4 := fun v => match v.val with | 2 => 1 | _ => 0

def dot (p : Part4) (u v : Nat → Int) : Int :=
  match p.k with
  | 0 => 0
  | 1 => u 0 * v 0
  | 2 => u 0 * v 0 + u 1 * v 1
  | 3 => u 0 * v 0 + u 1 * v 1 + u 2 * v 2
  | _ => u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

def pow2 : Nat → Int
  | 0 => 1
  | n + 1 => 2 * pow2 n

/-! ## 5. Certificate 1 (zero auxiliary variables, `θ = (3/4, 1, 1, 1)`) -/

/-- Cleared-integer matrix `2 * I + y_e * c_e c_e^T + y_f * c_f c_f^T`.
    Its determinant equals `2^k * det(I + (1/2) y_e c_e c_e^T + (1/2) y_f c_f c_f^T)`. -/
def c1Mat (p : Part4) (ye yf : Int) : Mat :=
  let ce := contract p vecE
  let cf := contract p vecF
  fun i j =>
    (if i == j then 2 else 0) + ye * ce i * ce j + yf * cf i * cf j

/-- Extract the multilinear coefficients `(A, B, C, D) = 2^k * (a, b, c, d)`
    from evaluations at `(0,0), (1,0), (0,1), (1,1)`. -/
def extractCoeffs (f : Int → Int → Int) : Coeffs :=
  let f00 := f 0 0
  let f10 := f 1 0
  let f01 := f 0 1
  let f11 := f 1 1
  ⟨f11 - f10 - f01 + f00, f10 - f00, f01 - f00, f00⟩

def c1Cleared (p : Part4) : Coeffs :=
  extractCoeffs (fun ye yf => det p.k (c1Mat p ye yf))

/-- Closed-form Cauchy-Binet / matrix-determinant-lemma coefficients multiplied by 4:
    `(‖u‖²‖v‖² - (u·v)², 2‖u‖², 2‖v‖², 4)`. -/
def c1Formula4 (p : Part4) : Coeffs :=
  let ce := contract p vecE
  let cf := contract p vecF
  let uu := dot p ce ce
  let vv := dot p cf cf
  let uv := dot p ce cf
  ⟨uu * vv - uv * uv, 2 * uu, 2 * vv, 4⟩

/-- Exact agreement between the Laplace-expansion determinant and the
    matrix-determinant-lemma formula on all 15 partitions. -/
def checkC1MatchesFormula (p : Part4) : Bool :=
  let c := c1Cleared p
  let f := c1Formula4 p
  let s := pow2 p.k
  4 * c.a == s * f.a &&
  4 * c.b == s * f.b &&
  4 * c.c == s * f.c &&
  4 * c.d == s * f.d

theorem cert1_matches_cauchy_binet :
    allParts.all checkC1MatchesFormula = true := by decide

/-- Condition (I') with `θ = (3/4, 1, 1, 1)` and stability (`bc ≥ ad`) for
    Certificate 1, cleared by `s = 2^k`:
      `4 * A ≥ 3 * s * fa`, `B ≤ s * fb`, `C ≤ s * fc`, `D ≥ s * fd`, `B * C ≥ A * D`. -/
def checkC1 (p : Part4) : Bool :=
  let c := c1Cleared p
  let f := f0Coeffs p
  let s := pow2 p.k
  (4 * c.a >= 3 * s * f.a) &&
  (c.b <= s * f.b) &&
  (c.c <= s * f.c) &&
  (c.d >= s * f.d) &&
  (c.b * c.c >= c.a * c.d)

theorem cert1_all_15_pass : allParts.all checkC1 = true := by decide

/-- The 4 one-shared-block partitions where Certificate 1 falls short of `F_0`
    by exactly `1/4` on the `y_e y_f` coefficient. -/
def oneSharedBlockParts : List Part4 :=
  [ ⟨3, 0, 1, 1, 2⟩, -- {1,23,4}
    ⟨3, 0, 1, 2, 1⟩, -- {1,24,3}
    ⟨3, 0, 1, 0, 2⟩, -- {13,2,4}
    ⟨3, 0, 1, 2, 0⟩  -- {14,2,3}
  ]

def checkC1ExactOrQuarterShort (p : Part4) : Bool :=
  let c := c1Cleared p
  let f := f0Coeffs p
  let s := pow2 p.k
  if oneSharedBlockParts.contains p then
    4 * c.a == 3 * s * f.a && c.b == s * f.b && c.c == s * f.c && c.d == s * f.d
  else
    c.a == s * f.a && c.b == s * f.b && c.c == s * f.c && c.d == s * f.d

theorem cert1_exact_on_11_quarter_short_on_4 :
    allParts.all checkC1ExactOrQuarterShort = true := by decide

/-! ## 6. Certificate 2 (auxiliary variables, `θ = (1, 1, 1, 3/4)`) -/

/-- Certificate 2 at `t = 0` (already pure integer matrices):
    `M_0 = I + u_3 u_3^T + y_e c_e c_e^T + y_f c_f c_f^T`,
    `M_1 = M_0 + c_1 c_1^T`,
    `4 * Ψ(y_e, y_f) = det(M_1) - det(M_0)`. -/
def c2t0Mat0 (p : Part4) (ye yf : Int) : Mat :=
  let ce := contract p vecE
  let cf := contract p vecF
  let u3 := contract p vecU3
  fun i j =>
    (if i == j then 1 else 0) + u3 i * u3 j + ye * ce i * ce j + yf * cf i * cf j

def c2t0Mat1 (p : Part4) (ye yf : Int) : Mat :=
  let c1 := contract p vec1
  let m0 := c2t0Mat0 p ye yf
  fun i j => m0 i j + c1 i * c1 j

def c2t0Cleared (p : Part4) : Coeffs :=
  extractCoeffs (fun ye yf => det p.k (c2t0Mat1 p ye yf) - det p.k (c2t0Mat0 p ye yf))

/-- Condition (I') with `θ = (1, 1, 1, 3/4)` and stability (`bc ≥ ad`) for
    Certificate 2 (`t = 0`), cleared by `4`:
      `A ≥ 4 * fa`, `B ≤ 4 * fb`, `C ≤ 4 * fc`, `D ≥ 3 * fd`, `B * C ≥ A * D`. -/
def checkC2t0 (p : Part4) : Bool :=
  let c := c2t0Cleared p
  let f := f0Coeffs p
  (c.a >= 4 * f.a) &&
  (c.b <= 4 * f.b) &&
  (c.c <= 4 * f.c) &&
  (c.d >= 3 * f.d) &&
  (c.b * c.c >= c.a * c.d)

theorem cert2_t0_all_15_pass : allParts.all checkC2t0 = true := by decide

/-- Certificate 2 at `t = 1/2` (symmetric between `e` and `f`), cleared by `2`:
    `M_0 = 2 I + u_2 u_2^T + u_3 u_3^T + 2 y_e c_e c_e^T + 2 y_f c_f c_f^T`,
    `M_1 = M_0 + 2 c_1 c_1^T`,
    `4 * 2^k * Ψ(y_e, y_f) = det(M_1) - det(M_0)`. -/
def c2halfMat0 (p : Part4) (ye yf : Int) : Mat :=
  let ce := contract p vecE
  let cf := contract p vecF
  let u2 := contract p vecU2
  let u3 := contract p vecU3
  fun i j =>
    (if i == j then 2 else 0) + u2 i * u2 j + u3 i * u3 j +
      2 * ye * ce i * ce j + 2 * yf * cf i * cf j

def c2halfMat1 (p : Part4) (ye yf : Int) : Mat :=
  let c1 := contract p vec1
  let m0 := c2halfMat0 p ye yf
  fun i j => m0 i j + 2 * c1 i * c1 j

def c2halfCleared (p : Part4) : Coeffs :=
  extractCoeffs (fun ye yf => det p.k (c2halfMat1 p ye yf) - det p.k (c2halfMat0 p ye yf))

/-- Condition (I') with `θ = (1, 1, 1, 3/4)` and stability (`bc ≥ ad`) for
    Certificate 2 (`t = 1/2`), cleared by `s = 4 * 2^k`:
      `A ≥ s * fa`, `B ≤ s * fb`, `C ≤ s * fc`, `4 * D ≥ 3 * s * fd`, `B * C ≥ A * D`. -/
def checkC2half (p : Part4) : Bool :=
  let c := c2halfCleared p
  let f := f0Coeffs p
  let s := 4 * pow2 p.k
  (c.a >= s * f.a) &&
  (c.b <= s * f.b) &&
  (c.c <= s * f.c) &&
  (4 * c.d >= 3 * s * f.d) &&
  (c.b * c.c >= c.a * c.d)

theorem cert2_half_all_15_pass : allParts.all checkC2half = true := by decide

/-- Certificate 2 produces the exact same polynomial coefficients for `t = 0` and `t = 1/2`
    on all 15 set partitions. -/
def checkC2IndependentOfT (p : Part4) : Bool :=
  let c0 := c2t0Cleared p
  let ch := c2halfCleared p
  let s := pow2 p.k
  ch.a == s * c0.a &&
  ch.b == s * c0.b &&
  ch.c == s * c0.c &&
  ch.d == s * c0.d

theorem cert2_t0_eq_half_all_15 : allParts.all checkC2IndependentOfT = true := by decide

/-! ## 7. Rank-1 PSD form (5.1) over `Int` -/

/-- Quadratic form `x^T (v v^T) x` for a rank-1 matrix generated by `v : Vec4`. -/
def quadFormRank1 (v x : Vec4) : Int :=
  let s := v 0 * x 0 + v 1 * x 1 + v 2 * x 2 + v 3 * x 3
  s * s

/-- Every rank-1 outer product `v v^T` is positive semidefinite over `Int`. -/
theorem rank1_psd (v x : Vec4) : 0 ≤ quadFormRank1 v x := by
  unfold quadFormRank1
  cases h : v 0 * x 0 + v 1 * x 1 + v 2 * x 2 + v 3 * x 3 with
  | ofNat n =>
    change 0 ≤ Int.ofNat (n * n)
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    change 0 ≤ Int.ofNat ((n + 1) * (n + 1))
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

/-- Explicit PSD witness for every coefficient matrix in Certificates 1 and 2. -/
theorem cert_matrices_psd (x : Vec4) :
    0 ≤ quadFormRank1 vecE x ∧
    0 ≤ quadFormRank1 vecF x ∧
    0 ≤ quadFormRank1 vec1 x ∧
    0 ≤ quadFormRank1 vecU2 x ∧
    0 ≤ quadFormRank1 vecU3 x :=
  ⟨rank1_psd vecE x, rank1_psd vecF x, rank1_psd vec1 x,
   rank1_psd vecU2 x, rank1_psd vecU3 x⟩

/-! ## 8. Exact `Θ = 4/3` ratio and Lemma 8.1 algebraic implication -/

/-- Cleared-integer representation of a positive rational `num / den`. -/
structure PosRat where
  num : Int
  den : Int
  hnum : 0 < num
  hden : 0 < den

def theta1A : PosRat := ⟨3, 4, by decide, by decide⟩
def theta1B : PosRat := ⟨1, 1, by decide, by decide⟩
def theta1C : PosRat := ⟨1, 1, by decide, by decide⟩
def theta1D : PosRat := ⟨1, 1, by decide, by decide⟩

def theta2A : PosRat := ⟨1, 1, by decide, by decide⟩
def theta2B : PosRat := ⟨1, 1, by decide, by decide⟩
def theta2C : PosRat := ⟨1, 1, by decide, by decide⟩
def theta2D : PosRat := ⟨3, 4, by decide, by decide⟩

/-- Cross-multiplied equality `(tB * tC) / (tA * tD) = 4 / 3`. -/
def ratioIsFourThirds (tA tB tC tD : PosRat) : Prop :=
  3 * (tB.num * tC.num * tA.den * tD.den) =
  4 * (tA.num * tD.num * tB.den * tC.den)

theorem cert1_theta_is_four_thirds :
    ratioIsFourThirds theta1A theta1B theta1C theta1D := rfl

theorem cert2_theta_is_four_thirds :
    ratioIsFourThirds theta2A theta2B theta2C theta2D := rfl

/-- Core algebraic step of Purbhoo's Lemma 8.1 (for Certificate 1, `θ = (3/4, 1, 1, 1)`):
    if `(a, b, c, d)` satisfies `bc ≥ ad` and `θ · F_0` dominates it with the
    required directions (and non-negative terms), then `3 * fa * fd ≤ 4 * fb * fc`. -/
theorem lemma81_cert1_bound
    (a b c d fa fb fc fd : Int)
    (hfa : 0 ≤ fa) (hfd : 0 ≤ fd) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha : 3 * fa ≤ 4 * a)
    (hb : b ≤ fb)
    (hc : c ≤ fc)
    (hd : fd ≤ d)
    (hstab : a * d ≤ b * c) :
    3 * (fa * fd) ≤ 4 * (fb * fc) := by
  have h1 : 3 * fa * fd ≤ 4 * a * fd := Int.mul_le_mul_of_nonneg_right ha hfd
  have h4a : 0 ≤ 4 * a := Int.le_trans (Int.mul_nonneg (by decide) hfa) ha
  have h2 : 4 * a * fd ≤ 4 * a * d := Int.mul_le_mul_of_nonneg_left hd h4a
  have h3 : 4 * (a * d) ≤ 4 * (b * c) := Int.mul_le_mul_of_nonneg_left hstab (by decide)
  have hbc : b * c ≤ fb * fc := Int.mul_le_mul hb hc hc0 (Int.le_trans hb0 hb)
  have h4 : 4 * (b * c) ≤ 4 * (fb * fc) := Int.mul_le_mul_of_nonneg_left hbc (by decide)
  calc 3 * (fa * fd)
      = 3 * fa * fd := by rw [Int.mul_assoc]
    _ ≤ 4 * a * fd := h1
    _ ≤ 4 * a * d := h2
    _ = 4 * (a * d) := by rw [Int.mul_assoc]
    _ ≤ 4 * (b * c) := h3
    _ ≤ 4 * (fb * fc) := h4

/-- Core algebraic step of Purbhoo's Lemma 8.1 (for Certificate 2, `θ = (1, 1, 1, 3/4)`):
    gives the exact same bound `3 * fa * fd ≤ 4 * fb * fc`. -/
theorem lemma81_cert2_bound
    (a b c d fa fb fc fd : Int)
    (hfa : 0 ≤ fa) (hfd : 0 ≤ fd) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha : fa ≤ a)
    (hb : b ≤ fb)
    (hc : c ≤ fc)
    (hd : 3 * fd ≤ 4 * d)
    (hstab : a * d ≤ b * c) :
    3 * (fa * fd) ≤ 4 * (fb * fc) := by
  have ha0 : 0 ≤ a := Int.le_trans hfa ha
  have h1 : 3 * fa * fd = fa * (3 * fd) := by
    rw [Int.mul_comm 3 fa, Int.mul_assoc]
  have h2 : fa * (3 * fd) ≤ a * (3 * fd) :=
    Int.mul_le_mul_of_nonneg_right ha (Int.mul_nonneg (by decide) hfd)
  have h3 : a * (3 * fd) ≤ a * (4 * d) :=
    Int.mul_le_mul_of_nonneg_left hd ha0
  have h4 : a * (4 * d) = 4 * (a * d) := by
    rw [← Int.mul_assoc, Int.mul_comm a 4, Int.mul_assoc]
  have h5 : 4 * (a * d) ≤ 4 * (b * c) :=
    Int.mul_le_mul_of_nonneg_left hstab (by decide)
  have hbc : b * c ≤ fb * fc := Int.mul_le_mul hb hc hc0 (Int.le_trans hb0 hb)
  have h6 : 4 * (b * c) ≤ 4 * (fb * fc) :=
    Int.mul_le_mul_of_nonneg_left hbc (by decide)
  calc 3 * (fa * fd)
      = 3 * fa * fd := by rw [Int.mul_assoc]
    _ = fa * (3 * fd) := h1
    _ ≤ a * (3 * fd) := h2
    _ ≤ a * (4 * d) := h3
    _ = 4 * (a * d) := h4
    _ ≤ 4 * (b * c) := h5
    _ ≤ 4 * (fb * fc) := h6

/-- Purbhoo's Theorem 1.2 (adjacent edges, `Θ = 1`) trivially implies `Θ = 4/3`. -/
theorem adjacent_implies_four_thirds (fa fb fc fd : Int)
    (hfa : 0 ≤ fa) (hfd : 0 ≤ fd) (hadj : fa * fd ≤ fb * fc) :
    3 * (fa * fd) ≤ 4 * (fb * fc) := by
  have h1 : 3 * (fa * fd) ≤ 4 * (fa * fd) :=
    Int.mul_le_mul_of_nonneg_right (by decide : (3 : Int) ≤ 4) (Int.mul_nonneg hfa hfd)
  have h2 : 4 * (fa * fd) ≤ 4 * (fb * fc) :=
    Int.mul_le_mul_of_nonneg_left hadj (by decide)
  exact Int.le_trans h1 h2

/-! ## 9. Axiom audit -/

#print axioms allParts_complete_bool
#print axioms cert1_matches_cauchy_binet
#print axioms cert1_all_15_pass
#print axioms cert1_exact_on_11_quarter_short_on_4
#print axioms cert2_t0_all_15_pass
#print axioms cert2_half_all_15_pass
#print axioms cert2_t0_eq_half_all_15
#print axioms rank1_psd
#print axioms cert_matrices_psd
#print axioms cert1_theta_is_four_thirds
#print axioms cert2_theta_is_four_thirds
#print axioms lemma81_cert1_bound
#print axioms lemma81_cert2_bound
#print axioms adjacent_implies_four_thirds

end PurbhooFourThirds
