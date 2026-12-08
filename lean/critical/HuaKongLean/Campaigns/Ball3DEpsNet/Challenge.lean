/-
Copyright (c) 2026 HuaKongLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HuaKongLean
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Ball3DEpsNet Challenge Specification

Pure type-level specification for **Superlinear Strong `ε`-Nets for Three-Dimensional Euclidean
Balls and Axis-Parallel Ellipses** (Wenxuan Xiao, Xu Cao, and Wenrui Zhao, 2026-12-08).

This module defines the four coordinated mathematical pillars and non-vacuity contract using pure
Mathlib primitives with zero proof placeholders:

1. **`SaddleAndScheduleSpec` (Theorem 1.1)**: Strip interior ellipse bound (`Prop. 3.1`), exact
   uniform hyperbolic-paraboloid (`Φ_h(x, y) = (x, y, h(x² - y²))`) cancellation and simultaneous
   open-ball trace equivalence (`Lemma 3.2`), large-`q` (`q = p(p + 1), p ≥ 16`) staged binomial
   schedule and leading-constant convergence inequalities (`Lemma 3.4, Prop. 3.5, §3.3`), and
   rational circle chord identity with Clifford torus weights (`§3.4`).
2. **`PolytopeAndEmptyBallSpec` (Theorem 1.2)**: Five-dimensional paraboloid lift identity and
   `K_{3,3}`-freeness of pairwise incomparable empty-ball boundary traces (`Lemma 4.1`),
   falling-cubic tangent convexity and two-regime empty-ball net ceilings (`Theorem 1.2(1)`),
   4D Euler + ridge-facet + non-edge double-counting derivation of `∑_F k_F (k_F - 3) ≤ 2n(n - 3)`
   and `|{F : k_F ≥ r}| · r² ≤ 8n(n - 3)` (`Theorem 1.2(2)`), and Gale interior/boundary quartic
   realization of `n(n - 3) / 2` tetrahedral facets locking constant `8` (`Prop. 4.3`).
3. **`SeparationsAndLadderSpec` (Theorem 1.3)**: Universal `r = 2` ceiling, quadratic-absorbing
   tetrahedral perturbation, and two-ball affine potential subtraction (`Prop. 5.1 & Lemma 5.2`),
   two-sided four-tier coordinate-free minimal-vertex separations (`Tiers 1–4`, both positive
   realizations and universal impossibility across `ℬ₂`, `ℰ_axis`, `ℬ₃`, `𝒞(S³)`, `ℋ₄`), and exact
   10-ball full-sample realization and regular fractional matching (`τ_LP = 19 / 4`) on
   `P_{19,4} ⊂ ℤ³` with the `P_{25,6}` coplanar quadruple and gap ladder (`Thm. 1.3(1)`).
4. **`CFatEllipsesAndDualSpec` (Theorem 1.4)**: `25 × 25` (`625`-point) microgrid Near/Far
   whole-cell containment for intersecting `2`-fat open ellipses (`Lemma 6.1`), four-sample
   bounding-box proxy-disk strict containment, and Base-`32` multiscale moat separation with
   `1 / 72` dual scale bracketing (`§6.3`).
5. **`CriticalThreeBallSpec` (Open Problem 7.3 Resolution: `H_9 = 6` and `H_{10} = 7`)**:
   Universal continuous `3`-point open-ball upper bound `H_N ≤ N - 3` for all `N ≥ 6` in `ℝ³`
   paired with matching continuous `ℝ³`-ball lower bounds on the strict-general-position lattice
   configurations `P*_{9,3} ⊂ [-20, 20]³` (`H_9 ≥ 6`) and `P*_{10,3} ⊂ [-119, 119]³` (`H_{10} ≥ 7`).
6. **`PrimalGapObstructionsSpec` (Open Problem 7.1 Two-Sided Structural Obstructions)**:
   Clifford-torus `S³` radial Cauchy–Schwarz deficit, two-lens disconnection of left-anchored
   open ellipses in `{x ≥ 0}` across `{y = 0}`, and exact `VCdim = 4 > 3` (`2⁴ = 16`-subset)
   shattering separation between left-anchored open ellipses and `3`-sided rectangles in `{x > 0}`.
-/

@[expose] public section

namespace HuaKongLean.Campaigns.Ball3DEpsNet

/-! ### 1. Pillar 1: Uniform Saddle Lift, Large-`q` Schedule, & Clifford Dual 3D Balls -/

/-- Squared Euclidean distance between two points in `ℝ³`. -/
def sqDist3 (p c : ℝ × ℝ × ℝ) : ℝ :=
  (p.1 - c.1) ^ 2 + (p.2.1 - c.2.1) ^ 2 + (p.2.2 - c.2.2) ^ 2

/-- Uniform hyperbolic-paraboloid (saddle) point embedding `Φ_h(x, y) = (x, y, h(x² - y²))`. -/
def saddleLift (h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2, h * (p.1 ^ 2 - p.2 ^ 2))

/-- Trace-two normalized axis-parallel planar quadratic `f(x, y) = A x² + C y² + D x + E' y + G`. -/
def ellipseQuad (A C D E' G : ℝ) (p : ℝ × ℝ) : ℝ :=
  A * p.1 ^ 2 + C * p.2 ^ 2 + D * p.1 + E' * p.2 + G

/-- Saddle-lifted 3D ball center `c = (-D / 2, -E' / 2, (C - A) / (4 h))`. -/
noncomputable def saddleBallCenter (A C D E' h : ℝ) : ℝ × ℝ × ℝ :=
  (-D / 2, -E' / 2, (C - A) / (4 * h))

/-- Saddle-lifted 3D ball squared radius `R² = ‖c‖₂² - G`. -/
noncomputable def saddleBallRadiusSq (A C D E' G h : ℝ) : ℝ :=
  sqDist3 (saddleBallCenter A C D E' h) (0, 0, 0) - G

/-- Large alphabet size `q = p (p + 1)` in Proposition 3.5. -/
def schedQ (p : ℕ) : ℕ := p * (p + 1)

/-- Scale offset `α = d + 6 (p + 2)` in Proposition 3.5. -/
def schedAlpha (p d : ℕ) : ℕ := d + 6 * (p + 2)

/-- Chunk survival exponent `J = p³ α²` in Proposition 3.5. -/
def schedJ (p d : ℕ) : ℕ := p ^ 3 * (schedAlpha p d) ^ 2

/-- Stage growth margin `D = 7 p² α` in Proposition 3.5. -/
def schedD (p d : ℕ) : ℕ := 7 * p ^ 2 * schedAlpha p d

/-- Range heaviness threshold `r = p² J²` in Proposition 3.5. -/
def schedR (p d : ℕ) : ℕ := p ^ 2 * (schedJ p d) ^ 2

/-- Non-net chunk length `L = (p + 1)² r` in Proposition 3.5. -/
def schedL (p d : ℕ) : ℕ := (p + 1) ^ 2 * schedR p d

/-- Discrete scale base `(p + 2)(p + 1)² T q^(2T)` in Proposition 3.5. -/
def schedBase (p T : ℕ) : ℕ := (p + 2) * (p + 1) ^ 2 * T * (schedQ p) ^ (2 * T)

/-- Net size budget unit `p² T q^(2T) J` in Proposition 3.5. -/
def schedBudget (p d T : ℕ) : ℕ := p ^ 2 * T * (schedQ p) ^ (2 * T) * schedJ p d

/-- Multiplicity-scaled sample size `n = Base(p, T) · b · r`. -/
def schedN (p d T b : ℕ) : ℕ := schedBase p T * b * schedR p d

/-- Multiplicity-scaled net budget `s = Budget(p, d, T) · b`. -/
def schedS (p d T b : ℕ) : ℕ := schedBudget p d T * b

/-- Completed chunk count lower bound `M₀ = p T q^(2T) b`. -/
def schedM0 (p T b : ℕ) : ℕ := p * T * (schedQ p) ^ (2 * T) * b

/-- Per-stage exponential decay exponent `k₀ = ((p + 2)(p + 1)² r q^(2T) + 1) b`. -/
def schedK0 (p d T b : ℕ) : ℕ :=
  ((p + 2) * (p + 1) ^ 2 * schedR p d * (schedQ p) ^ (2 * T) + 1) * b

/-- Rational unit-circle parameterization `circ(t) = ((1 - t²) / (1 + t²), 2t / (1 + t²))`. -/
noncomputable def rationalCirc (t : ℝ) : ℝ × ℝ :=
  ((1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2))

/-- Pillar 1 specification (Theorem 1.1: Uniform Saddle Lifting, Large-`q` Schedule,
and Stereographic Cantor-Clifford Dual 3D Balls). -/
def SaddleAndScheduleSpec : Prop :=
  (∀ n : ℕ, 2 ≤ n →
    (1 : ℝ) / (16 * (n : ℝ) ^ 2) + (1 - 1 / (n : ℝ)) ^ 2 =
      1 - 2 / (n : ℝ) + 17 / (16 * (n : ℝ) ^ 2) ∧
    (1 : ℝ) / (16 * (n : ℝ) ^ 2) + (1 - 1 / (n : ℝ)) ^ 2 < 1 ∧
    2 * (n : ℝ) < 4 * (n : ℝ) - 3 / 2) ∧
  (∀ (A C D E' G h : ℝ) (p : ℝ × ℝ),
    h ≠ 0 →
    A + C = 2 →
    sqDist3 (saddleLift h p) (saddleBallCenter A C D E' h) - saddleBallRadiusSq A C D E' G h =
      ellipseQuad A C D E' G p + h ^ 2 * (p.1 ^ 2 - p.2 ^ 2) ^ 2 ∧
    (ellipseQuad A C D E' G p ≠ 0 →
      (ellipseQuad A C D E' G p < 0 →
        h ^ 2 * (p.1 ^ 2 - p.2 ^ 2) ^ 2 < -ellipseQuad A C D E' G p) →
      (sqDist3 (saddleLift h p) (saddleBallCenter A C D E' h) < saddleBallRadiusSq A C D E' G h ↔
        ellipseQuad A C D E' G p < 0))) ∧
  (∀ p d T b : ℕ, 16 ≤ p → 1 ≤ T → 1 ≤ b →
    schedQ p * schedR p d < schedL p d ∧
    2 * schedL p d * (schedQ p - 1) ≤ (schedL p d - schedQ p * schedR p d) ^ 2 ∧
    schedS p d T b + schedL p d * (schedM0 p T b + (schedQ p) ^ T) ≤ schedN p d T b ∧
    p * schedD p d ≤ schedJ p d ∧
    6 * (p + 2) * schedL p d ≤ p ^ 3 * (p * schedAlpha p d) ^ 7 ∧
    T * schedK0 p d T b = schedN p d T b + T * b ∧
    schedN p d T b + 1 ≤ T * schedK0 p d T b ∧
    (p + 2) * (p + 1) ^ 4 ≤ p ^ 4 * (p + 7) ∧
    (p + 5) ^ 2 ≤ (p - 1) * (p + 40) ∧
    (p : ℝ) / ((p : ℝ) + 40) ≤ (((p : ℝ) - 1) * (p : ℝ)) / ((p : ℝ) + 5) ^ 2) ∧
  ((∀ t : ℝ, (rationalCirc t).1 ^ 2 + (rationalCirc t).2 ^ 2 = 1) ∧
   (∀ t μ : ℝ,
     1 - ((rationalCirc t).1 * (rationalCirc μ).1 + (rationalCirc t).2 * (rationalCirc μ).2) =
       (2 * (t - μ) ^ 2) / ((1 + t ^ 2) * (1 + μ ^ 2))) ∧
   (((8 : ℝ) / 17) ^ 2 + ((15 : ℝ) / 17) ^ 2 = 1) ∧
   (∀ t μ ru : ℝ,
     0 ≤ t → t ≤ 1 / 13 → 0 ≤ μ → μ ≤ 1 / 13 → 0 < ru → 24 * ru ≤ |t - μ| →
     1100 * ru ^ 2 <
       1 - ((rationalCirc t).1 * (rationalCirc μ).1 + (rationalCirc t).2 * (rationalCirc μ).2)))

/-! ### 2. Pillar 2: Empty 3D Balls (`K_{3,3}`-Freeness) & Optimal Facet Constant `8` in `ℝ⁴` -/

/-- Five-dimensional homogeneous paraboloid point lift `ψ(x, y, z) = (x, y, z, x² + y² + z², 1)`. -/
def lift5D (p : ℝ × ℝ × ℝ) : Fin 5 → ℝ
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2
  | 3 => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2
  | 4 => 1

/-- Five-dimensional sphere power functional `ω(c, ρ²) = (-2c_x, -2c_y, -2c_z, 1, ‖c‖₂² - ρ²)`. -/
def sphereVec5D (c : ℝ × ℝ × ℝ) (ρ2 : ℝ) : Fin 5 → ℝ
  | 0 => -2 * c.1
  | 1 => -2 * c.2.1
  | 2 => -2 * c.2.2
  | 3 => 1
  | 4 => sqDist3 c (0, 0, 0) - ρ2

/-- Standard Euclidean inner product on `Fin 5 → ℝ`. -/
def dot5D (u v : Fin 5 → ℝ) : ℝ :=
  ∑ i : Fin 5, u i * v i

/-- Falling-cubic polynomial `φ(t) = t (t - 1) (t - 2)`. -/
def fallingCubic (t : ℝ) : ℝ :=
  t * (t - 1) * (t - 2)

/-- Derivative `φ'(μ) = 3 μ² - 6 μ + 2` of the falling cubic. -/
def fallingCubicDeriv (μ : ℝ) : ℝ :=
  3 * μ ^ 2 - 6 * μ + 2

/-- Interior Gale quartic `Q^{int}_{a,b}(t) = (t - a)(t - a - 1)(t - b - 1)(t - b - 2)`. -/
def galeInteriorQuartic (a b t : ℤ) : ℤ :=
  (t - a) * (t - a - 1) * (t - b - 1) * (t - b - 2)

/-- Boundary Gale supporting quartic `Q^{bd}_c(t) = t (t - c - 1) (t - c - 2) (n - 1 - t)`. -/
def galeBoundaryQuartic (n c t : ℤ) : ℤ :=
  t * (t - c - 1) * (t - c - 2) * (n - 1 - t)

/-- Pillar 2 specification (Theorem 1.2: Empty-Ball `K_{3,3}`-Freeness & Sharp Constant `8`). -/
def PolytopeAndEmptyBallSpec : Prop :=
  (∀ (p c : ℝ × ℝ × ℝ) (ρ2 : ℝ),
    dot5D (lift5D p) (sphereVec5D c ρ2) = sqDist3 p c - ρ2) ∧
  (¬ ∃ (p : Fin 3 → ℝ × ℝ × ℝ) (c : Fin 3 → ℝ × ℝ × ℝ) (ρ2 : Fin 3 → ℝ),
    Function.Injective p ∧
    (∀ i a : Fin 3, sqDist3 (p i) (c a) - ρ2 a = 0) ∧
    (∀ a b : Fin 3, a ≠ b →
      ∃ q : ℝ × ℝ × ℝ,
        sqDist3 q (c a) - ρ2 a = 0 ∧
        0 < sqDist3 q (c b) - ρ2 b ∧
        (∀ d : Fin 3, 0 ≤ sqDist3 q (c d) - ρ2 d))) ∧
  ((∀ (k : ℕ) (μ : ℝ), 2 ≤ μ →
     fallingCubic μ + fallingCubicDeriv μ * ((k : ℝ) - μ) ≤ fallingCubic (k : ℝ)) ∧
   (∀ (n m : ℕ) (ε : ℝ) (deg : Fin n → ℕ),
     1 ≤ n →
     0 < ε →
     (m : ℝ) * ε * (n : ℝ) ≤ (∑ i : Fin n, (deg i : ℝ)) →
     (∑ i : Fin n, fallingCubic (deg i : ℝ)) ≤ 2 * fallingCubic (m : ℝ) →
     (9 ≤ (n : ℝ) * ε ^ 3 → (m : ℝ) * ε ≤ 3) ∧
     (∀ η : ℝ, 0 < η →
       2 * (2 + η) ^ 2 ≤ (n : ℝ) * ε ^ 3 * η * (1 + η) → (m : ℝ) * ε ≤ 2 + η))) ∧
  (∀ (n f1 f2 f3 : ℕ) (kF eF rF DF : Fin f3 → ℕ),
    3 ≤ n →
    f1 ≤ n.choose 2 →
    (∀ F : Fin f3, 4 ≤ kF F) →
    (∀ F : Fin f3, DF F + eF F = (kF F).choose 2) →
    (∀ F : Fin f3, (kF F : ℤ) - (eF F : ℤ) + (rF F : ℤ) = 2) →
    (∑ F : Fin f3, rF F) = 2 * f2 →
    (n : ℤ) - (f1 : ℤ) + (f2 : ℤ) - (f3 : ℤ) = 0 →
    (∑ F : Fin f3, DF F) ≤ 2 * (n.choose 2 - f1) →
    (∑ F : Fin f3, kF F * (kF F - 3)) ≤ 2 * n * (n - 3) ∧
    (∀ r : ℕ, 3 ≤ r →
      r ^ 2 ≤ 4 * max 4 r * (max 4 r - 3) ∧
      (Finset.univ.filter (fun F : Fin f3 => r ≤ kF F)).card * (max 4 r * (max 4 r - 3)) ≤
        2 * n * (n - 3) ∧
      (Finset.univ.filter (fun F : Fin f3 => r ≤ kF F)).card * r ^ 2 ≤ 8 * n * (n - 3))) ∧
  (∀ n : ℕ, 5 ≤ n →
    (∀ a b t : ℕ, a < b → b + 2 ≤ n → t < n →
      0 ≤ galeInteriorQuartic a b t ∧
      (galeInteriorQuartic a b t = 0 ↔ t = a ∨ t = a + 1 ∨ t = b + 1 ∨ t = b + 2)) ∧
    (∀ c t : ℕ, c + 3 ≤ n → t < n →
      0 ≤ galeBoundaryQuartic n c t ∧
      (galeBoundaryQuartic n c t = 0 ↔ t = 0 ∨ t = c + 1 ∨ t = c + 2 ∨ t = n - 1)) ∧
    2 * ((n - 2).choose 2 + (n - 3)) = n * (n - 3) ∧
    (n - 2).choose 2 + (n - 3) = n * (n - 3) / 2 ∧
    16 * ((n - 2).choose 2 + (n - 3)) = 8 * n * (n - 3))

/-! ### 3. Pillar 3: Tetrahedral Perturbation, Four-Tier Separations, & `ℤ³` Ladder Above `2/ε` -/

/-- Squared Euclidean distance on integer lattices `ℤ³`. -/
def sqDist3Z (p c : ℤ × ℤ × ℤ) : ℤ :=
  (p.1 - c.1) ^ 2 + (p.2.1 - c.2.1) ^ 2 + (p.2.2 - c.2.2) ^ 2

/-- Integer homogeneous coordinate scaling `D • p` on `ℤ³`. -/
def scalePt3Z (D : ℤ) (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (D * p.1, D * p.2.1, D * p.2.2)

/-- Tier 2 five-point configuration in `ℤ³`: regular tetrahedron `(±2, ±2, ±2)`
plus centroid `(0, 0, 0)`. -/
def tier2Points : Fin 5 → ℤ × ℤ × ℤ
  | 0 => (0, 0, 0)
  | 1 => (2, 2, 2)
  | 2 => (2, -2, -2)
  | 3 => (-2, 2, -2)
  | 4 => (-2, -2, 2)

/-- Tier 3 five rational unit vectors on `S³ ⊂ ℝ⁴` of denominator `43` (`11² + 3 · 24² = 43²`). -/
def tier3VectorsS3 : Fin 5 → Fin 4 → ℚ
  | 0 => fun | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0
  | 1 => fun | 0 => -11 / 43 | 1 => 24 / 43 | 2 => 24 / 43 | 3 => 24 / 43
  | 2 => fun | 0 => -11 / 43 | 1 => 24 / 43 | 2 => -24 / 43 | 3 => -24 / 43
  | 3 => fun | 0 => -11 / 43 | 1 => -24 / 43 | 2 => 24 / 43 | 3 => -24 / 43
  | 4 => fun | 0 => -11 / 43 | 1 => -24 / 43 | 2 => -24 / 43 | 3 => 24 / 43

/-- Affine extension of `4`-simplex vertex values `L : Fin 5 → ℚ` to its centroid at index `5`. -/
def simplexCentroidEval (L : Fin 5 → ℚ) (k : Fin 6) : ℚ :=
  if h : (k : ℕ) < 5 then L ⟨(k : ℕ), h⟩ else (∑ i : Fin 5, L i) / 5

/-- Explicit 19-point integer configuration `P_{19,4} ⊂ ℤ³` from Appendix A.2. -/
def pointsP19_4 (i : Fin 19) : ℤ × ℤ × ℤ :=
  match (i : ℕ) with
  | 0  => (5, 5, 4)
  | 1  => (18, -14, -18)
  | 2  => (-5, 12, 4)
  | 3  => (9, -5, 8)
  | 4  => (-13, -12, 1)
  | 5  => (29, -16, 3)
  | 6  => (10, 15, 15)
  | 7  => (-80, -51, -49)
  | 8  => (-5, 17, 57)
  | 9  => (3, 3, -18)
  | 10 => (3, -4, -8)
  | 11 => (32, 21, 18)
  | 12 => (-38, 34, -27)
  | 13 => (-3, -21, -7)
  | 14 => (-15, -46, 9)
  | 15 => (23, 43, -9)
  | 16 => (1, 2, 17)
  | 17 => (13, 12, 2)
  | _  => (14, 3, 1)

/-- Explicit 10-ball dual fractional matching `(edge, 4 y_e)` on `P_{19,4}` from Table 4. -/
def table4MatchingP19_4 : Fin 10 → Finset (Fin 19) × ℕ
  | 0 => ({0, 2, 3, 4}, 1)
  | 1 => ({2, 4, 6, 16}, 1)
  | 2 => ({0, 2, 6, 12}, 2)
  | 3 => ({3, 13, 16, 18}, 2)
  | 4 => ({0, 3, 6, 16}, 1)
  | 5 => ({4, 7, 13, 14}, 2)
  | 6 => ({1, 9, 10, 17}, 2)
  | 7 => ({5, 8, 11, 15}, 4)
  | 8 => ({1, 10, 17, 18}, 2)
  | 9 => ({7, 9, 12, 14}, 2)

/-- Explicit 25-point integer configuration `P_{25,6} ⊂ ℤ³` from Appendix A.2. -/
def pointsP25_6 (i : Fin 25) : ℤ × ℤ × ℤ :=
  match (i : ℕ) with
  | 0  => (-52, 6, -17)
  | 1  => (42, 80, -18)
  | 2  => (23, 20, 7)
  | 3  => (3, 8, -5)
  | 4  => (-24, -29, -36)
  | 5  => (25, -31, 11)
  | 6  => (9, 47, -38)
  | 7  => (64, -64, -16)
  | 8  => (-10, -12, 21)
  | 9  => (-24, 0, -3)
  | 10 => (44, 3, -11)
  | 11 => (1, 67, 40)
  | 12 => (17, -35, -52)
  | 13 => (-66, -1, 44)
  | 14 => (8, -29, 41)
  | 15 => (-3, 23, -12)
  | 16 => (-13, 32, 37)
  | 17 => (16, 12, 11)
  | 18 => (-15, -11, -32)
  | 19 => (18, 18, 50)
  | 20 => (-62, 8, -22)
  | 21 => (6, -23, -16)
  | 22 => (-25, -34, -4)
  | 23 => (16, -24, 0)
  | _  => (2, -31, 21)

/-- Pillar 3 specification (Theorem 1.3: Perturbation, Four-Tier Separations, & `ℤ³` Ladder). -/
def SeparationsAndLadderSpec : Prop :=
  ((∀ N : ℕ, 2 ≤ N →
     (2 : ℝ) * ((N : ℝ) - 1) / (N : ℝ) = 2 - 2 / (N : ℝ) ∧
     (2 : ℝ) * ((N : ℝ) - 1) / (N : ℝ) < 2) ∧
   (∀ (p cQ δc : ℝ × ℝ × ℝ) (RQ2 δρ η : ℝ),
     sqDist3 p (cQ.1 + η * δc.1, cQ.2.1 + η * δc.2.1, cQ.2.2 + η * δc.2.2) -
         (RQ2 + η * δρ + η ^ 2 * sqDist3 δc (0, 0, 0)) =
       (sqDist3 p cQ - RQ2) -
         η * (2 * (δc.1 * (p.1 - cQ.1) + δc.2.1 * (p.2.1 - cQ.2.1) +
           δc.2.2 * (p.2.2 - cQ.2.2)) + δρ)) ∧
   (∀ (x cU cV : ℝ × ℝ × ℝ) (RU2 RV2 : ℝ),
     (RU2 - sqDist3 x cU) - (RV2 - sqDist3 x cV) =
       2 * ((cU.1 - cV.1) * x.1 + (cU.2.1 - cV.2.1) * x.2.1 + (cU.2.2 - cV.2.2) * x.2.2) +
         (RU2 - RV2 - sqDist3 cU (0, 0, 0) + sqDist3 cV (0, 0, 0)))) ∧
  ((((11 : ℚ) / 10) / ((23 : ℚ) / 24) = 132 / 115 ∧
    (132 : ℚ) / 115 < 6 / 5 ∧
    ((1 : ℚ) / ((11 : ℚ) / 10)) ^ 2 + (0 / ((23 : ℚ) / 24)) ^ 2 = 100 / 121 ∧
    (100 : ℚ) / 121 < 1 ∧
    (0 / ((11 : ℚ) / 10)) ^ 2 + ((1 : ℚ) / ((23 : ℚ) / 24)) ^ 2 = 576 / 529 ∧
    (1 : ℚ) < 576 / 529 ∧
    (∀ P : Fin 4 → ℝ × ℝ,
      ¬ ∀ S : Finset (Fin 4),
        ∃ (c : ℝ × ℝ) (R2 : ℝ),
          ∀ i : Fin 4, ((P i).1 - c.1) ^ 2 + ((P i).2 - c.2) ^ 2 < R2 ↔ i ∈ S)) ∧
   ((Finset.univ.filter (fun S : Finset (Fin 5) => S.card ≤ 3)).card = 26 ∧
    1 + (5 + 1).choose 2 = 16 ∧
    16 < 26 ∧
    (∀ S : Finset (Fin 5), S.card ≤ 3 →
      ∃ (c : ℤ × ℤ × ℤ) (R2 : ℤ),
        0 < R2 ∧
        Finset.univ.filter (fun i : Fin 5 => sqDist3Z (tier2Points i) c < R2) = S) ∧
    (∀ P : Fin 5 → ℝ × ℝ,
      ¬ ∀ S : Finset (Fin 5), S.card ≤ 3 →
        ∃ (cx cy a2 b2 : ℝ),
          0 < a2 ∧ 0 < b2 ∧
          ∀ i : Fin 5,
            (((P i).1 - cx) ^ 2 * b2 + ((P i).2 - cy) ^ 2 * a2 < a2 * b2) ↔ i ∈ S)) ∧
   ((∀ i : Fin 5, (∑ d : Fin 4, (tier3VectorsS3 i d) ^ 2) = 1) ∧
    (Finset.univ : Finset (Finset (Fin 5))).card = 32 ∧
    (∀ S : Finset (Fin 5),
      ∃ (u : Fin 4 → ℚ) (τ : ℚ),
        Finset.univ.filter (fun i : Fin 5 => τ < ∑ d : Fin 4, u d * tier3VectorsS3 i d) = S) ∧
    (∀ P : Fin 5 → ℝ × ℝ × ℝ,
      ¬ ∀ S : Finset (Fin 5),
        ∃ (c : ℝ × ℝ × ℝ) (R2 : ℝ),
          ∀ i : Fin 5, sqDist3 (P i) c < R2 ↔ i ∈ S)) ∧
   ((Finset.univ.filter (fun S : Finset (Fin 6) =>
       S.card = 2 ∨ (S.card = 3 ∧ (5 : Fin 6) ∉ S))).card = 25 ∧
    (∀ S : Finset (Fin 6), (S.card = 2 ∨ (S.card = 3 ∧ (5 : Fin 6) ∉ S)) →
      ∃ L : Fin 5 → ℚ,
        Finset.univ.filter (fun k : Fin 6 => 0 < simplexCentroidEval L k) = S ∧
        ((5 : Fin 6) ∉ S → simplexCentroidEval L 5 ≤ -2 / 5) ∧
        ((5 : Fin 6) ∈ S → simplexCentroidEval L 5 = 1 / 5)) ∧
    (∀ u : Fin 6 → Fin 4 → ℝ,
      (∀ k : Fin 6, (∑ d : Fin 4, (u k d) ^ 2) = 1) →
      ¬ ∀ S : Finset (Fin 6), (S.card = 2 ∨ (S.card = 3 ∧ (5 : Fin 6) ∉ S)) →
        ∃ (w : Fin 4 → ℝ) (τ : ℝ),
          ∀ k : Fin 6, (τ < ∑ d : Fin 4, w d * u k d) ↔ k ∈ S))) ∧
  ((∀ k : Fin 10,
     (table4MatchingP19_4 k).1.card = 4 ∧
     ∃ (D : ℤ) (c : ℤ × ℤ × ℤ) (M : ℤ),
       0 < D ∧
       0 < M ∧
       Finset.univ.filter (fun i : Fin 19 =>
         sqDist3Z (scalePt3Z D (pointsP19_4 i)) c < M) = (table4MatchingP19_4 k).1) ∧
   (∀ i : Fin 19,
     (∑ k : Fin 10,
       if i ∈ (table4MatchingP19_4 k).1 then (table4MatchingP19_4 k).2 else 0) = 4) ∧
   (((∑ k : Fin 10, (table4MatchingP19_4 k).2 : ℕ) : ℚ) / 4 = 19 / 4) ∧
   (∀ idx : Fin 25, idx ∈ ({4, 19, 20, 23} : Finset (Fin 25)) →
     -631 * (pointsP25_6 idx).1 - 964 * (pointsP25_6 idx).2.1 + 835 * (pointsP25_6 idx).2.2 =
       13040) ∧
   ((2 : ℚ) < 40 / 19 ∧ (40 : ℚ) / 19 < 15 / 7 ∧ (15 : ℚ) / 7 < 54 / 25 ∧
    (54 : ℚ) / 25 = 216 / 100))

/-! ### 4. Pillar 4: Planar `c`-Fat Axis-Parallel Ellipses (`25×25` Microgrid) & Base-`32` Moats -/

/-- Four-letter Base-32 digit map `φ_{32}(a) = 6 a + 2 ∈ {2, 8, 14, 20}` (`§6.3`). -/
def phi32 (a : Fin 4) : ℝ :=
  6 * ((a : ℕ) : ℝ) + 2

/-- Pillar 4 specification (Theorem 1.4: `625`-Microgrid Whole-Cell Containment
and Base-`32` Multiscale Dual Moats). -/
def CFatEllipsesAndDualSpec : Prop :=
  (∀ (Rs a b : ℝ),
    0 < Rs → 0 < a → 0 < b →
    Rs ≤ 4 * a → Rs ≤ 4 * b → a ^ 2 ≤ 4 * b ^ 2 → b ^ 2 ≤ 4 * a ^ 2 →
    ((Rs ^ 2 / 64) * (b ^ 2 + a ^ 2) ≤ (1 / 2 : ℝ) * a ^ 2 * b ^ 2 ∧
     (1 / 2 : ℝ) * a ^ 2 * b ^ 2 < a ^ 2 * b ^ 2) ∧
    (∀ (dx g'y uy δy : ℝ),
      dx ^ 2 ≤ Rs ^ 2 / 64 →
      (49 : ℝ) / 256 * Rs ^ 2 < (uy - δy) ^ 2 - (g'y - δy) ^ 2 →
      dx ^ 2 * b ^ 2 + (g'y - δy) ^ 2 * a ^ 2 <
        (uy - δy) ^ 2 * a ^ 2 - (33 : ℝ) / 256 * Rs ^ 2 * a ^ 2 ∧
      -(33 : ℝ) / 256 * Rs ^ 2 * a ^ 2 < 0) ∧
    (∀ (ux uy δx δy : ℝ),
      |ux| < Rs → |uy| < Rs →
      (ux - δx) ^ 2 * b ^ 2 + (uy - δy) ^ 2 * a ^ 2 < a ^ 2 * b ^ 2 →
      ∃ kx ky : ℤ,
        -12 ≤ kx ∧ kx ≤ 12 ∧ -12 ≤ ky ∧ ky ≤ 12 ∧
        ∀ g'x g'y : ℝ,
          |g'x - (kx : ℝ) / 8 * Rs| ≤ Rs / 16 →
          |g'y - (ky : ℝ) / 8 * Rs| ≤ Rs / 16 →
          (g'x - δx) ^ 2 * b ^ 2 + (g'y - δy) ^ 2 * a ^ 2 < a ^ 2 * b ^ 2)) ∧
  (∀ (h dx dy : ℝ),
    0 < h → |dx| ≤ h / 2 → |dy| ≤ h / 2 →
    dx ^ 2 + dy ^ 2 ≤ h ^ 2 / 4 + h ^ 2 / 4 ∧
    h ^ 2 / 4 + h ^ 2 / 4 = h ^ 2 / 2 ∧
    h ^ 2 / 2 < h ^ 2) ∧
  ((phi32 0 = 2 ∧ phi32 1 = 8 ∧ phi32 2 = 14 ∧ phi32 3 = 20 ∧
    (∀ a b : Fin 4, a ≠ b → 6 ≤ |phi32 a - phi32 b|)) ∧
   (((20 : ℝ) / 31) ^ 2 + ((20 : ℝ) / 31) ^ 2 = 800 / 961 ∧ (800 : ℝ) / 961 < 1) ∧
   (∀ (a b : Fin 4) (j k : ℕ) (tail : ℝ),
     a ≠ b → j < k → |tail| ≤ (20 : ℝ) / 31 →
     5 ≤ |(phi32 a - phi32 b) + tail| * (32 : ℝ) ^ (k - 1 - j) ∧
     (5 : ℝ) ^ 2 = 25 ∧ (1 : ℝ) < 25) ∧
   (∀ (m r : ℕ) (ε S0 X B L : ℝ),
     0 < ε → 0 < S0 →
     (m : ℝ) + 2 ≤ 3 * (r : ℝ) →
     X = (r : ℝ) / (ε * S0) →
     X / 2 ≤ B →
     L ≤ 6 * ((m : ℝ) + 2) →
     ((m : ℝ) + 2) / 12 ≤ ε * B * (S0 / 2) ∧
     (1 : ℝ) / 72 * L ≤ ε * B * (S0 / 2)))

/-! ### 5. Frontier Pillar 5: Complete Continuous Resolution of `H_9 = 6` & `H_{10} = 7` -/

/-- Canonical embedding of an integer lattice point in `ℤ³` into Euclidean `ℝ³`. -/
def embedZ3ToR3 (q : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ :=
  ((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ))

/-- Optimal 9-point configuration `P*_{9,3} ⊂ [-20, 20]³ ⊂ ℤ³` realizing `54` exact `3`-point
open-ball traces with `0 / 126` `3`-ball-free `4`-tuples (`H_9 = 6`; strict general position
`0/0/0` certified by exact integer determinant audit in
`companions/phase2b_h9_threshold_explorer.py`, though `H_N` requires no general position). -/
def pointsP9_3_optimal (i : Fin 9) : ℤ × ℤ × ℤ :=
  match (i : ℕ) with
  | 0 => (2, 12, 1)
  | 1 => (8, -6, -9)
  | 2 => (-2, 6, -4)
  | 3 => (8, 8, 20)
  | 4 => (9, -20, 7)
  | 5 => (4, -5, 2)
  | 6 => (-2, 13, 0)
  | 7 => (9, -7, 5)
  | _ => (-6, -4, -17)

/-- Optimal 10-point configuration `P*_{10,3} ⊂ [-119, 119]³ ⊂ ℤ³` realizing `71` exact `3`-point
open-ball traces with `0 / 210` `3`-ball-free `4`-tuples (`H_{10} = 7`; strict general position
`0/0/0` certified by exact integer determinant audit in
`companions/phase2b_h9_threshold_explorer.py`). -/
def pointsP10_3_optimal (i : Fin 10) : ℤ × ℤ × ℤ :=
  match (i : ℕ) with
  | 0 => (-75, -44, -67)
  | 1 => (44, -69, 75)
  | 2 => (4, -3, -16)
  | 3 => (119, 57, -44)
  | 4 => (31, 15, -14)
  | 5 => (-9, 14, 41)
  | 6 => (15, 80, -42)
  | 7 => (-19, -21, -21)
  | 8 => (-5, 13, 14)
  | _ => (-59, 64, 66)

/-- Frontier specification resolving Open Problem 7.3 (`H_9 = 6`) and extending `H_N = N - 3` to
`N = 10` (`H_{10} = 7`) over continuous open balls in `ℝ³`:
1. **Universal Continuous Upper Bound (`H_N ≤ N - 3` for all `N ≥ 6`)**: Every `N`-point family in
   `ℝ³` admits an `(N - 3)`-point hitting net for all open balls containing `≥ 3` points.
2. **Matching Continuous Lower Bound at `N = 9` (`H_9 ≥ 6`)**: `P*_{9,3}` embeds injectively into
   `ℝ³` and defeats every candidate net of size `≤ 5` via a continuous `3`-point open ball.
3. **Matching Continuous Lower Bound at `N = 10` (`H_{10} ≥ 7`)**: `P*_{10,3}` embeds injectively
   into `ℝ³` and defeats every candidate net of size `≤ 6` via a continuous `3`-point open ball. -/
def CriticalThreeBallSpec : Prop :=
  (∀ (N : ℕ), 6 ≤ N →
    ∀ (P : Fin N → ℝ × ℝ × ℝ),
      ∃ net : Finset (Fin N),
        net.card = N - 3 ∧
        ∀ (c : ℝ × ℝ × ℝ) (R2 : ℝ) (i₀ i₁ i₂ : Fin N),
          i₀ < i₁ → i₁ < i₂ →
          sqDist3 (P i₀) c < R2 → sqDist3 (P i₁) c < R2 → sqDist3 (P i₂) c < R2 →
          ∃ j ∈ net, sqDist3 (P j) c < R2) ∧
  (Function.Injective (fun i : Fin 9 => embedZ3ToR3 (pointsP9_3_optimal i)) ∧
    ∀ net : Finset (Fin 9), net.card ≤ 5 →
      ∃ (c : ℝ × ℝ × ℝ) (R2 : ℝ) (i₀ i₁ i₂ : Fin 9),
        0 < R2 ∧ i₀ < i₁ ∧ i₁ < i₂ ∧
        sqDist3 (embedZ3ToR3 (pointsP9_3_optimal i₀)) c < R2 ∧
        sqDist3 (embedZ3ToR3 (pointsP9_3_optimal i₁)) c < R2 ∧
        sqDist3 (embedZ3ToR3 (pointsP9_3_optimal i₂)) c < R2 ∧
        ∀ j ∈ net, R2 ≤ sqDist3 (embedZ3ToR3 (pointsP9_3_optimal j)) c) ∧
  (Function.Injective (fun i : Fin 10 => embedZ3ToR3 (pointsP10_3_optimal i)) ∧
    ∀ net : Finset (Fin 10), net.card ≤ 6 →
      ∃ (c : ℝ × ℝ × ℝ) (R2 : ℝ) (i₀ i₁ i₂ : Fin 10),
        0 < R2 ∧ i₀ < i₁ ∧ i₁ < i₂ ∧
        sqDist3 (embedZ3ToR3 (pointsP10_3_optimal i₀)) c < R2 ∧
        sqDist3 (embedZ3ToR3 (pointsP10_3_optimal i₁)) c < R2 ∧
        sqDist3 (embedZ3ToR3 (pointsP10_3_optimal i₂)) c < R2 ∧
        ∀ j ∈ net, R2 ≤ sqDist3 (embedZ3ToR3 (pointsP10_3_optimal j)) c)

/-! ### 6. Frontier Pillar 6: Two-Sided Structural Obstructions for Open Problem 7.1 -/

/-- Four-point planar configuration `{(1, 2), (3, 1), (4, -1/2), (2, -5/2)}` in `{x > 0}`
shattered by left-anchored axis-parallel open ellipses (`c_x ≤ 0`) while resisting left-anchored
`3`-sided rectangles `[0, x_max) × (y_min, y_max)`. -/
def obstructionQuad4 (i : Fin 4) : ℚ × ℚ :=
  match (i : ℕ) with
  | 0 => (1, 2)
  | 1 => (3, 1)
  | 2 => (4, -1 / 2)
  | _ => (2, -5 / 2)

/-- Frontier specification formalizing the two-sided structural obstructions surrounding Open
Problem 7.1 (`Ω(ε⁻¹ log log(1/ε))` vs `O(ε⁻¹ log(1/ε))`):
1. **Clifford-Torus `S³` Radial Deficit**: Exact quadratic radial drop `1 - (α c_x + β c_y)` on
   `S¹ × S¹ ⊂ S³` causing strict interior loss whenever `(α, β) ≠ (c_x, c_y)`.
2. **Two-Lens Disconnection in `{x ≥ 0}`**: Left-anchored open ellipses centered at `(-1, 0)`
   disconnect `(E_tall \ E_wide) ∩ {x ≥ 0}` across `{y = 0}` between `(0, 2)` and `(0, -2)`.
3. **Universal `VCdim ≤ 3` vs `VCdim ≥ 4` Slab-Cutting Separation in `{x > 0}`**: No `4`-point
   planar set is shattered by `3`-sided open rectangles `(-∞, x_max) × (y_min, y_max)` (and on
   `obstructionQuad4`, `{(1, 2), (4, -1/2)}` is unrealizable), whereas left-anchored open ellipses
   (`c_x ≤ 0`) shatter all `2⁴ = 16` subsets of `obstructionQuad4` (`VCdim ≥ 4`). -/
def PrimalGapObstructionsSpec : Prop :=
  (∀ α β cx cy : ℝ,
    α ^ 2 + β ^ 2 = 1 → cx ^ 2 + cy ^ 2 = 1 →
    1 - (α * cx + β * cy) = ((α - cx) ^ 2 + (β - cy) ^ 2) / 2 ∧
    ((α ≠ cx ∨ β ≠ cy) → α * cx + β * cy < 1)) ∧
  ((((0 : ℝ) + 1) ^ 2 / 4 + (2 : ℝ) ^ 2 / 9 < 1 ∧
     1 ≤ ((0 : ℝ) + 1) ^ 2 / 16 + (2 : ℝ) ^ 2) ∧
   (((0 : ℝ) + 1) ^ 2 / 4 + (-2 : ℝ) ^ 2 / 9 < 1 ∧
     1 ≤ ((0 : ℝ) + 1) ^ 2 / 16 + (-2 : ℝ) ^ 2) ∧
   (∀ x : ℝ, 0 ≤ x → (x + 1) ^ 2 / 4 < 1 → (x + 1) ^ 2 / 16 < 1)) ∧
  ((∀ i : Fin 4, (0 : ℚ) < (obstructionQuad4 i).1) ∧
   (∀ P : Fin 4 → ℝ × ℝ,
     ¬ ∀ S : Finset (Fin 4),
       ∃ xmax ymin ymax : ℝ,
         ∀ i : Fin 4,
           ((P i).1 < xmax ∧ ymin < (P i).2 ∧ (P i).2 < ymax) ↔ i ∈ S) ∧
   (¬ ∃ xmax ymin ymax : ℝ,
     ((1 : ℝ) < xmax ∧ ymin < 2 ∧ (2 : ℝ) < ymax) ∧
     ((4 : ℝ) < xmax ∧ ymin < -(1 / 2 : ℝ) ∧ -(1 / 2 : ℝ) < ymax) ∧
     ¬ ((3 : ℝ) < xmax ∧ ymin < 1 ∧ (1 : ℝ) < ymax)) ∧
   ((Finset.univ : Finset (Finset (Fin 4))).card = 16 ∧
    ∀ S : Finset (Fin 4),
      ∃ cx cy a2 b2 : ℝ,
        cx ≤ 0 ∧ 0 < a2 ∧ 0 < b2 ∧
        ∀ i : Fin 4,
          ((((obstructionQuad4 i).1 : ℝ) - cx) ^ 2 * b2 +
            (((obstructionQuad4 i).2 : ℝ) - cy) ^ 2 * a2 < a2 * b2) ↔ i ∈ S))

/-! ### 7. Master Contract & Concrete Non-Vacuity Specification -/

/-- Master theorem specification uniting all four manuscript pillars and both Phase 2 frontier
breakthroughs of `Ball3DEpsNet`. -/
def MainTheoremSpec : Prop :=
  SaddleAndScheduleSpec ∧
  PolytopeAndEmptyBallSpec ∧
  SeparationsAndLadderSpec ∧
  CFatEllipsesAndDualSpec ∧
  CriticalThreeBallSpec ∧
  PrimalGapObstructionsSpec

/-- Non-vacuity specification certifying that concrete mathematical witnesses simultaneously
inhabit the `p = 16` schedule, the `n = 5` cyclic `4`-polytope (`5` tetrahedral facets locking
`16 · 5 = 8 · 5 · 2`), `P_{19,4}` full-intersection open balls, and the `25 × 25` microgrid. -/
def NonVacuitySpec : Prop :=
  ∃ (p n : ℕ) (D M : ℤ) (c : ℤ × ℤ × ℤ) (Rs a b : ℝ) (kx ky : ℤ),
    p = 16 ∧
    schedQ p = 272 ∧
    2 * schedL p 0 * (schedQ p - 1) ≤ (schedL p 0 - schedQ p * schedR p 0) ^ 2 ∧
    schedS p 0 1 1 + schedL p 0 * (schedM0 p 1 1 + (schedQ p) ^ 1) ≤ schedN p 0 1 1 ∧
    (p + 5) ^ 2 ≤ (p - 1) * (p + 40) ∧
    n = 5 ∧
    (n - 2).choose 2 + (n - 3) = 5 ∧
    16 * ((n - 2).choose 2 + (n - 3)) = 8 * n * (n - 3) ∧
    0 < D ∧
    0 < M ∧
    Finset.univ.filter (fun i : Fin 19 =>
      sqDist3Z (scalePt3Z D (pointsP19_4 i)) c < M) = (table4MatchingP19_4 0).1 ∧
    0 < Rs ∧ Rs ≤ 4 * a ∧ Rs ≤ 4 * b ∧
    -12 ≤ kx ∧ kx ≤ 12 ∧ -12 ≤ ky ∧ ky ≤ 12 ∧
    (∀ g'x g'y : ℝ,
      |g'x - (kx : ℝ) / 8 * Rs| ≤ Rs / 16 →
      |g'y - (ky : ℝ) / 8 * Rs| ≤ Rs / 16 →
      g'x ^ 2 * b ^ 2 + g'y ^ 2 * a ^ 2 < a ^ 2 * b ^ 2)

end HuaKongLean.Campaigns.Ball3DEpsNet
