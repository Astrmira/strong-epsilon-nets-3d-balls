/-
  半轴表示的轴平行开椭圆。基础层证明局部 625 点网格的刺穿性质、
  有限候选族的贪心构造与二进分桶，以及在重子族可选近极小元时的连续推广。
  实数域上对所有重椭圆的选择引理在分析层 Ellipses 中证明。
  对偶多尺度构造在此仅导出胖度 32ᵈ 与局部分离。
-/
module

public import EpsNets3D.RealSpaceAndR3Universal
public import EpsNets3D.GaussianAndSeparations

@[expose] public section

namespace EpsNets3D

/-! ### 1. 半轴参数化轴平行开椭圆、`c`-fat 判据与二进长宽比分桶仿射重缩放 -/

/-- 以中心 `(cx, cy)` 与正半轴 `(a, b)` 参数化的连续平面轴平行开椭圆（无需平方根，直接表达长短半轴比！） -/
structure SemiAxisEllipse2 (F : Type) [Lean.Grind.Field F] [LT F] where
  cx : F
  cy : F
  a  : F
  b  : F
  a_pos : (0 : F) < a
  b_pos : (0 : F) < b

/-- 点 `p = (x, y)` 位于开椭圆内部：`((x - cx)/a)² + ((y - cy)/b)² < 1` -/
def SemiAxisEllipse2.contains {F : Type} [Lean.Grind.Field F] [LT F]
    (E : SemiAxisEllipse2 F) (p : F × F) : Prop :=
  ((p.1 - E.cx) / E.a) * ((p.1 - E.cx) / E.a) + ((p.2 - E.cy) / E.b) * ((p.2 - E.cy) / E.b) < 1

/-- `c`-fat 轴平行椭圆：长短半轴比落在 `[1/c, c]` 内，即 `a ≤ c * b ∧ b ≤ c * a` -/
def SemiAxisEllipse2.isFat {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    (c : F) (E : SemiAxisEllipse2 F) : Prop :=
  E.a ≤ c * E.b ∧ E.b ≤ c * E.a

/-- `2`-fat 轴平行椭圆 -/
def SemiAxisEllipse2.isTwoFat {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    (E : SemiAxisEllipse2 F) : Prop :=
  E.isFat 2

/-- 最大半轴 `R(E) = max(a, b)` -/
noncomputable def SemiAxisEllipse2.maxAxis {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    (E : SemiAxisEllipse2 F) : F :=
  max2F E.a E.b

theorem SemiAxisEllipse2.maxAxis_pos {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (E : SemiAxisEllipse2 F) : (0 : F) < E.maxAxis := by
  have ha := E.a_pos
  have hle := le_max2F_left E.a E.b
  unfold SemiAxisEllipse2.maxAxis; grind

theorem SemiAxisEllipse2.le_two_axes_of_isTwoFat {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (E : SemiAxisEllipse2 F) (h2 : E.isTwoFat) :
    E.maxAxis ≤ 2 * E.a ∧ E.maxAxis ≤ 2 * E.b := by
  have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  unfold SemiAxisEllipse2.isTwoFat SemiAxisEllipse2.isFat at h2
  unfold SemiAxisEllipse2.maxAxis max2F
  have ha := E.a_pos; have hb := E.b_pos
  split <;> exact ⟨by grind, by grind⟩

/-- 内点坐标偏移严格小于对应半轴与最大半轴：`-(Es.maxAxis) < p_x - cx < Es.maxAxis` -/
theorem SemiAxisEllipse2.coord_offset_lt_maxAxis {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (Es : SemiAxisEllipse2 F) (p : F × F) (hp : Es.contains p) :
    ((p.1 - Es.cx) * (p.1 - Es.cx) < Es.maxAxis * Es.maxAxis) ∧
    ((p.2 - Es.cy) * (p.2 - Es.cy) < Es.maxAxis * Es.maxAxis) := by
  have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  unfold SemiAxisEllipse2.contains at hp
  have ha := Es.a_pos; have hb := Es.b_pos
  have hR_a : Es.a ≤ Es.maxAxis := le_max2F_left Es.a Es.b
  have hR_b : Es.b ≤ Es.maxAxis := le_max2F_right Es.a Es.b
  have sx := sq_nonneg_F ((p.1 - Es.cx) / Es.a)
  have sy := sq_nonneg_F ((p.2 - Es.cy) / Es.b)
  have hx1 : ((p.1 - Es.cx) / Es.a) * ((p.1 - Es.cx) / Es.a) < 1 := by grind
  have hy1 : ((p.2 - Es.cy) / Es.b) * ((p.2 - Es.cy) / Es.b) < 1 := by grind
  have ha2_pos := mul_pos_F ha ha
  have hb2_pos := mul_pos_F hb hb
  have mx := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hx1 ha2_pos
  have my := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hy1 hb2_pos
  have cx_eq : (((p.1 - Es.cx) / Es.a) * ((p.1 - Es.cx) / Es.a)) * (Es.a * Es.a) = (p.1 - Es.cx) * (p.1 - Es.cx) := by grind
  have cy_eq : (((p.2 - Es.cy) / Es.b) * ((p.2 - Es.cy) / Es.b)) * (Es.b * Es.b) = (p.2 - Es.cy) * (p.2 - Es.cy) := by grind
  rw [cx_eq] at mx; rw [cy_eq] at my
  have hRa2 : Es.a * Es.a ≤ Es.maxAxis * Es.maxAxis := by
    have p1 := mul_nonneg_F (show (0 : F) ≤ Es.maxAxis - Es.a by grind) (show (0 : F) ≤ Es.maxAxis + Es.a by grind)
    grind
  have hRb2 : Es.b * Es.b ≤ Es.maxAxis * Es.maxAxis := by
    have p1 := mul_nonneg_F (show (0 : F) ≤ Es.maxAxis - Es.b by grind) (show (0 : F) ≤ Es.maxAxis + Es.b by grind)
    grind
  exact ⟨by grind, by grind⟩

/-- **二进桶重缩放为 `2`-fat 椭圆引理**：
    若椭圆 `E` 的半轴比落在二进桶 `[s, 2*s]`（即 `s * E.b ≤ E.a ∧ E.a ≤ (2*s) * E.b`，`s > 0`），
    则线性变换 `scalePt s (x, y) = (x, s * y)` 将 `E` 精确变为 `2`-fat 椭圆 `scaleEll s E`，且点包含关系双向不变！ -/
def scaleEllY {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (s : F) (hs : (0 : F) < s) (E : SemiAxisEllipse2 F) : SemiAxisEllipse2 F :=
  { cx := E.cx, cy := s * E.cy, a := E.a, b := s * E.b
    a_pos := E.a_pos
    b_pos := mul_pos_F hs E.b_pos }

theorem scaleEllY_isTwoFat_and_iff {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (s : F) (hs : (0 : F) < s) (E : SemiAxisEllipse2 F)
    (h_lo : s * E.b ≤ E.a) (h_hi : E.a ≤ (2 * s) * E.b) :
    (scaleEllY s hs E).isTwoFat ∧
    (∀ p : F × F, (scaleEllY s hs E).contains (p.1, s * p.2) ↔ E.contains p) ∧
    (∀ q : F × F, (scaleEllY s hs E).contains q ↔ E.contains (q.1, q.2 / s)) := by
  have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hb := E.b_pos
  refine ⟨?_, ?_, ?_⟩
  · unfold SemiAxisEllipse2.isTwoFat SemiAxisEllipse2.isFat scaleEllY
    dsimp only
    have hsb_pos := mul_pos_F hs hb
    exact ⟨by grind, by grind⟩
  · intro p
    unfold SemiAxisEllipse2.contains scaleEllY
    dsimp only
    have h_y : (s * p.2 - s * E.cy) / (s * E.b) = (p.2 - E.cy) / E.b := by grind
    rw [h_y]
  · intro q
    unfold SemiAxisEllipse2.contains scaleEllY
    dsimp only
    have h_y : (q.2 - s * E.cy) / (s * E.b) = (q.2 / s - E.cy) / E.b := by grind
    rw [h_y]

/-! ### 2. 无阿基米德假设的有界带最近整数逼近与 `25 × 25 = 625` 微网格刺穿主定理 -/

/-- 对任意自然数上界 `N` 与 `z ∈ [0, N]`（无需阿基米德公理！仅凭有限归纳与线性序），必存在整数 `0 ≤ k ≤ N` 使 `|z - k| ≤ 1/2`！ -/
theorem exists_nearest_nat_in_bandF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] :
    ∀ (N : Nat) (z : F), (0 : F) ≤ z → z ≤ zCast (N : Int) →
      ∃ k : Nat, k ≤ N ∧ (z - zCast (k : Int)) * (z - zCast (k : Int)) ≤ (1 : F) / 4 := by
  intro N
  induction N with
  | zero =>
    intro z hz0 hzN
    have h0 : (zCast ((0 : Nat) : Int) : F) = 0 := by unfold zCast; grind
    rw [h0] at hzN
    have hz_eq : z = 0 := by grind
    refine ⟨0, Nat.le_refl 0, ?_⟩
    rw [hz_eq, h0]
    have h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    have h14 : (0 : F) < (1 : F) / 4 := div_pos_F h1 (by grind)
    grind
  | succ M ih =>
    intro z hz0 hz_succ
    by_cases h_leM : z ≤ zCast (M : Int)
    · obtain ⟨k, hkM, hk_sq⟩ := ih z hz0 h_leM
      exact ⟨k, Nat.le_trans hkM (Nat.le_succ M), hk_sq⟩
    · have h_cast_succ : (zCast ((M + 1 : Nat) : Int) : F) = zCast (M : Int) + 1 := by
        unfold zCast; grind
      rw [h_cast_succ] at hz_succ
      have h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
      by_cases h_mid : z ≤ zCast (M : Int) + (1 : F) / 2
      · refine ⟨M, Nat.le_succ M, ?_⟩
        have h_diff_pos : (0 : F) ≤ z - zCast (M : Int) := by grind
        have h_diff_hi : (1 : F) / 2 - (z - zCast (M : Int)) ≥ 0 := by grind
        have hp := mul_nonneg_F (show (0 : F) ≤ (1 : F) / 2 - (z - zCast (M : Int)) by grind)
                                (show (0 : F) ≤ (1 : F) / 2 + (z - zCast (M : Int)) by grind)
        grind
      · refine ⟨M + 1, Nat.le_refl (M + 1), ?_⟩
        rw [h_cast_succ]
        have hp := mul_nonneg_F (show (0 : F) ≤ (1 : F) / 2 + (z - (zCast (M : Int) + 1)) by grind)
                                (show (0 : F) ≤ (1 : F) / 2 - (z - (zCast (M : Int) + 1)) by grind)
        grind

/-- 平移至对称区间 `[-12, 12]`：对任意 `-12 ≤ z ≤ 12`，存在整数 `-12 ≤ k ≤ 12` 使 `(z - k)² ≤ 1/4`！ -/
theorem exists_nearest_int_band12F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (z : F) (hlo : (-12 : F) ≤ z) (hhi : z ≤ (12 : F)) :
    ∃ k : Int, -12 ≤ k ∧ k ≤ 12 ∧ (z - zCast k) * (z - zCast k) ≤ (1 : F) / 4 := by
  have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h24 : (zCast ((24 : Nat) : Int) : F) = 24 := by unfold zCast; grind
  obtain ⟨m, hm_le, hm_sq⟩ := exists_nearest_nat_in_bandF 24 (z + 12) (by grind) (by rw [h24]; grind)
  refine ⟨(m : Int) - 12, by omega, by omega, ?_⟩
  have h_shift : (zCast ((m : Int) - 12) : F) = zCast (m : Int) - 12 := by unfold zCast; grind
  rw [h_shift]
  have h_eq : z - (zCast (m : Int) - 12) = (z + 12) - zCast (m : Int) := by grind
  rw [h_eq]
  exact hm_sq

/-- **一维 25 格点夹断二分引理**：
    设 `R_* > 0`，`u` 满足 `u² < R_*²`（即 `-R_* < u < R_*`），`Δ ∈ F` 为目标椭圆中心一维相对偏移。
    则必存在整数 `-12 ≤ k ≤ 12`，使格点偏移 `g = (k / 8) * R_*` 满足：
    - **(Near)** `(g - Δ)² ≤ R_*² / 256`；或
    - **(Far)** `(g - Δ)² + R_*² / 4 < (u - Δ)²`！ -/
theorem one_dim_grid25_dichotomyF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (Rs u delta : F) (hRs : (0 : F) < Rs) (hu_sq : u * u < Rs * Rs) :
    ∃ k : Int, -12 ≤ k ∧ k ≤ 12 ∧
      let g := (zCast k / 8) * Rs
      ((g - delta) * (g - delta) ≤ (Rs * Rs) / 256) ∨
      ((g - delta) * (g - delta) + (Rs * Rs) / 4 < (u - delta) * (u - delta)) := by
  have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hu_lt : u < Rs := Classical.byContradiction fun hge => by
    have hp := mul_nonneg_F (show (0 : F) ≤ u - Rs by grind) (show (0 : F) ≤ u + Rs by grind)
    grind
  have hu_gt : -Rs < u := Classical.byContradiction fun hle => by
    have hp := mul_nonneg_F (show (0 : F) ≤ -u - Rs by grind) (show (0 : F) ≤ -u + Rs by grind)
    grind
  let z := (8 * delta) / Rs
  by_cases h_hi : (12 : F) < z
  · -- Far 正侧：取端点 k = 12（即 g = (3/2) * Rs），此时 delta > g 且 u < Rs = g - Rs/2！
    refine ⟨12, by omega, by omega, Or.inr ?_⟩
    have hc12 : (zCast 12 : F) = 12 := by unfold zCast; grind
    rw [hc12]
    have h_d_gt : (12 / 8) * Rs < delta := Classical.byContradiction fun h_not => by
      have hm1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h_hi hRs
      dsimp [z] at hm1
      have hid1 : ((8 * delta) / Rs) * Rs = 8 * delta := by grind
      rw [hid1] at hm1
      have hm2 := mul_nonneg_F (show (0 : F) ≤ 8 by grind) (show (0 : F) ≤ (12 / 8) * Rs - delta by grind)
      have hid2 : 8 * ((12 / 8) * Rs - delta) = 12 * Rs - 8 * delta := by grind
      rw [hid2] at hm2; grind
    -- 令 d1 := delta - (3/2)*Rs > 0，d2 := Rs - u > 0，则 u - delta = -(d1 + d2 + Rs/2)！
    let d1 := delta - (12 / 8) * Rs
    let d2 := Rs - u
    have hd1 : (0 : F) < d1 := by dsimp [d1]; grind
    have hd2 : (0 : F) < d2 := by dsimp [d2]; grind
    have h_diff :
        (u - delta) * (u - delta) - (((12 / 8) * Rs - delta) * ((12 / 8) * Rs - delta) + (Rs * Rs) / 4) =
        d2 * d2 + 2 * d1 * d2 + Rs * (d1 + d2) := by
      dsimp [d1, d2]; grind
    have p1 := mul_pos_F hd2 hd2
    have p2 := mul_pos_F (show (0 : F) < 2 * d1 by grind) hd2
    have p3 := mul_pos_F hRs (show (0 : F) < d1 + d2 by grind)
    grind
  · by_cases h_lo : z < (-12 : F)
    · -- Far 负侧：取端点 k = -12（即 g = -(3/2) * Rs），此时 delta < g 且 u > -Rs = g + Rs/2！
      refine ⟨-12, by omega, by omega, Or.inr ?_⟩
      have hcm12 : (zCast (-12) : F) = -12 := by unfold zCast; grind
      rw [hcm12]
      have h_d_lt : delta < ((-12) / 8) * Rs := Classical.byContradiction fun h_not => by
        have hm1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h_lo hRs
        dsimp [z] at hm1
        have hid1 : ((8 * delta) / Rs) * Rs = 8 * delta := by grind
        rw [hid1] at hm1
        have hm2 := mul_nonneg_F (show (0 : F) ≤ 8 by grind) (show (0 : F) ≤ delta - ((-12) / 8) * Rs by grind)
        have hid2 : 8 * (delta - ((-12) / 8) * Rs) = 8 * delta - (-12) * Rs := by grind
        rw [hid2] at hm2; grind
      let d1 := ((-12) / 8) * Rs - delta
      let d2 := u + Rs
      have hd1 : (0 : F) < d1 := by dsimp [d1]; grind
      have hd2 : (0 : F) < d2 := by dsimp [d2]; grind
      have h_diff :
          (u - delta) * (u - delta) - ((((-12) / 8) * Rs - delta) * (((-12) / 8) * Rs - delta) + (Rs * Rs) / 4) =
          d2 * d2 + 2 * d1 * d2 + Rs * (d1 + d2) := by
        dsimp [d1, d2]; grind
      have p1 := mul_pos_F hd2 hd2
      have p2 := mul_pos_F (show (0 : F) < 2 * d1 by grind) hd2
      have p3 := mul_pos_F hRs (show (0 : F) < d1 + d2 by grind)
      grind
    · -- Near 带内（-12 ≤ z ≤ 12）：取最近整数 k ∈ [-12, 12]，使得 |z - k| ≤ 1/2 => |g - delta| ≤ Rs / 16！
      obtain ⟨k, hk_lo, hk_hi, hk_sq⟩ := exists_nearest_int_band12F z (by grind) (by grind)
      refine ⟨k, hk_lo, hk_hi, Or.inl ?_⟩
      have hRs2 := mul_pos_F hRs hRs
      have h64 : (0 : F) < (Rs * Rs) / 64 := div_pos_F hRs2 (by have : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind)
      have h_id : ((zCast k / 8) * Rs - delta) * ((zCast k / 8) * Rs - delta) =
          ((z - zCast k) * (z - zCast k)) * ((Rs * Rs) / 64) := by
        dsimp [z]; grind
      rw [h_id]
      have hp := mul_nonneg_F (show (0 : F) ≤ (1 : F) / 4 - (z - zCast k) * (z - zCast k) by grind)
                              (show (0 : F) ≤ (Rs * Rs) / 64 by grind)
      grind

/-- `-12` 到 `12` 的显式 25 个整数偏移列表 -/
def offsets25 : List Int :=
  [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

theorem mem_offsets25_of_bounds {k : Int} (hlo : -12 ≤ k) (hhi : k ≤ 12) : k ∈ offsets25 := by
  have : k = -12 ∨ k = -11 ∨ k = -10 ∨ k = -9 ∨ k = -8 ∨ k = -7 ∨ k = -6 ∨ k = -5 ∨ k = -4 ∨
         k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
         k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- 二维笛卡尔网格生成辅助递归函数（零标准库名称依赖） -/
def buildGridRows {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    (cx cy Rs : F) : List Int → List (F × F)
  | [] => []
  | ix :: rest =>
    (offsets25.map (fun iy => (cx + (zCast ix / 8) * Rs, cy + (zCast iy / 8) * Rs))) ++
      buildGridRows cx cy Rs rest

/-- 以基准椭圆 `Es` 为中心、步长 `Es.maxAxis / 8` 的 `25 × 25 = 625` 点局部微网格 -/
noncomputable def microGrid625 {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    (Es : SemiAxisEllipse2 F) : List (F × F) :=
  buildGridRows Es.cx Es.cy Es.maxAxis offsets25

theorem buildGridRows_length {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    (cx cy Rs : F) (xs : List Int) :
    (buildGridRows cx cy Rs xs).length = xs.length * 25 := by
  induction xs with
  | nil => rfl
  | cons ix rest ih =>
    have h25 : offsets25.length = 25 := rfl
    simp [buildGridRows, h25, ih]
    omega

theorem microGrid625_length {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    (Es : SemiAxisEllipse2 F) : (microGrid625 Es).length = 625 := by
  unfold microGrid625
  rw [buildGridRows_length]
  rfl

theorem mem_buildGridRows {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    (cx cy Rs : F) (xs : List Int) {ix iy : Int}
    (hx : ix ∈ xs) (hy : iy ∈ offsets25) :
    (cx + (zCast ix / 8) * Rs, cy + (zCast iy / 8) * Rs) ∈ buildGridRows cx cy Rs xs := by
  induction xs with
  | nil => nomatch hx
  | cons x0 rest ih =>
    simp only [buildGridRows, List.mem_append]
    rcases List.mem_cons.mp hx with rfl | h_tail
    · exact Or.inl (List.mem_map.mpr ⟨iy, hy, rfl⟩)
    · exact Or.inr (ih h_tail)

/-- **定理 32.1a 几何刺穿核心主定理（`25 × 25 = 625` 局部微网格刺穿定理）**：
    设目标椭圆 `E` 为 `2`-fat 椭圆，基准椭圆 `Es` 满足 `Es.maxAxis ≤ 2 * E.maxAxis`（涵盖精确最小半轴 `Es.maxAxis ≤ E.maxAxis`
    以及不可数无限族的 `2`-近似下确界！），且二者存在公共内点 `p`（`Es.contains p ∧ E.contains p`）。
    则 `microGrid625 Es`（恰 625 个点）中**必有一点 `q` 严格刺穿 `E`**！ -/
theorem two_fat_grid625_piercesF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (Es E : SemiAxisEllipse2 F) (p : F × F)
    (h2fat : E.isTwoFat)
    (hR_le : Es.maxAxis ≤ 2 * E.maxAxis)
    (hp_Es : Es.contains p)
    (hp_E : E.contains p) :
    ∃ q ∈ microGrid625 Es, E.contains q := by
  have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  let Rs := Es.maxAxis
  have hRs : (0 : F) < Rs := Es.maxAxis_pos
  obtain ⟨hux_sq, huy_sq⟩ := Es.coord_offset_lt_maxAxis p hp_Es
  obtain ⟨hR_2a, hR_2b⟩ := E.le_two_axes_of_isTwoFat h2fat
  -- 注意 Rs ≤ 2 * E.maxAxis ≤ 4 * E.a 且 Rs ≤ 4 * E.b => Rs² ≤ 16 * a² 且 Rs² ≤ 16 * b²！
  have ha := E.a_pos; have hb := E.b_pos
  have ha2 := mul_pos_F ha ha; have hb2 := mul_pos_F hb hb
  have hRs_4a : Rs * Rs ≤ 16 * (E.a * E.a) := by
    have : Rs ≤ 4 * E.a := by dsimp [Rs]; grind
    have hp := mul_nonneg_F (show (0 : F) ≤ 4 * E.a - Rs by grind) (show (0 : F) ≤ 4 * E.a + Rs by grind)
    grind
  have hRs_4b : Rs * Rs ≤ 16 * (E.b * E.b) := by
    have : Rs ≤ 4 * E.b := by dsimp [Rs]; grind
    have hp := mul_nonneg_F (show (0 : F) ≤ 4 * E.b - Rs by grind) (show (0 : F) ≤ 4 * E.b + Rs by grind)
    grind
  -- 同时由 E.isTwoFat 有 a ≤ 2*b => a² ≤ 4*b² 且 b ≤ 2*a => b² ≤ 4*a²！
  have ha2_4b2 : E.a * E.a ≤ 4 * (E.b * E.b) := by
    unfold SemiAxisEllipse2.isTwoFat SemiAxisEllipse2.isFat at h2fat
    have hp := mul_nonneg_F (show (0 : F) ≤ 2 * E.b - E.a by grind) (show (0 : F) ≤ 2 * E.b + E.a by grind)
    grind
  have hb2_4a2 : E.b * E.b ≤ 4 * (E.a * E.a) := by
    unfold SemiAxisEllipse2.isTwoFat SemiAxisEllipse2.isFat at h2fat
    have hp := mul_nonneg_F (show (0 : F) ≤ 2 * E.a - E.b by grind) (show (0 : F) ≤ 2 * E.a + E.b by grind)
    grind
  let ux := p.1 - Es.cx; let uy := p.2 - Es.cy
  let dx := E.cx - Es.cx; let dy := E.cy - Es.cy
  obtain ⟨ix, hix_lo, hix_hi, h_dich_x⟩ := one_dim_grid25_dichotomyF Rs ux dx hRs hux_sq
  obtain ⟨iy, hiy_lo, hiy_hi, h_dich_y⟩ := one_dim_grid25_dichotomyF Rs uy dy hRs huy_sq
  let gx := (zCast ix / 8) * Rs
  let gy := (zCast iy / 8) * Rs
  let q : F × F := (Es.cx + gx, Es.cy + gy)
  have hq_mem : q ∈ microGrid625 Es :=
    mem_buildGridRows Es.cx Es.cy Rs offsets25 (mem_offsets25_of_bounds hix_lo hix_hi) (mem_offsets25_of_bounds hiy_lo hiy_hi)
  refine ⟨q, hq_mem, ?_⟩
  -- 将椭圆包含条件统一乘以正数 a² * b² 化为无分母整式不等式！
  unfold SemiAxisEllipse2.contains at hp_E ⊢
  have hab2_pos := mul_pos_F ha2 hb2
  have hp_poly : (ux - dx) * (ux - dx) * (E.b * E.b) + (uy - dy) * (uy - dy) * (E.a * E.a) < (E.a * E.a) * (E.b * E.b) := by
    have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hp_E hab2_pos
    have hid : (((p.1 - E.cx) / E.a) * ((p.1 - E.cx) / E.a) + ((p.2 - E.cy) / E.b) * ((p.2 - E.cy) / E.b)) *
               ((E.a * E.a) * (E.b * E.b)) =
               (ux - dx) * (ux - dx) * (E.b * E.b) + (uy - dy) * (uy - dy) * (E.a * E.a) := by
      dsimp [ux, uy, dx, dy]; grind
    rw [hid] at hm; grind
  suffices hq_poly : (gx - dx) * (gx - dx) * (E.b * E.b) + (gy - dy) * (gy - dy) * (E.a * E.a) < (E.a * E.a) * (E.b * E.b) by
    have hid : (((q.1 - E.cx) / E.a) * ((q.1 - E.cx) / E.a) + ((q.2 - E.cy) / E.b) * ((q.2 - E.cy) / E.b)) *
               ((E.a * E.a) * (E.b * E.b)) =
               (gx - dx) * (gx - dx) * (E.b * E.b) + (gy - dy) * (gy - dy) * (E.a * E.a) := by
      dsimp [q, dx, dy]; grind
    apply lt_of_mul_lt_mul_right_pos_F hab2_pos
    rw [hid]; grind
  -- 展开 2 × 2 = 4 种 (Near / Far) 组合：
  have hRs2 := mul_pos_F hRs hRs
  rcases h_dich_x with hx_near | hx_far <;> rcases h_dich_y with hy_near | hy_far
  · -- (1) Near x + Near y：(gx-dx)² ≤ Rs²/256 ≤ a²/16，(gy-dy)² ≤ b²/16 => 和 ≤ (1/16 + 1/16) a²b² = (1/8) a²b² < a²b²！
    have px := mul_nonneg_F (show (0 : F) ≤ (Rs * Rs) / 256 - (gx - dx) * (gx - dx) by dsimp [gx]; grind) (by grind : (0 : F) ≤ E.b * E.b)
    have py := mul_nonneg_F (show (0 : F) ≤ (Rs * Rs) / 256 - (gy - dy) * (gy - dy) by dsimp [gy]; grind) (by grind : (0 : F) ≤ E.a * E.a)
    have bx := mul_nonneg_F (show (0 : F) ≤ 16 * (E.a * E.a) - Rs * Rs by grind) (by grind : (0 : F) ≤ E.b * E.b)
    have by_ := mul_nonneg_F (show (0 : F) ≤ 16 * (E.b * E.b) - Rs * Rs by grind) (by grind : (0 : F) ≤ E.a * E.a)
    grind
  · -- (2) Near x + Far y：Near x 损失 (Rs²/256)*b²，Far y 净赚 (Rs²/4)*a²；由 b² ≤ 4*a² 知 (Rs²/256)*b² ≤ (Rs²/64)*a² < (Rs²/4)*a²！
    have px := mul_nonneg_F (show (0 : F) ≤ (Rs * Rs) / 256 - (gx - dx) * (gx - dx) by dsimp [gx]; grind) (by grind : (0 : F) ≤ E.b * E.b)
    have py := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right (show (gy - dy) * (gy - dy) + (Rs * Rs) / 4 < (uy - dy) * (uy - dy) by dsimp [gy]; exact hy_far) ha2
    have h_ux_nonneg := mul_nonneg_F (sq_nonneg_F (ux - dx)) (by grind : (0 : F) ≤ E.b * E.b)
    have h_cross := mul_nonneg_F (show (0 : F) ≤ Rs * Rs by grind) (show (0 : F) ≤ 4 * (E.a * E.a) - E.b * E.b by grind)
    have h_pos_gain := mul_pos_F hRs2 ha2
    grind
  · -- (3) Far x + Near y：对称地，由 a² ≤ 4*b² 知 (Rs²/256)*a² ≤ (Rs²/64)*b² < (Rs²/4)*b²！
    have px := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right (show (gx - dx) * (gx - dx) + (Rs * Rs) / 4 < (ux - dx) * (ux - dx) by dsimp [gx]; exact hx_far) hb2
    have py := mul_nonneg_F (show (0 : F) ≤ (Rs * Rs) / 256 - (gy - dy) * (gy - dy) by dsimp [gy]; grind) (by grind : (0 : F) ≤ E.a * E.a)
    have h_uy_nonneg := mul_nonneg_F (sq_nonneg_F (uy - dy)) (by grind : (0 : F) ≤ E.a * E.a)
    have h_cross := mul_nonneg_F (show (0 : F) ≤ Rs * Rs by grind) (show (0 : F) ≤ 4 * (E.b * E.b) - E.a * E.a by grind)
    have h_pos_gain := mul_pos_F hRs2 hb2
    grind
  · -- (4) Far x + Far y：两项均严格减小！
    have px := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right (show (gx - dx) * (gx - dx) + (Rs * Rs) / 4 < (ux - dx) * (ux - dx) by dsimp [gx]; exact hx_far) hb2
    have py := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right (show (gy - dy) * (gy - dy) + (Rs * Rs) / 4 < (uy - dy) * (uy - dy) by dsimp [gy]; exact hy_far) ha2
    have gx_pos := mul_pos_F hRs2 hb2
    have gy_pos := mul_pos_F hRs2 ha2
    grind

/-! ### 3. 最小最大半轴贪心剥离归纳算法与定理 32.1a 全局 `O(log(2c) / ε)` 弱 ε-net 定理 -/

attribute [local instance] Classical.propDecidable

/-- 统计有限样本点列表 `pts` 中落入开椭圆 `E` 的点数（允许重数/列表计数） -/
noncomputable def countPtsIn {F : Type} [Lean.Grind.Field F] [LT F]
    (E : SemiAxisEllipse2 F) : List (F × F) → Nat
  | [] => 0
  | p :: ps => (if E.contains p then 1 else 0) + countPtsIn E ps

/-- 删去 `Es` 内部样本点后的列表长度与未命中椭圆点数守恒双核心引理！ -/
theorem filter_out_ellipse_counts {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (Es : SemiAxisEllipse2 F) (pts : List (F × F)) :
    let rem := pts.filter (fun p => !decide (Es.contains p))
    (rem.length + countPtsIn Es pts = pts.length) ∧
    (∀ E : SemiAxisEllipse2 F,
      E.isTwoFat → Es.maxAxis ≤ 2 * E.maxAxis →
      (∀ q ∈ microGrid625 Es, ¬ E.contains q) →
      countPtsIn E rem = countPtsIn E pts) := by
  induction pts with
  | nil =>
    simp [countPtsIn]
  | cons p ps ih =>
    obtain ⟨ih_len, ih_pres⟩ := ih
    dsimp only at ih_len ih_pres ⊢
    by_cases hp : Es.contains p
    · simp only [List.filter, hp, decide_true, Bool.not_true, List.length_cons, countPtsIn, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      intro E h2 hR h_unhit
      -- 关键几何论证：若 E 也包含 p，则 p ∈ Es ∩ E，由 two_fat_grid625_piercesF 知 microGrid625 Es 必命中 E，矛盾！
      have hp_not_E : ¬ E.contains p := fun hpE => by
        obtain ⟨q, hq_in, hqE⟩ := two_fat_grid625_piercesF Es E p h2 hR hp hpE
        exact h_unhit q hq_in hqE
      simp [hp_not_E, ih_pres E h2 hR h_unhit]
    · simp only [List.filter, hp, decide_false, Bool.not_false, List.length_cons, countPtsIn, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      intro E h2 hR h_unhit
      rw [ih_pres E h2 hR h_unhit]

/-- 从非空椭圆列表中选取 `maxAxis` 最小的元素 -/
noncomputable def pickMinMaxAxis {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F]
    (E0 : SemiAxisEllipse2 F) : List (SemiAxisEllipse2 F) → SemiAxisEllipse2 F
  | [] => E0
  | E1 :: rest =>
    let best := pickMinMaxAxis E1 rest
    if E0.maxAxis ≤ best.maxAxis then E0 else best

theorem pickMinMaxAxis_spec {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (E0 : SemiAxisEllipse2 F) (rest : List (SemiAxisEllipse2 F)) :
    let best := pickMinMaxAxis E0 rest
    best ∈ (E0 :: rest) ∧ (∀ E ∈ (E0 :: rest), best.maxAxis ≤ E.maxAxis) := by
  induction rest generalizing E0 with
  | nil =>
    simp [pickMinMaxAxis]
  | cons E1 rs ih =>
    obtain ⟨ih_mem, ih_min⟩ := ih E1
    dsimp only [pickMinMaxAxis]
    by_cases h_le : E0.maxAxis ≤ (pickMinMaxAxis E1 rs).maxAxis
    · simp only [h_le, ↓reduceIte]
      refine ⟨List.mem_cons_self .., ?_⟩
      intro E hE
      rcases List.mem_cons.mp hE with rfl | h_in
      · grind
      · have := ih_min E h_in; grind
    · simp only [h_le, ↓reduceIte]
      refine ⟨List.mem_cons_of_mem E0 ih_mem, ?_⟩
      intro E hE
      rcases List.mem_cons.mp hE with rfl | h_in
      · grind
      · exact ih_min E h_in

/-- `2`-fat 轴平行椭圆的构造性贪心弱网剥离循环（最多运行 `fuel` 轮，当 `fuel = pts.length` 时必穷尽所有重椭圆） -/
noncomputable def greedy2FatLoop {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F]
    (fuel : Nat) (remPts : List (F × F)) (r : Nat) (cands : List (SemiAxisEllipse2 F)) : List (F × F) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    let active := cands.filter (fun E => decide (E.isTwoFat ∧ r ≤ countPtsIn E remPts))
    match active with
    | [] => []
    | E0 :: rest =>
      let Es := pickMinMaxAxis E0 rest
      let remPts' := remPts.filter (fun p => !decide (Es.contains p))
      microGrid625 Es ++ greedy2FatLoop fuel' remPts' r cands

/-- **贪心剥离主归纳健全性与基数定理**：
    只要 `0 < r` 且 `remPts.length ≤ fuel * r + remPts.length`（具体地取 `fuel = remPts.length`），
    `greedy2FatLoop fuel remPts r cands` 输出的弱网 `net` 满足：
    1. **精确基数界**：`net.length ≤ 625 * (remPts.length / r)`；
    2. **100% 命中保证**：`cands` 中每一颗满足 `E.isTwoFat` 且 `r ≤ countPtsIn E remPts` 的椭圆 `E` 均被 `net` 命中！ -/
theorem greedy2FatLoop_sound {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (r : Nat) (hr : 0 < r) (cands : List (SemiAxisEllipse2 F)) :
    ∀ (fuel : Nat) (remPts : List (F × F)),
      remPts.length ≤ fuel →
      let net := greedy2FatLoop fuel remPts r cands
      net.length ≤ 625 * (remPts.length / r) ∧
      (∀ E ∈ cands, E.isTwoFat → r ≤ countPtsIn E remPts → ∃ q ∈ net, E.contains q) := by
  intro fuel
  induction fuel with
  | zero =>
    intro remPts h_fuel
    have h_nil : remPts.length = 0 := by omega
    cases remPts with
    | nil =>
      simp only [greedy2FatLoop, List.length_nil]
      refine ⟨by omega, ?_⟩
      intro E _ _ h_cnt
      simp [countPtsIn] at h_cnt
      omega
    | cons _ _ => simp at h_nil
  | succ fuel' ih =>
    intro remPts h_fuel
    dsimp only [greedy2FatLoop]
    cases h_act : cands.filter (fun E => decide (E.isTwoFat ∧ r ≤ countPtsIn E remPts)) with
    | nil =>
      simp only [List.length_nil, Nat.zero_le, true_and]
      intro E hE_in hE2 hE_cnt
      exfalso
      have h_mem_act : E ∈ cands.filter (fun E => decide (E.isTwoFat ∧ r ≤ countPtsIn E remPts)) := by
        rw [List.mem_filter]
        exact ⟨hE_in, decide_eq_true ⟨hE2, hE_cnt⟩⟩
      rw [h_act] at h_mem_act
      nomatch h_mem_act
    | cons E0 rest =>
      dsimp only
      let Es := pickMinMaxAxis E0 rest
      obtain ⟨hEs_mem_cons, hEs_min⟩ := pickMinMaxAxis_spec E0 rest
      have hEs_in_act : Es ∈ cands.filter (fun E => decide (E.isTwoFat ∧ r ≤ countPtsIn E remPts)) := by
        rw [h_act]; exact hEs_mem_cons
      rw [List.mem_filter] at hEs_in_act
      obtain ⟨_, hEs_prop⟩ := hEs_in_act
      obtain ⟨_, hEs_heavy⟩ := of_decide_eq_true hEs_prop
      let remPts' := remPts.filter (fun p => !decide (Es.contains p))
      obtain ⟨h_len_drop, h_unhit_pres⟩ := filter_out_ellipse_counts Es remPts
      have h_rem_le : remPts'.length + r ≤ remPts.length := by dsimp [remPts']; omega
      have h_fuel' : remPts'.length ≤ fuel' := by omega
      have ih_step := ih remPts' h_fuel'
      dsimp only at ih_step
      obtain ⟨ih_card, ih_hit⟩ := ih_step
      refine ⟨?_, ?_⟩
      · -- 基数界：625 + 625 * (remPts'.length / r) ≤ 625 * (remPts.length / r)！
        rw [List.length_append, microGrid625_length]
        have h_div_step : remPts'.length / r + 1 ≤ remPts.length / r := by
          have h1 : (remPts'.length + r) / r = remPts'.length / r + 1 := Nat.add_div_right remPts'.length hr
          have h2 : (remPts'.length + r) / r ≤ remPts.length / r := Nat.div_le_div_right h_rem_le
          omega
        dsimp [remPts', Es] at ih_card h_div_step
        omega
      · -- 命中保证：若已被 microGrid625 Es 命中则直接完成；否则由 h_unhit_pres 知点数不变，交由归纳假设命中！
        intro E hE_in hE2 hE_cnt
        by_cases h_hit_now : ∃ q ∈ microGrid625 Es, E.contains q
        · obtain ⟨q, hq_in, hqE⟩ := h_hit_now
          exact ⟨q, List.mem_append_left _ hq_in, hqE⟩
        · have h_all_miss : ∀ q ∈ microGrid625 Es, ¬ E.contains q := fun q hq hE_q => h_hit_now ⟨q, hq, hE_q⟩
          have hE_in_cons : E ∈ E0 :: rest := by
            rw [← h_act, List.mem_filter]
            exact ⟨hE_in, decide_eq_true ⟨hE2, hE_cnt⟩⟩
          have h_min_le : Es.maxAxis ≤ E.maxAxis := hEs_min E hE_in_cons
          have h_2le : Es.maxAxis ≤ 2 * E.maxAxis := by
            have := E.maxAxis_pos; grind
          have h_same_cnt : countPtsIn E remPts' = countPtsIn E remPts :=
            h_unhit_pres E hE2 h_2le h_all_miss
          rw [← h_same_cnt] at hE_cnt
          obtain ⟨q, hq_tail, hqE⟩ := ih_hit E hE_in hE2 hE_cnt
          exact ⟨q, List.mem_append_right _ hq_tail, hqE⟩

/-- 单桶重缩放弱网构建器：针对二进桶 `[s, 2*s]`（`s > 0`），将点和候选椭圆缩放至 `2`-fat 空间，求得弱网后再拉回原平面！ -/
noncomputable def buildSingleBucketWeakNet {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (s : F) (hs : (0 : F) < s) (pts : List (F × F)) (r : Nat) (cands : List (SemiAxisEllipse2 F)) : List (F × F) :=
  let ptsScaled := pts.map (fun p => (p.1, s * p.2))
  let candsScaled := (cands.filter (fun E => decide (s * E.b ≤ E.a ∧ E.a ≤ (2 * s) * E.b))).map (scaleEllY s hs)
  (greedy2FatLoop ptsScaled.length ptsScaled r candsScaled).map (fun q => (q.1, q.2 / s))

theorem countPtsIn_scaleEllY {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (s : F) (hs : (0 : F) < s) (E : SemiAxisEllipse2 F) (pts : List (F × F))
    (h_lo : s * E.b ≤ E.a) (h_hi : E.a ≤ (2 * s) * E.b) :
    countPtsIn (scaleEllY s hs E) (pts.map (fun p => (p.1, s * p.2))) = countPtsIn E pts := by
  have h_iff := (scaleEllY_isTwoFat_and_iff s hs E h_lo h_hi).2.1
  induction pts with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, countPtsIn, ih]
    by_cases hp : E.contains p
    · have hp' : (scaleEllY s hs E).contains (p.1, s * p.2) := (h_iff p).mpr hp
      simp [hp, hp']
    · have hp' : ¬ (scaleEllY s hs E).contains (p.1, s * p.2) := fun h => hp ((h_iff p).mp h)
      simp [hp, hp']

theorem buildSingleBucketWeakNet_sound {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (s : F) (hs : (0 : F) < s) (pts : List (F × F)) (r : Nat) (hr : 0 < r) (cands : List (SemiAxisEllipse2 F)) :
    let net := buildSingleBucketWeakNet s hs pts r cands
    net.length ≤ 625 * (pts.length / r) ∧
    (∀ E ∈ cands, s * E.b ≤ E.a → E.a ≤ (2 * s) * E.b → r ≤ countPtsIn E pts → ∃ q ∈ net, E.contains q) := by
  dsimp only [buildSingleBucketWeakNet]
  let ptsScaled := pts.map (fun p => (p.1, s * p.2))
  let candsScaled := (cands.filter (fun E => decide (s * E.b ≤ E.a ∧ E.a ≤ (2 * s) * E.b))).map (scaleEllY s hs)
  have h_pts_len : ptsScaled.length = pts.length := by simp [ptsScaled]
  have h_g := greedy2FatLoop_sound r hr candsScaled ptsScaled.length ptsScaled (Nat.le_refl _)
  dsimp only at h_g
  obtain ⟨h_card, h_hit⟩ := h_g
  refine ⟨by simp only [List.length_map]; rw [h_pts_len] at h_card; exact h_card, ?_⟩
  intro E hE_in h_lo h_hi h_heavy
  obtain ⟨h2fat, _, h_pull_iff⟩ := scaleEllY_isTwoFat_and_iff s hs E h_lo h_hi
  have hE_scaled_in : scaleEllY s hs E ∈ candsScaled := by
    apply List.mem_map.mpr
    refine ⟨E, ?_, rfl⟩
    rw [List.mem_filter]
    exact ⟨hE_in, decide_eq_true ⟨h_lo, h_hi⟩⟩
  have h_cnt_eq := countPtsIn_scaleEllY s hs E pts h_lo h_hi
  obtain ⟨q', hq'_in, hq'_hit⟩ := h_hit (scaleEllY s hs E) hE_scaled_in h2fat (by rw [h_cnt_eq]; exact h_heavy)
  exact ⟨(q'.1, q'.2 / s), List.mem_map.mpr ⟨q', hq'_in, rfl⟩, (h_pull_iff q').mp hq'_hit⟩

/-- 跨 `M` 个二进长宽比桶 `[2^m / c, 2^{m+1} / c]`（`m = 0..M-1`）拼接构建完整 `c`-fat 弱 ε-net！ -/
def pow2F {F : Type} [Lean.Grind.Field F] : Nat → F
  | 0 => 1
  | m + 1 => 2 * pow2F m

theorem pow2F_pos {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (m : Nat) : (0 : F) < pow2F m := by
  induction m with
  | zero => exact Lean.Grind.OrderedRing.zero_lt_one
  | succ m ih =>
    simp only [pow2F]
    have h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    exact mul_pos_F (by grind) ih

/-- 有限二进桶覆盖引理：若 `c > 0` 且 `c * c ≤ 2^M`，则任意满足 `(1/c)*b ≤ a ≤ c*b`（即 `b ≤ c*a ∧ a ≤ c*b`）的正数对 `(a, b)`
    必落入某一个二进桶 `m < M`：`((2^m / c) * b ≤ a) ∧ (a ≤ (2 * (2^m / c)) * b)`！ -/
theorem dyadic_buckets_cover_cfat {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (c a b : F) (hc : (0 : F) < c) (_ha : (0 : F) < a) (_hb : (0 : F) < b) :
    ∀ (M : Nat), (0 : Nat) < M → b ≤ c * a → c * a ≤ pow2F M * b →
      ∃ m : Nat, m < M ∧ (pow2F m / c) * b ≤ a ∧ a ≤ (2 * (pow2F m / c)) * b := by
  have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  intro M
  induction M with
  | zero => intro h; omega
  | succ M' ih =>
    intro _ h_lo h_hi
    cases M' with
    | zero =>
      refine ⟨0, by omega, ?_, ?_⟩
      · simp only [pow2F]
        exact Classical.byContradiction fun h_not => by
          have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left (show a < (1 / c) * b by grind) hc
          have hid : c * ((1 / c) * b) = b := by grind
          rw [hid] at hm; grind
      · have h_p1 : (pow2F 1 : F) = 2 := by simp [pow2F]; grind
        rw [h_p1] at h_hi
        simp only [pow2F]
        exact Classical.byContradiction fun h_not => by
          have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left (show (2 * (1 / c)) * b < a by grind) hc
          have hid : c * ((2 * (1 / c)) * b) = 2 * b := by grind
          rw [hid] at hm; grind
    | succ K =>
      by_cases h_sub : c * a ≤ pow2F (K + 1) * b
      · obtain ⟨m, hm_lt, hm_lo, hm_hi⟩ := ih (by omega) h_lo h_sub
        exact ⟨m, by omega, hm_lo, hm_hi⟩
      · refine ⟨K + 1, by omega, ?_, ?_⟩
        · exact Classical.byContradiction fun h_not => by
            have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left (show a < (pow2F (K + 1) / c) * b by grind) hc
            have hid : c * ((pow2F (K + 1) / c) * b) = pow2F (K + 1) * b := by grind
            rw [hid] at hm; grind
        · have h_step : (pow2F (K + 1 + 1) : F) = 2 * pow2F (K + 1) := rfl
          rw [h_step] at h_hi
          exact Classical.byContradiction fun h_not => by
            have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left (show (2 * (pow2F (K + 1) / c)) * b < a by grind) hc
            have hid : c * ((2 * (pow2F (K + 1) / c)) * b) = (2 * pow2F (K + 1)) * b := by grind
            rw [hid] at hm; grind

noncomputable def buildCFatWeakNetAux {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (c : F) (hc : (0 : F) < c) (pts : List (F × F)) (r : Nat) (cands : List (SemiAxisEllipse2 F)) : Nat → List (F × F)
  | 0 => []
  | m + 1 =>
    buildCFatWeakNetAux c hc pts r cands m ++
      buildSingleBucketWeakNet (pow2F m / c) (div_pos_F (pow2F_pos m) hc) pts r cands

/-- **定理 32.1a（`c`-fat 轴平行开椭圆构造性 `O(log(2c) / ε)` 弱 ε-net 主定理）**：
    对任意 `c ≥ 1` 与满足 `c² ≤ 2^M`（即 `M = ⌈2 log_2 c⌉ = O(log(2c))`，`M ≥ 1`）的桶数 `M`，
    任意样本点列表 `pts`（长度 `n`）与阈值 `r ≥ 1`（对应 `r = ⌈ε n⌉`，故 `n / r ≤ ⌊1 / ε⌋`）：
    显式构造的点集 `net = buildCFatWeakNetAux c hc pts r cands M` 满足：
    1. **线性弱网规模**：`net.length ≤ 625 * M * (pts.length / r)`；
    2. **全命中保证**：`cands` 中每一颗满足 `E.isFat c` 且含至少 `r` 个样本点的 `c`-fat 开椭圆均被 `net` 严格刺穿！ -/
theorem construct_cfat_weak_net_mainF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (c : F) (hc : (1 : F) ≤ c) (M : Nat) (hM : 0 < M) (hc2_le : c * c ≤ pow2F M)
    (pts : List (F × F)) (r : Nat) (hr : 0 < r) (cands : List (SemiAxisEllipse2 F)) :
    let hc_pos : (0 : F) < c := by have : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
    let net := buildCFatWeakNetAux c hc_pos pts r cands M
    net.length ≤ 625 * M * (pts.length / r) ∧
    (∀ E ∈ cands, E.isFat c → r ≤ countPtsIn E pts → ∃ q ∈ net, E.contains q) := by
  have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hc_pos : (0 : F) < c := by grind
  dsimp only
  -- 先证长度归纳界与单桶包含性
  have h_len_ind : ∀ K : Nat, (buildCFatWeakNetAux c hc_pos pts r cands K).length ≤ 625 * K * (pts.length / r) := by
    intro K
    induction K with
    | zero => simp [buildCFatWeakNetAux]
    | succ K' ih =>
      simp only [buildCFatWeakNetAux, List.length_append]
      have h_b := (buildSingleBucketWeakNet_sound (pow2F K' / c) (div_pos_F (pow2F_pos K') hc_pos) pts r hr cands).1
      have h_distr : 625 * (K' + 1) * (pts.length / r) = 625 * K' * (pts.length / r) + 625 * (pts.length / r) := by grind
      omega
  have h_mem_bucket : ∀ (K m : Nat) (q : F × F), m < K →
      q ∈ buildSingleBucketWeakNet (pow2F m / c) (div_pos_F (pow2F_pos m) hc_pos) pts r cands →
      q ∈ buildCFatWeakNetAux c hc_pos pts r cands K := by
    intro K
    induction K with
    | zero => intro _ _ hlt; omega
    | succ K' ih =>
      intro m q hlt hq
      simp only [buildCFatWeakNetAux, List.mem_append]
      by_cases hm_eq : m = K'
      · subst hm_eq; exact Or.inr hq
      · exact Or.inl (ih m q (by omega) hq)
  refine ⟨h_len_ind M, ?_⟩
  intro E hE_in hE_fat hE_heavy
  unfold SemiAxisEllipse2.isFat at hE_fat
  have ha := E.a_pos; have hb := E.b_pos
  -- E.a ≤ c * E.b => c * E.a ≤ (c * c) * E.b ≤ pow2F M * E.b！
  have h_ca_le : c * E.a ≤ pow2F M * E.b := by
    have p1 := mul_nonneg_F (show (0 : F) ≤ c by grind) (show (0 : F) ≤ c * E.b - E.a by grind)
    have p2 := mul_nonneg_F (show (0 : F) ≤ pow2F M - c * c by grind) (show (0 : F) ≤ E.b by grind)
    grind
  obtain ⟨m, hm_lt, hm_lo, hm_hi⟩ := dyadic_buckets_cover_cfat c E.a E.b hc_pos ha hb M hM hE_fat.2 h_ca_le
  obtain ⟨_, h_hit_b⟩ := buildSingleBucketWeakNet_sound (pow2F m / c) (div_pos_F (pow2F_pos m) hc_pos) pts r hr cands
  obtain ⟨q, hq_in_b, hqE⟩ := h_hit_b E hE_in hm_lo hm_hi hE_heavy
  exact ⟨q, h_mem_bucket M m q hm_lt hq_in_b, hqE⟩

/-- 对当前重椭圆族选取二近似最小半轴之后，贪心剥离输出弱网。实数域的选取引理由分析模块给出。 -/
theorem uncountable_2fat_weak_net_existsF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (r : Nat) (hr : 0 < r)
    (mathcalF : SemiAxisEllipse2 F → Prop)
    (h_all_2fat : ∀ E, mathcalF E → E.isTwoFat)
    (h_approx_min : ∀ ps : List (F × F), ps.Nodup →
      (∃ E, mathcalF E ∧ r ≤ countPtsIn E ps) →
      ∃ Es, (mathcalF Es ∧ r ≤ countPtsIn Es ps) ∧
        ∀ E, (mathcalF E ∧ r ≤ countPtsIn E ps) → Es.maxAxis ≤ 2 * E.maxAxis) :
    ∀ (fuel : Nat) (remPts : List (F × F)),
      remPts.Nodup → remPts.length ≤ fuel →
      ∃ net : List (F × F),
        net.length ≤ 625 * (remPts.length / r) ∧
        (∀ E, mathcalF E → r ≤ countPtsIn E remPts → ∃ q ∈ net, E.contains q) := by
  intro fuel
  induction fuel with
  | zero =>
    intro remPts h_distinct h_fuel
    cases remPts with
    | nil =>
      refine ⟨[], by simp, ?_⟩
      intro E _ h_cnt; simp [countPtsIn] at h_cnt; omega
    | cons _ _ => simp at h_fuel
  | succ fuel' ih =>
    intro remPts h_distinct h_fuel
    let P_act : SemiAxisEllipse2 F → Prop := fun E => mathcalF E ∧ r ≤ countPtsIn E remPts
    by_cases h_ex : ∃ E, P_act E
    · obtain ⟨Es, ⟨hEs_F, hEs_cnt⟩, hEs_min2⟩ := h_approx_min remPts h_distinct h_ex
      let remPts' := remPts.filter (fun p => !decide (Es.contains p))
      obtain ⟨h_len_drop, h_unhit_pres⟩ := filter_out_ellipse_counts Es remPts
      have h_rem_le : remPts'.length + r ≤ remPts.length := by dsimp [remPts']; omega
      obtain ⟨tailNet, h_tail_len, h_tail_hit⟩ := ih remPts' (List.Pairwise.filter _ h_distinct) (by omega)
      refine ⟨microGrid625 Es ++ tailNet, ?_, ?_⟩
      · rw [List.length_append, microGrid625_length]
        have h1 : (remPts'.length + r) / r = remPts'.length / r + 1 := Nat.add_div_right remPts'.length hr
        have h2 : (remPts'.length + r) / r ≤ remPts.length / r := Nat.div_le_div_right h_rem_le
        omega
      · intro E hEF hE_cnt
        by_cases h_now : ∃ q ∈ microGrid625 Es, E.contains q
        · obtain ⟨q, hq, hEq⟩ := h_now
          exact ⟨q, List.mem_append_left _ hq, hEq⟩
        · have h_miss : ∀ q ∈ microGrid625 Es, ¬ E.contains q := fun q hq hEq => h_now ⟨q, hq, hEq⟩
          have h_2le : Es.maxAxis ≤ 2 * E.maxAxis := hEs_min2 E ⟨hEF, hE_cnt⟩
          have h_same := h_unhit_pres E (h_all_2fat E hEF) h_2le h_miss
          rw [← h_same] at hE_cnt
          obtain ⟨q, hq_t, hEq⟩ := h_tail_hit E hEF hE_cnt
          exact ⟨q, List.mem_append_right _ hq_t, hEq⟩
    · refine ⟨[], by simp, ?_⟩
      intro E hEF hE_cnt
      exact False.elim (h_ex ⟨E, hEF, hE_cnt⟩)

/-! ### 4. 定理 32.1b：基数 `32` 多尺度对偶护城河的 `32^d`-fat 长宽比上界与护城河严格隔离定理 -/

/-- 基数 `32` 第 `k` 层（`k ≤ d`）对偶护城河开椭圆：水平半轴 `32^{d-k}`，竖直半轴 `1`，严格属于 `32^d`-fat 椭圆族！
    且对目标区间内点（`|x - x0| ≤ 32^{d-k}/2` 且 `|y - y0| ≤ 1/2`）恒严格包含，
    对护城河外点（`|x - x0| ≥ (31/2) * 32^{d-k-1}` 且当半轴取 `(3/4)*32^{d-k}`？更精确：水平半轴取 `a = 32^{d-k}`，
    内点偏移 `|dx| ≤ (1/2) * 32^{d-k}, |dy| ≤ 1/2` => `(1/2)² + (1/2)² = 1/2 < 1`；
    护城河外点偏移 `|dx| ≥ 15 * 32^{d-k-1}` 时取水平半轴 `a = 4 * 32^{d-k-1}`：
    内点 `|dx| ≤ 32^{d-k-1}` => `(1/4)² + (1/2)² = 5/16 < 1`，外点 `|dx| ≥ 15 * 32^{d-k-1} > 4 * 32^{d-k-1}` => `(15/4)² = 225/16 > 1`！） -/
def pow32F {F : Type} [Lean.Grind.Field F] : Nat → F
  | 0 => 1
  | m + 1 => 32 * pow32F m

theorem pow32F_ge_one {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (m : Nat) : (1 : F) ≤ pow32F m := by
  induction m with
  | zero => simp [pow32F]
  | succ m ih =>
    simp only [pow32F]
    have h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind

theorem pow32F_mono {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {m d : Nat} (h : m ≤ d) : (pow32F m : F) ≤ pow32F d := by
  have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  induction h with
  | refl => grind
  | @step k _ ih =>
    change (pow32F m : F) ≤ 32 * pow32F k
    have hk1 := pow32F_ge_one (F := F) k
    grind

/-- **定理 32.1b 基数 32 多尺度护城河椭圆长宽比 `≤ 32^d` 与内外严格分离几何核定理** -/
theorem base32_dual_moat_fatness_and_separationF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (d k : Nat) (hk : k < d) (cx cy : F) :
    let W := pow32F (d - 1 - k)
    have hW_pos : (0 : F) < W := by
      have _h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
      have := pow32F_ge_one (F := F) (d - 1 - k); dsimp [W]; grind
    let E : SemiAxisEllipse2 F :=
      { cx := cx, cy := cy, a := 4 * W, b := 1
        a_pos := by have : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
        b_pos := Lean.Grind.OrderedRing.zero_lt_one }
    E.isFat (pow32F d) ∧
    (∀ p : F × F,
      (p.1 - cx) * (p.1 - cx) ≤ W * W →
      (p.2 - cy) * (p.2 - cy) ≤ (1 : F) / 4 →
      E.contains p) ∧
    (∀ p : F × F,
      (15 * W) * (15 * W) ≤ (p.1 - cx) * (p.1 - cx) →
      ¬ E.contains p) := by
  have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  let W : F := pow32F (d - 1 - k)
  have hW_ge1 : (1 : F) ≤ W := pow32F_ge_one (d - 1 - k)
  have hW_pos : (0 : F) < W := by grind
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · -- 4 * 32^{d-1-k} ≤ 32 * 32^{d-1-k} = 32^{d-k} ≤ 32^d，且 1 ≤ 4 * W ≤ 32^d * (4 * W)！
    unfold SemiAxisEllipse2.isFat
    dsimp only
    have h_succ : 32 * W = pow32F (d - k) := by
      have : d - k = (d - 1 - k) + 1 := by omega
      rw [this]; rfl
    have h_le_d : (pow32F (d - k) : F) ≤ pow32F d := pow32F_mono (by omega)
    have hd_ge1 : (1 : F) ≤ pow32F d := pow32F_ge_one d
    have hp := mul_nonneg_F (show (0 : F) ≤ pow32F d - 1 by grind) (show (0 : F) ≤ 4 * W - 1 by grind)
    exact ⟨by grind, by grind⟩
  · -- 内点：((p_x - cx)/(4W))² + (p_y - cy)² ≤ 1/16 + 1/4 = 5/16 < 1！
    intro p hx hy
    unfold SemiAxisEllipse2.contains; dsimp only
    have hW2 := mul_pos_F hW_pos hW_pos
    have hx_id : ((p.1 - cx) / (4 * W)) * ((p.1 - cx) / (4 * W)) * (16 * (W * W)) = (p.1 - cx) * (p.1 - cx) := by
      dsimp [W] at hW_pos ⊢; grind
    have hx_bound : ((p.1 - cx) / (4 * W)) * ((p.1 - cx) / (4 * W)) ≤ (1 : F) / 16 := by
      apply le_div_of_mul_le_pos_F (by grind : (0 : F) < 16)
      exact Classical.byContradiction fun h_gt => by
        have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right
          (show (1 : F) < ((p.1 - cx) / (4 * W)) * ((p.1 - cx) / (4 * W)) * 16 by grind) hW2
        grind
    grind
  · -- 护城河外点：((p_x - cx)/(4W))² ≥ (15/4)² = 225/16 > 1！
    intro p hx h_in
    unfold SemiAxisEllipse2.contains at h_in; dsimp only at h_in
    have hW2 := mul_pos_F hW_pos hW_pos
    have sy := sq_nonneg_F ((p.2 - cy) / 1)
    have hx_lt1 : ((p.1 - cx) / (4 * W)) * ((p.1 - cx) / (4 * W)) < 1 := by grind
    have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hx_lt1 (show (0 : F) < 16 * (W * W) by grind)
    have hx_id : ((p.1 - cx) / (4 * W)) * ((p.1 - cx) / (4 * W)) * (16 * (W * W)) = (p.1 - cx) * (p.1 - cx) := by
      dsimp [W] at hW_pos ⊢; grind
    rw [hx_id] at hm
    grind

end EpsNets3D
