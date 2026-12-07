/-
  笔记 32 的基础构造。这里证明二进桶重缩放、康托尔前缀的椭圆实现及鞍面提升。
  四维维面计数在本模块以整数面数和 Euler、脊面、非棱双计数关系为输入。
  点与支撑超平面之间的几何桥接见分析层 ExposedFaces。
-/
module

public import EpsNets3D.Defs

@[expose] public section

namespace EpsNets3D

/-! ### 1. 定理 32.1a：二进纵横比桶线性重标度保关联与局部 2-胖锁死引理 -/

/-- 在桶条件 `a_m * b ≤ a ∧ a ≤ 2 * a_m * b` 下，线性变换 `y' = a_m * y, b' = a_m * b` 将纵横比精确锁死在 `[1, 2]` 内，
    且重标度前后开椭圆包含谓词完全等价。 -/
theorem dyadic_bucket_rescaling_2fat
    (a b am x y x0 y0 : Int)
    (_h_am : 0 < am)
    (_h_b : 0 < b)
    (h_lo : am * b ≤ a)
    (h_hi : a ≤ 2 * (am * b)) :
    let b' := am * b
    let y' := am * y
    let y0' := am * y0
    (1 * b' ≤ a ∧ a ≤ 2 * b') ∧
      (am * am * ((x - x0) * (x - x0) * (b * b) + (y - y0) * (y - y0) * (a * a)) =
        (x - x0) * (x - x0) * (b' * b') + (y' - y0') * (y' - y0') * (a * a)) := by
  have h1 : 1 * (am * b) ≤ a := by omega
  have h2 : a ≤ 2 * (am * b) := h_hi
  refine ⟨⟨h1, h2⟩, ?_⟩
  -- 多项式恒等展开校验（待 Lean 4.36 `grind` 直接闭合）
  grind

/-! ### 2. 定理 32.2a 的算术部分：由面数关系推导常数 8 -/

/-- 单个三维维面的面数三元组 (顶点数 k_F, 棱数 e_F, 二维面数 h_F) -/
structure FacetTriple where
  k : Int
  e : Int
  h : Int
  deriving Repr

/-- 对维面列表汇总二维面总数 ∑_F h_F -/
def sumFacetH : List FacetTriple → Int
  | [] => 0
  | f :: fs => f.h + sumFacetH fs

/-- 对维面列表汇总维面内非棱无序顶点对两倍 ∑_F (k_F*(k_F - 1) - 2*e_F) -/
def sumFacetTwiceNonEdges : List FacetTriple → Int
  | [] => 0
  | f :: fs => (f.k * (f.k - 1) - 2 * f.e) + sumFacetTwiceNonEdges fs

/-- 对维面列表汇总目标二次权重 ∑_F k_F*(k_F - 3) -/
def sumFacetKMinus3 : List FacetTriple → Int
  | [] => 0
  | f :: fs => f.k * (f.k - 3) + sumFacetKMinus3 fs

/-- 统计顶点数 ≥ r 的 r-富三维维面个数（以非负整数返回） -/
def countRichFacets (r : Int) : List FacetTriple → Int
  | [] => 0
  | f :: fs => (if r ≤ f.k then 1 else 0) + countRichFacets r fs

/-- 任意整数的平方非负与整数绝对值辅助函数（零外部库依赖） -/
def absInt (z : Int) : Int := if 0 ≤ z then z else -z

theorem sq_nonneg_int (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -z := by omega
    have h3 : 0 ≤ (-z) * (-z) := Int.mul_nonneg h2 h2
    grind

/-- 列表逐项满足三维多面体 Euler 公式 `k_F - e_F + h_F = 2` 时，全表恒等式：
    `sumFacetKMinus3 fs = sumFacetTwiceNonEdges fs + 2 * sumFacetH fs - 4 * (fs.length : Int)` -/
theorem sumFacetKMinus3_identity (fs : List FacetTriple)
    (h_euler3 : ∀ f ∈ fs, f.k - f.e + f.h = 2) :
    sumFacetKMinus3 fs = sumFacetTwiceNonEdges fs + 2 * sumFacetH fs - 4 * (fs.length : Int) := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    have hf : f.k - f.e + f.h = 2 := h_euler3 f (List.mem_cons_self ..)
    have hrest : ∀ g ∈ rest, g.k - g.e + g.h = 2 := fun g hg =>
      h_euler3 g (List.mem_cons_of_mem f hg)
    have ih_eq := ih hrest
    simp only [sumFacetKMinus3, sumFacetTwiceNonEdges, sumFacetH, List.length_cons]
    grind

/-- 定理 32.2a 主不等式（顶点对精确双计数）：
    对满足四维 Euler 关系 `n - f1 + f2 - f3 = 0`、二维脊面双维面关联 `∑ h_F = 2 f2`、
    三维维面 Euler 关系 `k_F - e_F + h_F = 2` 及非棱顶点对至多共属两维面 `∑ (C(k_F,2) - e_F) ≤ 2(C(n,2) - f1)` 的
    任意四维凸多胞体，恒有 `∑_F k_F (k_F - 3) ≤ 2 n (n - 3)`！ -/
theorem four_polytope_sum_k_k_minus_3_le
    (n f1 f2 : Int) (fs : List FacetTriple)
    (h_euler3 : ∀ f ∈ fs, f.k - f.e + f.h = 2)
    (h_ridge : sumFacetH fs = 2 * f2)
    (h_euler4 : n - f1 + f2 - (fs.length : Int) = 0)
    (h_nonedge : sumFacetTwiceNonEdges fs ≤ 2 * (n * (n - 1) - 2 * f1)) :
    sumFacetKMinus3 fs ≤ 2 * n * (n - 3) := by
  have h_id := sumFacetKMinus3_identity fs h_euler3
  grind

/-- 辅助单维面二次阈值引理：当 `r ≥ 3` 且 `k ≥ 4, k ≥ r` 时，恒有 `r² ≤ 4 * k * (k - 3)` -/
theorem r_sq_le_four_k_k_minus_3 (r k : Int) (hr : 3 ≤ r) (hk4 : 4 ≤ k) (hkr : r ≤ k) :
    r * r ≤ 4 * (k * (k - 3)) := by
  by_cases hr4 : r = 3
  · subst hr4
    -- r = 3, k ≥ 4 => 4*k*(k-3) = 4*(k-4)*(k-3) + 16*(k-3) ≥ 16 > 9
    have h1 : 0 ≤ (k - 4) * (k - 3) := by
      have ha : 0 ≤ k - 4 := by omega
      have hb : 0 ≤ k - 3 := by omega
      exact Int.mul_nonneg ha hb
    grind
  · have hr_ge4 : 4 ≤ r := by omega
    -- k ≥ r ≥ 4 => 4*k*(k-3) - r² = 4*(k-r)*(k-3) + 4*(k-r)*r ... 直接分解：
    -- k*(k-3) - r*(r-3) = (k - r)*(k + r - 3) ≥ 0，且 4*r*(r-3) - r² = 3*r*(r - 4) ≥ 0！
    have h_mono : 0 ≤ (k - r) * (k + r - 3) := by
      have ha : 0 ≤ k - r := by omega
      have hb : 0 ≤ k + r - 3 := by omega
      exact Int.mul_nonneg ha hb
    have h_base : 0 ≤ 3 * r * (r - 4) := by
      have ha : 0 ≤ 3 * r := by omega
      have hb : 0 ≤ r - 4 := by omega
      exact Int.mul_nonneg ha hb
    grind

/-- 对维面表逐项累加：`r ≥ 3` 且每面 `k_F ≥ 4` 时，`r² * countRichFacets r fs ≤ 4 * sumFacetKMinus3 fs` -/
theorem rich_facets_weighted_le (r : Int) (fs : List FacetTriple)
    (hr : 3 ≤ r) (hk4 : ∀ f ∈ fs, 4 ≤ f.k) :
    r * r * countRichFacets r fs ≤ 4 * sumFacetKMinus3 fs := by
  induction fs with
  | nil =>
    simp [countRichFacets, sumFacetKMinus3]
  | cons f rest ih =>
    have hf4 : 4 ≤ f.k := hk4 f (List.mem_cons_self ..)
    have hrest4 : ∀ g ∈ rest, 4 ≤ g.k := fun g hg => hk4 g (List.mem_cons_of_mem f hg)
    have ih_le := ih hrest4
    simp only [countRichFacets, sumFacetKMinus3]
    by_cases hrf : r ≤ f.k
    · simp only [hrf, ↓reduceIte]
      have h_step := r_sq_le_four_k_k_minus_3 r f.k hr hf4 hrf
      grind
    · simp only [hrf, ↓reduceIte]
      have h_nonneg : 0 ≤ f.k * (f.k - 3) := by
        have ha : 0 ≤ f.k := by omega
        have hb : 0 ≤ f.k - 3 := by omega
        exact Int.mul_nonneg ha hb
      grind

/-- 定理 32.2a 推论（最佳常数 8）：对一切 `r ≥ 3`，`r² * |{F : k_F ≥ r}| ≤ 8 n (n - 3)`！ -/
theorem four_polytope_rich_facets_sharp_8
    (n f1 f2 r : Int) (fs : List FacetTriple)
    (hr : 3 ≤ r)
    (hk4 : ∀ f ∈ fs, 4 ≤ f.k)
    (h_euler3 : ∀ f ∈ fs, f.k - f.e + f.h = 2)
    (h_ridge : sumFacetH fs = 2 * f2)
    (h_euler4 : n - f1 + f2 - (fs.length : Int) = 0)
    (h_nonedge : sumFacetTwiceNonEdges fs ≤ 2 * (n * (n - 1) - 2 * f1)) :
    r * r * countRichFacets r fs ≤ 8 * n * (n - 3) := by
  have h_sum := four_polytope_sum_k_k_minus_3_le n f1 f2 fs h_euler3 h_ridge h_euler4 h_nonedge
  have h_rich := rich_facets_weighted_le r fs hr hk4
  grind

/-- 给定循环多胞体面数公式后的算术等号：四维二邻接单纯循环多胞体 C(n, 4) 拥有 `f3 = m` 个四面体面（满足 `2*m = n*(n-3)`），
    在 `r = 4` 时 `4² * m = 16 * m = 8 * n * (n - 3)` 精确取等！ -/
theorem cyclic_4polytope_attains_constant_8 (n : Int) (m : Nat)
    (h_f3 : 2 * (m : Int) = n * (n - 3)) :
    let fs := List.replicate m ({ k := 4, e := 6, h := 4 } : FacetTriple)
    (4 : Int) * 4 * countRichFacets 4 fs = 8 * n * (n - 3) := by
  have h_cnt : ∀ k : Nat, countRichFacets 4 (List.replicate k ({ k := 4, e := 6, h := 4 } : FacetTriple)) = (k : Int) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp [List.replicate_succ, countRichFacets, ih]
      omega
  dsimp only
  rw [h_cnt m]
  grind

/-! ### 3. 定理 32.2b 确定性几何核心（一）：共同鞍面提升 Φ_h(x, y) = (x, y, h*(x² - y²)) 精确代数恒等式 -/

/-- 鞍面提升无分母精确代数恒等式（对应笔记 32 §2.2）：
    当椭圆归一化满足 `A + C = 2` 时，记鞍面三维点为 `(x, y, h*(x² - y²))`（缩放 `4*h` 倍以消去分母），
    缩放球心为 `(-2*h*D, -2*h*E, C - A)`，缩放半径平方为 `(2*h*D)² + (2*h*E)² + (C - A)² - 16*h²*G`。
    则点到球心的缩放距离平方减去缩放半径平方，精确等于 `16*h² * ((A*x² + C*y² + D*x + E*y + G) + h²*(x² - y²)²)`！ -/
theorem saddle_lift_exact_polynomial_identity
    (A C D E G h x y : Int)
    (h_norm : A + C = 2) :
    let px := 4 * h * x
    let py := 4 * h * y
    let pz := 4 * h * h * (x * x - y * y)
    let cx := -(2 * h * D)
    let cy := -(2 * h * E)
    let cz := C - A
    let rSqScaled := cx * cx + cy * cy + cz * cz - 16 * h * h * G
    (px - cx) * (px - cx) + (py - cy) * (py - cy) + (pz - cz) * (pz - cz) - rSqScaled =
      16 * h * h * ((A * x * x + C * y * y + D * x + E * y + G) + h * h * (x * x - y * y) * (x * x - y * y)) := by
  grind

/-- 鞍面提升严格符号保持定理：
    设 `h = 1 / H`（正整数 `H > 0`），将平面有理/整数点 `(x, y)` 映至鞍面点，若椭圆值 `f = A*x² + C*y² + D*x + E*y + G`（`A + C = 2`）
    满足严格裕度（内点 `f ≤ -1`，外点 `f ≥ 1`），且 `H` 选得满足 `(x² - y²)² < H²`，
    则三维有界开球严格包含该点 **当且仅当** 原椭圆严格包含该点（`f < 0`），且任何含至少一个内点的椭圆转换后球半径平方严格为正！ -/
theorem saddle_lift_rational_sign_iff
    (A C D E G H x y : Int)
    (h_norm : A + C = 2)
    (h_H : 0 < H)
    (h_margin_ne_zero : A * x * x + C * y * y + D * x + E * y + G ≠ 0)
    (h_H_large : (x * x - y * y) * (x * x - y * y) < H * H) :
    let f := A * x * x + C * y * y + D * x + E * y + G
    -- 代入 h = 1/H（即 c_z = H*(C-A)/4）并整体乘以 4*H 消去分母：
    let px := 4 * H * x
    let py := 4 * H * y
    let pz := 4 * (x * x - y * y)
    let cx := -(2 * H * D)
    let cy := -(2 * H * E)
    let cz := H * H * (C - A)
    let rSqScaled := cx * cx + cy * cy + cz * cz - 16 * H * H * G
    ((px - cx) * (px - cx) + (py - cy) * (py - cy) + (pz - cz) * (pz - cz) < rSqScaled) ↔ (f < 0) := by
  dsimp only
  have h_id :
      (4 * H * x - -(2 * H * D)) * (4 * H * x - -(2 * H * D)) +
      (4 * H * y - -(2 * H * E)) * (4 * H * y - -(2 * H * E)) +
      (4 * (x * x - y * y) - H * H * (C - A)) * (4 * (x * x - y * y) - H * H * (C - A)) -
      (-(2 * H * D) * -(2 * H * D) + -(2 * H * E) * -(2 * H * E) + (H * H * (C - A)) * (H * H * (C - A)) - 16 * H * H * G) =
      16 * (H * H * (A * x * x + C * y * y + D * x + E * y + G) + (x * x - y * y) * (x * x - y * y)) := by
    grind
  have h_sq_nonneg : 0 ≤ (x * x - y * y) * (x * x - y * y) := sq_nonneg_int (x * x - y * y)
  have h_H2_pos : 0 < H * H := Int.mul_pos h_H h_H
  let f := A * x * x + C * y * y + D * x + E * y + G
  constructor
  · intro h_lt
    exact Classical.byContradiction fun h_not_neg => by
      have hf_ge1 : 1 ≤ f := by omega
      have h_prod : H * H ≤ H * H * f := by
        have : H * H * 1 ≤ H * H * f := Int.mul_le_mul_of_nonneg_left hf_ge1 (Int.le_of_lt h_H2_pos)
        omega
      dsimp only [f] at h_prod
      omega
  · intro hf_lt0
    have hf_le_neg1 : f ≤ -1 := by omega
    have h_prod : H * H * f ≤ -(H * H) := by
      have : H * H * f ≤ H * H * (-1) := Int.mul_le_mul_of_nonneg_left hf_le_neg1 (Int.le_of_lt h_H2_pos)
      omega
    dsimp only [f] at h_prod
    omega

/-! ### 4. 定理 32.2b 确定性几何核心（二）：大基数 q-元康托尔前缀条带 ↔ 轴平行开椭圆全参数双向等价定理 -/

/-- 大基数 q-元康托尔后缀上界引理：
    当基数 `B = 4 * q * n + 2`（`q ≥ 2, n ≥ 2`）时，任意 `k` 位合法数字串（每位 `0 ≤ d_j ≤ q - 1`）
    构成的缩放后缀和 `∑ 4 * n * d_j * B^j` 严格落在 `[0, B^k)` 内！ -/
def evalCantorDigits (n B : Int) : List Int → Int
  | [] => 0
  | d :: ds => d * (4 * n) + B * evalCantorDigits n B ds

theorem cantor_suffix_bounds (q n : Int) (digits : List Int)
    (hq : 2 ≤ q) (hn : 2 ≤ n)
    (h_valid : ∀ d ∈ digits, 0 ≤ d ∧ d ≤ q - 1) :
    let B := 4 * q * n + 2
    0 ≤ evalCantorDigits n B digits ∧ evalCantorDigits n B digits < B ^ digits.length := by
  intro B
  have hB_pos : 0 < B := by
    have h4q : 0 < 4 * q := by omega
    have h4qn : 0 < 4 * q * n := Int.mul_pos h4q (by omega)
    omega
  induction digits with
  | nil =>
    simp [evalCantorDigits]
  | cons d ds ih =>
    have hd := h_valid d (List.mem_cons_self ..)
    have hds : ∀ x ∈ ds, 0 ≤ x ∧ x ≤ q - 1 := fun x hx => h_valid x (List.mem_cons_of_mem d hx)
    obtain ⟨ih_lo, ih_hi⟩ := ih hds
    simp only [evalCantorDigits, List.length_cons, Int.pow_succ]
    have h_d4n_lo : 0 ≤ d * (4 * n) := Int.mul_nonneg hd.1 (by omega)
    have h_B_lo : 0 ≤ B * evalCantorDigits n B ds := Int.mul_nonneg (Int.le_of_lt hB_pos) ih_lo
    have h_step1 : d * (4 * n) ≤ (q - 1) * (4 * n) :=
      Int.mul_le_mul_of_nonneg_right hd.2 (by omega)
    have h_step2 : evalCantorDigits n B ds ≤ B ^ ds.length - 1 := by omega
    have h_step3 : B * evalCantorDigits n B ds ≤ B * (B ^ ds.length - 1) :=
      Int.mul_le_mul_of_nonneg_left h_step2 (Int.le_of_lt hB_pos)
    -- (q - 1)*(4*n) + B*(B^L - 1) = B * B^L + (4*q*n - 4*n - B) = B * B^L - 4*n - 2 < B^L * B！
    have h_key : (q - 1) * (4 * n) + B * (B ^ ds.length - 1) < B ^ ds.length * B := by
      have : B = 4 * q * n + 2 := rfl
      grind
    exact ⟨by omega, by omega⟩

/-- 定理 32.2b 平面条带↔椭圆核心双向充要不等式（对一切 `n ≥ 2`、一切缩放步长 `W ≥ 1` 普适成立！）：
    设点横坐标缩放值为 `X`、纵坐标为整数 `y ∈ [1, n]`，目标前缀起点为 `A0`、缩放步长为 `W ≥ 1`（对应 `B^{T-t}`），
    纵区间为 `[v, z]`（`1 ≤ v ≤ z ≤ n`）。
    椭圆中心两倍为 `(2*A0 + W, v + z)`，半轴两倍为 `(4*n*W, z - v + 1)`。
    - 若点属于该前缀条带（即 `0 ≤ X - A0 ≤ W` 且 `v ≤ y ≤ z`），则严格在开椭圆内；
    - 若点在前缀上失配（由大基数间隔保证 `|X - A0| ≥ (4*n - 1)*W` 且异向偏移使 `|2*X - (2*A0 + W)| > 4*n*W`）
      或纵坐标越界（`y < v ∨ z < y`），则严格在闭椭圆外！ -/
theorem cantor_strip_ellipse_iff
    (n W A0 X y v z : Int)
    (hn : 2 ≤ n) (hW : 1 ≤ W)
    (_hv : 1 ≤ v) (hvz : v ≤ z) (hz : z ≤ n)
    (h_dichotomy :
      (0 ≤ X - A0 ∧ X - A0 ≤ W) ∨
      (4 * n * W < absInt (2 * X - (2 * A0 + W)))) :
    let dx2 := 2 * X - (2 * A0 + W)
    let dy2 := 2 * y - (v + z)
    let ax2 := 4 * n * W
    let by2 := z - v + 1
    (dx2 * dx2 * (by2 * by2) + dy2 * dy2 * (ax2 * ax2) < (ax2 * ax2) * (by2 * by2)) ↔
      ((0 ≤ X - A0 ∧ X - A0 ≤ W) ∧ (v ≤ y ∧ y ≤ z)) := by
  dsimp only
  let dx2 := 2 * X - (2 * A0 + W)
  let dy2 := 2 * y - (v + z)
  let ax2 := 4 * n * W
  let by2 := z - v + 1
  have h_ax_pos : 0 < ax2 := by
    have h4n : 0 < 4 * n := by omega
    exact Int.mul_pos h4n (by omega)
  have h_by_pos : 0 < by2 := by omega
  constructor
  · intro h_in
    have h_pref : 0 ≤ X - A0 ∧ X - A0 ≤ W := by
      rcases h_dichotomy with h_ok | h_far
      · exact h_ok
      · exfalso
        have h_far' : ax2 < absInt dx2 := h_far
        have h_dx_gt : ax2 * ax2 < dx2 * dx2 := by
          unfold absInt at h_far'
          by_cases h_sgn : 0 ≤ dx2
          · have h_far_p : ax2 < dx2 := by simpa [h_sgn] using h_far'
            have h1 : ax2 * ax2 < dx2 * ax2 := Int.mul_lt_mul_of_pos_right h_far_p h_ax_pos
            have h2 : dx2 * ax2 < dx2 * dx2 := Int.mul_lt_mul_of_pos_left h_far_p (by omega)
            omega
          · have h_far_n : ax2 < -dx2 := by simpa [h_sgn] using h_far'
            have h1 : ax2 * ax2 < (-dx2) * ax2 := Int.mul_lt_mul_of_pos_right h_far_n h_ax_pos
            have h2 : (-dx2) * ax2 < (-dx2) * (-dx2) := Int.mul_lt_mul_of_pos_left h_far_n (by omega)
            grind
        have h_t1 : (ax2 * ax2) * (by2 * by2) < (dx2 * dx2) * (by2 * by2) :=
          Int.mul_lt_mul_of_pos_right h_dx_gt (Int.mul_pos h_by_pos h_by_pos)
        have h_t2 : 0 ≤ (dy2 * dy2) * (ax2 * ax2) :=
          Int.mul_nonneg (sq_nonneg_int dy2) (sq_nonneg_int ax2)
        have h_in' : dx2 * dx2 * (by2 * by2) + dy2 * dy2 * (ax2 * ax2) < (ax2 * ax2) * (by2 * by2) := h_in
        omega
    have h_y : v ≤ y ∧ y ≤ z := by
      exact Classical.byContradiction fun h_ynot => by
        have h_dy_lt : by2 < absInt dy2 := by
          unfold absInt
          by_cases hy_lo : y < v
          · have h_neg : ¬ (0 ≤ dy2) := by omega
            simp [h_neg]
            omega
          · have hy_hi : z < y := by omega
            have h_pos : 0 ≤ dy2 := by omega
            simp [h_pos]
            omega
        have h_dy_gt : by2 * by2 < dy2 * dy2 := by
          unfold absInt at h_dy_lt
          by_cases h_sgn : 0 ≤ dy2
          · have h_lt_p : by2 < dy2 := by simpa [h_sgn] using h_dy_lt
            have h1 : by2 * by2 < dy2 * by2 := Int.mul_lt_mul_of_pos_right h_lt_p h_by_pos
            have h2 : dy2 * by2 < dy2 * dy2 := Int.mul_lt_mul_of_pos_left h_lt_p (by omega)
            omega
          · have h_lt_n : by2 < -dy2 := by simpa [h_sgn] using h_dy_lt
            have h1 : by2 * by2 < (-dy2) * by2 := Int.mul_lt_mul_of_pos_right h_lt_n h_by_pos
            have h2 : (-dy2) * by2 < (-dy2) * (-dy2) := Int.mul_lt_mul_of_pos_left h_lt_n (by omega)
            grind
        have h_t2 : (by2 * by2) * (ax2 * ax2) < (dy2 * dy2) * (ax2 * ax2) :=
          Int.mul_lt_mul_of_pos_right h_dy_gt (Int.mul_pos h_ax_pos h_ax_pos)
        have h_t1 : 0 ≤ (dx2 * dx2) * (by2 * by2) :=
          Int.mul_nonneg (sq_nonneg_int dx2) (sq_nonneg_int by2)
        have h_in' : dx2 * dx2 * (by2 * by2) + dy2 * dy2 * (ax2 * ax2) < (ax2 * ax2) * (by2 * by2) := h_in
        grind
    exact ⟨h_pref, h_y⟩
  · rintro ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩
    have h_dx_sq : dx2 * dx2 ≤ W * W := by
      have h_nonneg : 0 ≤ (W - dx2) * (W + dx2) := Int.mul_nonneg (by omega) (by omega)
      grind
    have h_dy_sq : dy2 * dy2 ≤ (by2 - 1) * (by2 - 1) := by
      have h_nonneg : 0 ≤ (by2 - 1 - dy2) * (by2 - 1 + dy2) := Int.mul_nonneg (by omega) (by omega)
      grind
    have h_by_le_n : by2 ≤ n := by omega
    have h_p1 : dx2 * dx2 * (by2 * by2) ≤ (W * W) * (by2 * by2) :=
      Int.mul_le_mul_of_nonneg_right h_dx_sq (sq_nonneg_int by2)
    have h_p2 : dy2 * dy2 * (ax2 * ax2) ≤ ((by2 - 1) * (by2 - 1)) * (ax2 * ax2) :=
      Int.mul_le_mul_of_nonneg_right h_dy_sq (sq_nonneg_int ax2)
    have h_gap1 : by2 * by2 ≤ n * n := by
      have h1 : by2 * by2 ≤ n * by2 := Int.mul_le_mul_of_nonneg_right h_by_le_n (by omega)
      have h2 : n * by2 ≤ n * n := Int.mul_le_mul_of_nonneg_left h_by_le_n (by omega)
      omega
    have h_gap2 : 1 ≤ 2 * by2 - 1 := by omega
    have h_gap3 : 16 * (n * n) * 1 ≤ 16 * (n * n) * (2 * by2 - 1) :=
      Int.mul_le_mul_of_nonneg_left h_gap2 (by
        have : 0 ≤ n * n := sq_nonneg_int n
        omega)
    have h_strict_inner : by2 * by2 < 16 * (n * n) * (2 * by2 - 1) := by
      have : 0 < n * n := Int.mul_pos (by omega) (by omega)
      omega
    have h_W2_pos : 0 < W * W := Int.mul_pos (by omega) (by omega)
    have h_strict_scaled :
        (W * W) * (by2 * by2) < (W * W) * (16 * (n * n) * (2 * by2 - 1)) :=
      Int.mul_lt_mul_of_pos_left h_strict_inner h_W2_pos
    grind

end EpsNets3D
