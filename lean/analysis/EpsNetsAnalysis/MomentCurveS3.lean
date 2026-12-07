/-
  命题 4.3（Gale 四面体维面穷尽性、`𝕊³` 三角矩曲线实现与球极投影公共极点障碍）完整形式化模块：
  `EpsNetsAnalysis.MomentCurveS3`

  核心成果：
  1. 统一严格递增四次曲线维面刻画定理（`quarticCurve_complete_characterization`）：
     凡通过五维线性同构 `Φ : (Fin 5 → ℝ) ≃ₗ[ℝ] LiftSpace` 与单变量四次多项式空间建立正权等价的四维曲线点集 `P`（`n ≥ 5`），
     自动满足满维性 `orthDiffSubspace P univ = ⊥`、完全 2-邻接性 `exposedPairs = univ.powersetCard 2`，
     且其**全体**三维暴露维面集合 `facets4D P` **精确等于** `n(n - 3)/2` 个 Gale 四面体迹 `galeFacetSet n`（既是实现性又是穷尽性！），
     二维脊面数精确等于 `n(n - 3)`；
  2. 实四维矩曲线 `moment4Curve n` 的 Gale 维面穷尽性与无 Euler 前提的常数 `8` 紧性（`moment4_complete_gale_exhaustiveness`、
     `sharp_constant_eight_polytope4D`）；
  3. 单位三维球面 `𝕊³ ⊂ ℝ⁴` 上的三角矩曲线 `σ₄(θ) = (cos θ, sin θ, cos 2θ, sin 2θ) / √2`（`0 < θ₀ < ... < θ_{n-1} < π`）：
     利用半角代换 `t = sin(θ/2) / cos(θ/2)` 与显式 5×5 逆变换矩阵证明其全部顶点严格位于 `𝕊³` 上，
     且在 `𝕊³` 上同构实现完全相同的 `n(n - 3)/2` 个 Gale 四面体维面（`trigMoment4Curve_on_S3_complete_gale`）；
  4. `𝕊³` 内接四维多胞体无公共球极投影极点定理（`no_common_stereographic_pole_on_S3`）：
     对 `𝕊³` 上任意满维顶点集 `P` 及任意异于顶点的球面候选极点 `p_∞ ∈ 𝕊³ \ range(P)`，
     通过正交差子空间维数严格递减的仿射枢轴旋转，证明必存在三维维面 `F ∈ facets4D P`，
     使得 `p_∞` 严格落入 `F` 的外向开球冠内部（对 `F` 的一切内向支撑仿射形式 `w` 均有 `⟪homogeneous4 p_∞, w⟫ < 0`），
     从而不存在任何单个极点能同时位于所有维面闭外球冠之外！
-/
module

public import EpsNetsAnalysis.Polytope4DEuler
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace EpsNets3D
noncomputable section
open Finset Submodule
open scoped RealInnerProductSpace BigOperators Classical

/-! ### 1. Gale 四面体维面族公有定义与精确计数 -/

/-- 内部 Gale 偶对 `(a, b)`（`0 ≤ a < b < n - 2`）生成的四面体顶点迹 `{a, a+1, b+1, b+2}`。 -/
def galeIntTrace (n : ℕ) (hn : 4 ≤ n) (ab : Fin (n - 2) × Fin (n - 2)) : Finset (Fin n) :=
  {⟨ab.1.1, by omega⟩, ⟨ab.1.1 + 1, by omega⟩, ⟨ab.2.1 + 1, by omega⟩, ⟨ab.2.1 + 2, by omega⟩}

/-- 边界 Gale 指标 `c`（`0 ≤ c < n - 3`）生成的四面体顶点迹 `{0, c+1, c+2, n-1}`。 -/
def galeBdTrace (n : ℕ) (hn : 4 ≤ n) (c : Fin (n - 3)) : Finset (Fin n) :=
  {⟨0, by omega⟩, ⟨c.1 + 1, by omega⟩, ⟨c.1 + 2, by omega⟩, ⟨n - 1, by omega⟩}

/-- `n` 顶点四维循环多胞体的标准 Gale 四面体维面集（共 `C(n-2, 2) + (n - 3) = n(n - 3)/2` 个四元迹）。 -/
def galeFacetSet (n : ℕ) (hn : 4 ≤ n) : Finset (Finset (Fin n)) :=
  (((univ : Finset (Fin (n - 2) × Fin (n - 2))).filter (fun ab => ab.1.1 < ab.2.1)).image
    (galeIntTrace n hn)) ∪
  ((univ : Finset (Fin (n - 3))).image (galeBdTrace n hn))

private theorem strict4_card_aux {n : ℕ} (u₀ u₁ u₂ u₃ : Fin n)
    (h01 : u₀.1 < u₁.1) (h12 : u₁.1 < u₂.1) (h23 : u₂.1 < u₃.1) :
    ({u₀, u₁, u₂, u₃} : Finset (Fin n)).card = 4 := by
  have h0 : u₀ ∉ ({u₁, u₂, u₃} : Finset (Fin n)) := by
    simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega
  have h1 : u₁ ∉ ({u₂, u₃} : Finset (Fin n)) := by
    simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega
  have h2 : u₂ ∉ ({u₃} : Finset (Fin n)) := by
    simp only [mem_singleton, Fin.ext_iff]; omega
  simp [h0, h1, h2]

private theorem strict4_eq_aux {n : ℕ} (u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ : Fin n)
    (hu01 : u₀.1 < u₁.1) (hu12 : u₁.1 < u₂.1) (hu23 : u₂.1 < u₃.1)
    (hv01 : v₀.1 < v₁.1) (hv12 : v₁.1 < v₂.1) (hv23 : v₂.1 < v₃.1)
    (heq : ({u₀, u₁, u₂, u₃} : Finset (Fin n)) = {v₀, v₁, v₂, v₃}) :
    u₀.1 = v₀.1 ∧ u₁.1 = v₁.1 ∧ u₂.1 = v₂.1 ∧ u₃.1 = v₃.1 := by
  have mem_iff (x : Fin n) :
      (x = u₀ ∨ x = u₁ ∨ x = u₂ ∨ x = u₃) ↔ (x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃) := by
    simpa only [mem_insert, mem_singleton] using Finset.ext_iff.mp heq x
  have m0 := (mem_iff u₀).mp (Or.inl rfl)
  have m1 := (mem_iff u₁).mp (Or.inr (Or.inl rfl))
  have m2 := (mem_iff u₂).mp (Or.inr (Or.inr (Or.inl rfl)))
  have m3 := (mem_iff u₃).mp (Or.inr (Or.inr (Or.inr rfl)))
  have n0 := (mem_iff v₀).mpr (Or.inl rfl)
  have n1 := (mem_iff v₁).mpr (Or.inr (Or.inl rfl))
  have n2 := (mem_iff v₂).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have n3 := (mem_iff v₃).mpr (Or.inr (Or.inr (Or.inr rfl)))
  simp only [Fin.ext_iff] at m0 m1 m2 m3 n0 n1 n2 n3
  omega

private theorem card_lt_pairs_aux (k : ℕ) :
    ((univ : Finset (Fin k × Fin k)).filter (fun ab => ab.1.1 < ab.2.1)).card = k.choose 2 := by
  have hbij : ((univ : Finset (Fin k × Fin k)).filter (fun ab => ab.1.1 < ab.2.1)).card =
      ((univ : Finset (Fin k)).powersetCard 2).card := by
    refine Finset.card_bij (fun ab _ => ({ab.1, ab.2} : Finset (Fin k))) ?_ ?_ ?_
    · intro ab hab
      have hlt : ab.1.1 < ab.2.1 := (mem_filter.mp hab).2
      have hne : ab.1 ≠ ab.2 := fun h => by rw [h] at hlt; omega
      exact mem_powersetCard.mpr ⟨subset_univ _, Finset.card_pair hne⟩
    · intro ab1 h1 ab2 h2 heq
      have hlt1 : ab1.1.1 < ab1.2.1 := (mem_filter.mp h1).2
      have hlt2 : ab2.1.1 < ab2.2.1 := (mem_filter.mp h2).2
      have m1 : ab1.1 ∈ ({ab2.1, ab2.2} : Finset (Fin k)) := heq ▸ mem_insert_self _ _
      have m2 : ab2.1 ∈ ({ab1.1, ab1.2} : Finset (Fin k)) := heq.symm ▸ mem_insert_self _ _
      have m3 : ab1.2 ∈ ({ab2.1, ab2.2} : Finset (Fin k)) :=
        heq ▸ mem_insert_of_mem (mem_singleton_self _)
      have m4 : ab2.2 ∈ ({ab1.1, ab1.2} : Finset (Fin k)) :=
        heq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton, Fin.ext_iff] at m1 m2 m3 m4
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro S hS
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp hS).2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
      · exact ⟨(u, v), mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(v, u), mem_filter.mpr ⟨mem_univ _, hgt⟩, Finset.pair_comm v u⟩
  rw [hbij, card_powersetCard, card_univ, Fintype.card_fin]

private theorem gale_count_identities_aux (n : ℕ) (hn : 4 ≤ n) :
    (n - 2).choose 2 + (n - 3) = n * (n - 3) / 2 ∧
    2 * (n * (n - 3) / 2) = n * (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have h1 : k + 4 - 2 = k + 2 := by omega
  have h2 : k + 4 - 3 = k + 1 := by omega
  rw [h1, h2]
  constructor
  · rw [Nat.choose_two_right (k + 2)]
    have hmul : (k + 4) * (k + 1) = (k + 2) * (k + 1) + (k + 1) * 2 := by ring
    rw [hmul, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
    rfl
  · rcases Nat.even_or_odd (k + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hmul : (k + 4) * (k + 1) = ((k + 4) * t) * 2 := by
        have : k + 1 = 2 * t := by omega
        linarith [show (k + 4) * (2 * t) = ((k + 4) * t) * 2 by ring,
          congrArg ((k + 4) * ·) this]
      rw [hmul, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      ring
    · have hmul : (k + 4) * (k + 1) = ((t + 2) * (2 * t + 1)) * 2 := by
        have hk4 : k + 4 = 2 * (t + 2) := by omega
        rw [ht, hk4]; ring
      rw [hmul, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      ring

/-- `n ≥ 5` 时 `galeFacetSet n` 的基数精确等于 `n * (n - 3) / 2`，且每个元素均恰有 `4` 个顶点。 -/
theorem galeFacetSet_card_and_size (n : ℕ) (hn : 5 ≤ n) :
    let hn4 : 4 ≤ n := by omega
    (galeFacetSet n hn4).card = n * (n - 3) / 2 ∧
    ∀ F ∈ galeFacetSet n hn4, F.card = 4 := by
  dsimp only
  have hn4 : 4 ≤ n := by omega
  let intPairs : Finset (Fin (n - 2) × Fin (n - 2)) := univ.filter (fun ab => ab.1.1 < ab.2.1)
  have h_int_inj : Set.InjOn (galeIntTrace n hn4) intPairs := by
    intro ab1 h1 ab2 h2 heq
    have hlt1 : ab1.1.1 < ab1.2.1 := (mem_filter.mp h1).2
    have hlt2 : ab2.1.1 < ab2.2.1 := (mem_filter.mp h2).2
    have h4eq := strict4_eq_aux
      ⟨ab1.1.1, by omega⟩ ⟨ab1.1.1 + 1, by omega⟩ ⟨ab1.2.1 + 1, by omega⟩ ⟨ab1.2.1 + 2, by omega⟩
      ⟨ab2.1.1, by omega⟩ ⟨ab2.1.1 + 1, by omega⟩ ⟨ab2.2.1 + 1, by omega⟩ ⟨ab2.2.1 + 2, by omega⟩
      (by simp) (by simp; omega) (by simp) (by simp) (by simp; omega) (by simp) heq
    simp only at h4eq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have h_bd_inj : Function.Injective (galeBdTrace n hn4) := by
    intro c1 c2 heq
    have hc1 := c1.2; have hc2 := c2.2
    have h4eq := strict4_eq_aux
      ⟨0, by omega⟩ ⟨c1.1 + 1, by omega⟩ ⟨c1.1 + 2, by omega⟩ ⟨n - 1, by omega⟩
      ⟨0, by omega⟩ ⟨c2.1 + 1, by omega⟩ ⟨c2.1 + 2, by omega⟩ ⟨n - 1, by omega⟩
      (by simp) (by simp) (by simp; omega) (by simp) (by simp) (by simp; omega) heq
    simp only at h4eq
    exact Fin.ext (by omega)
  have h_disj : Disjoint (intPairs.image (galeIntTrace n hn4))
      ((univ : Finset (Fin (n - 3))).image (galeBdTrace n hn4)) := by
    rw [Finset.disjoint_left]
    intro V hV_int hV_bd
    obtain ⟨ab, hab, rfl⟩ := mem_image.mp hV_int
    obtain ⟨c, _, heq⟩ := mem_image.mp hV_bd
    have hlt : ab.1.1 < ab.2.1 := (mem_filter.mp hab).2
    have hc := c.2
    have h4eq := strict4_eq_aux
      ⟨ab.1.1, by omega⟩ ⟨ab.1.1 + 1, by omega⟩ ⟨ab.2.1 + 1, by omega⟩ ⟨ab.2.1 + 2, by omega⟩
      ⟨0, by omega⟩ ⟨c.1 + 1, by omega⟩ ⟨c.1 + 2, by omega⟩ ⟨n - 1, by omega⟩
      (by simp) (by simp; omega) (by simp) (by simp) (by simp) (by simp; omega) heq.symm
    simp only at h4eq
    omega
  obtain ⟨h_count_eq, _⟩ := gale_count_identities_aux n hn4
  refine ⟨?_, ?_⟩
  · unfold galeFacetSet
    change (intPairs.image (galeIntTrace n hn4) ∪
      (univ : Finset (Fin (n - 3))).image (galeBdTrace n hn4)).card = _
    rw [card_union_of_disjoint h_disj,
        card_image_of_injOn h_int_inj,
        card_image_of_injective _ h_bd_inj,
        card_lt_pairs_aux (n - 2), card_univ, Fintype.card_fin, h_count_eq]
  · intro F hF
    rcases mem_union.mp hF with h1 | h2
    · obtain ⟨ab, hab, rfl⟩ := mem_image.mp h1
      have hlt : ab.1.1 < ab.2.1 := (mem_filter.mp hab).2
      exact strict4_card_aux _ _ _ _ (by simp) (by simp; omega) (by simp)
    · obtain ⟨c, _, rfl⟩ := mem_image.mp h2
      have hc := c.2
      exact strict4_card_aux _ _ _ _ (by simp) (by simp) (by simp; omega)

/-! ### 2. 单变量四次多项式的四根因式分解与五根恒零引理 -/

/-- 四次多项式系数向量 `q : Fin 5 → ℝ` 在实数 `x` 处的求值 `q₀ + q₁ x + q₂ x² + q₃ x³ + q₄ x⁴`。 -/
def evalQuartic (q : Fin 5 → ℝ) (x : ℝ) : ℝ :=
  q 0 + q 1 * x + q 2 * x ^ 2 + q 3 * x ^ 3 + q 4 * x ^ 4

/-- 显式按坐标构造 `Fin 5 → ℝ`，使下标 `0..4` 求值为定义相等（`rfl`）。 -/
def vec5R (a0 a1 a2 a3 a4 : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4

/-- 显式按坐标构造 `Fin 4 → ℝ`，使下标 `0..3` 求值为定义相等（`rfl`）。 -/
def vec4R (a0 a1 a2 a3 : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3

/-- 以 `r₀, r₁, r₂, r₃` 为根的首一四次多项式 `(x - r₀)(x - r₁)(x - r₂)(x - r₃)` 系数向量。 -/
def monicQuarticCoeffs (r0 r1 r2 r3 : ℝ) : Fin 5 → ℝ :=
  vec5R (r0 * r1 * r2 * r3)
        (-(r0 * r1 * (r2 + r3) + r2 * r3 * (r0 + r1)))
        (r0 * r1 + r2 * r3 + (r0 + r1) * (r2 + r3))
        (-(r0 + r1 + r2 + r3))
        1

private theorem evalQuartic_monicQuarticCoeffs (r0 r1 r2 r3 x : ℝ) :
    evalQuartic (monicQuarticCoeffs r0 r1 r2 r3) x =
      (x - r0) * (x - r1) * (x - r2) * (x - r3) := by
  dsimp [evalQuartic, monicQuarticCoeffs, vec5R]
  ring

private theorem evalQuartic_smul (a : ℝ) (q : Fin 5 → ℝ) (x : ℝ) :
    evalQuartic (a • q) x = a * evalQuartic q x := by
  simp only [evalQuartic, Pi.smul_apply, smul_eq_mul]
  ring

/-- 在四个严格递增节点 `r₀ < r₁ < r₂ < r₃` 上均取零的三次多项式必恒为零。 -/
private theorem cubic_zero_of_four_roots {c0 c1 c2 c3 r0 r1 r2 r3 : ℝ}
    (h01 : r0 < r1) (h12 : r1 < r2) (h23 : r2 < r3)
    (z0 : c0 + c1 * r0 + c2 * r0 ^ 2 + c3 * r0 ^ 3 = 0)
    (z1 : c0 + c1 * r1 + c2 * r1 ^ 2 + c3 * r1 ^ 3 = 0)
    (z2 : c0 + c1 * r2 + c2 * r2 ^ 2 + c3 * r2 ^ 3 = 0)
    (z3 : c0 + c1 * r3 + c2 * r3 ^ 2 + c3 * r3 ^ 3 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  -- 一阶差商消去 c0
  have d1 : (r1 - r0) * (c1 + c2 * (r1 + r0) + c3 * (r1 ^ 2 + r1 * r0 + r0 ^ 2)) = 0 := by
    linarith [show (r1 - r0) * (c1 + c2 * (r1 + r0) + c3 * (r1 ^ 2 + r1 * r0 + r0 ^ 2)) =
      (c0 + c1 * r1 + c2 * r1 ^ 2 + c3 * r1 ^ 3) -
      (c0 + c1 * r0 + c2 * r0 ^ 2 + c3 * r0 ^ 3) by ring]
  have d2 : (r2 - r0) * (c1 + c2 * (r2 + r0) + c3 * (r2 ^ 2 + r2 * r0 + r0 ^ 2)) = 0 := by
    linarith [show (r2 - r0) * (c1 + c2 * (r2 + r0) + c3 * (r2 ^ 2 + r2 * r0 + r0 ^ 2)) =
      (c0 + c1 * r2 + c2 * r2 ^ 2 + c3 * r2 ^ 3) -
      (c0 + c1 * r0 + c2 * r0 ^ 2 + c3 * r0 ^ 3) by ring]
  have d3 : (r3 - r0) * (c1 + c2 * (r3 + r0) + c3 * (r3 ^ 2 + r3 * r0 + r0 ^ 2)) = 0 := by
    linarith [show (r3 - r0) * (c1 + c2 * (r3 + r0) + c3 * (r3 ^ 2 + r3 * r0 + r0 ^ 2)) =
      (c0 + c1 * r3 + c2 * r3 ^ 2 + c3 * r3 ^ 3) -
      (c0 + c1 * r0 + c2 * r0 ^ 2 + c3 * r0 ^ 3) by ring]
  have q1 : c1 + c2 * (r1 + r0) + c3 * (r1 ^ 2 + r1 * r0 + r0 ^ 2) = 0 :=
    (mul_eq_zero.mp d1).resolve_left (by linarith)
  have q2 : c1 + c2 * (r2 + r0) + c3 * (r2 ^ 2 + r2 * r0 + r0 ^ 2) = 0 :=
    (mul_eq_zero.mp d2).resolve_left (by linarith)
  have q3 : c1 + c2 * (r3 + r0) + c3 * (r3 ^ 2 + r3 * r0 + r0 ^ 2) = 0 :=
    (mul_eq_zero.mp d3).resolve_left (by linarith)
  -- 二阶差商消去 c1
  have e2 : (r2 - r1) * (c2 + c3 * (r2 + r1 + r0)) = 0 := by
    linarith [show (r2 - r1) * (c2 + c3 * (r2 + r1 + r0)) =
      (c1 + c2 * (r2 + r0) + c3 * (r2 ^ 2 + r2 * r0 + r0 ^ 2)) -
      (c1 + c2 * (r1 + r0) + c3 * (r1 ^ 2 + r1 * r0 + r0 ^ 2)) by ring]
  have e3 : (r3 - r1) * (c2 + c3 * (r3 + r1 + r0)) = 0 := by
    linarith [show (r3 - r1) * (c2 + c3 * (r3 + r1 + r0)) =
      (c1 + c2 * (r3 + r0) + c3 * (r3 ^ 2 + r3 * r0 + r0 ^ 2)) -
      (c1 + c2 * (r1 + r0) + c3 * (r1 ^ 2 + r1 * r0 + r0 ^ 2)) by ring]
  have l2 : c2 + c3 * (r2 + r1 + r0) = 0 := (mul_eq_zero.mp e2).resolve_left (by linarith)
  have l3 : c2 + c3 * (r3 + r1 + r0) = 0 := (mul_eq_zero.mp e3).resolve_left (by linarith)
  -- 三阶差商定出 c3 = 0，回代得 c2 = c1 = c0 = 0
  have f3 : (r3 - r2) * c3 = 0 := by linarith
  have hc3 : c3 = 0 := (mul_eq_zero.mp f3).resolve_left (by linarith)
  have hc2 : c2 = 0 := by rw [hc3] at l2; linarith
  have hc1 : c1 = 0 := by rw [hc2, hc3] at q1; linarith
  have hc0 : c0 = 0 := by rw [hc1, hc2, hc3] at z0; linarith
  exact ⟨hc0, hc1, hc2, hc3⟩

/-- **四次多项式四根唯一因式分解引理**：
    若 `q : Fin 5 → ℝ` 在 `r₀ < r₁ < r₂ < r₃` 处取零，则向量 `q` 恒等于 `(q 4) • monicQuarticCoeffs r₀ r₁ r₂ r₃`。 -/
private theorem quartic_factor_of_four_roots (q : Fin 5 → ℝ) {r0 r1 r2 r3 : ℝ}
    (h01 : r0 < r1) (h12 : r1 < r2) (h23 : r2 < r3)
    (z0 : evalQuartic q r0 = 0) (z1 : evalQuartic q r1 = 0)
    (z2 : evalQuartic q r2 = 0) (z3 : evalQuartic q r3 = 0) :
    q = (q 4) • monicQuarticCoeffs r0 r1 r2 r3 := by
  let δ : Fin 5 → ℝ := q - (q 4) • monicQuarticCoeffs r0 r1 r2 r3
  have hδ4 : δ 4 = 0 := by
    simp only [δ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, monicQuarticCoeffs, vec5R]
    ring
  have hδ_eval (x : ℝ) :
      δ 0 + δ 1 * x + δ 2 * x ^ 2 + δ 3 * x ^ 3 =
        evalQuartic q x - (q 4) * ((x - r0) * (x - r1) * (x - r2) * (x - r3)) := by
    rw [← evalQuartic_monicQuarticCoeffs]
    simp only [evalQuartic, δ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, monicQuarticCoeffs, vec5R]
    ring
  have h0 : δ 0 + δ 1 * r0 + δ 2 * r0 ^ 2 + δ 3 * r0 ^ 3 = 0 := by rw [hδ_eval, z0]; ring
  have h1 : δ 0 + δ 1 * r1 + δ 2 * r1 ^ 2 + δ 3 * r1 ^ 3 = 0 := by rw [hδ_eval, z1]; ring
  have h2 : δ 0 + δ 1 * r2 + δ 2 * r2 ^ 2 + δ 3 * r2 ^ 3 = 0 := by rw [hδ_eval, z2]; ring
  have h3 : δ 0 + δ 1 * r3 + δ 2 * r3 ^ 2 + δ 3 * r3 ^ 3 = 0 := by rw [hδ_eval, z3]; ring
  obtain ⟨hc0, hc1, hc2, hc3⟩ := cubic_zero_of_four_roots h01 h12 h23 h0 h1 h2 h3
  funext idx
  have hsub : δ idx = 0 := by
    fin_cases idx
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hδ4
  simp only [δ, Pi.sub_apply] at hsub
  linarith

/-- 在五个严格递增节点 `r₀ < r₁ < r₂ < r₃ < r₄` 上均取零的四次多项式系数向量恒为零。 -/
private theorem quartic_zero_of_five_roots (q : Fin 5 → ℝ) {r0 r1 r2 r3 r4 : ℝ}
    (h01 : r0 < r1) (h12 : r1 < r2) (h23 : r2 < r3) (h34 : r3 < r4)
    (z0 : evalQuartic q r0 = 0) (z1 : evalQuartic q r1 = 0)
    (z2 : evalQuartic q r2 = 0) (z3 : evalQuartic q r3 = 0) (z4 : evalQuartic q r4 = 0) :
    q = 0 := by
  have hfac := quartic_factor_of_four_roots q h01 h12 h23 z0 z1 z2 z3
  have hev4 : evalQuartic q r4 = (q 4) * ((r4 - r0) * (r4 - r1) * (r4 - r2) * (r4 - r3)) := by
    conv_lhs => rw [hfac]
    rw [evalQuartic_smul, evalQuartic_monicQuarticCoeffs]
  rw [z4] at hev4
  have hprod_pos : 0 < (r4 - r0) * (r4 - r1) * (r4 - r2) * (r4 - r3) := by
    have : 0 < r4 - r0 := by linarith
    have : 0 < r4 - r1 := by linarith
    have : 0 < r4 - r2 := by linarith
    have : 0 < r4 - r3 := by linarith
    positivity
  have hq4 : q 4 = 0 := (mul_eq_zero.mp hev4.symm).resolve_right hprod_pos.ne'
  rw [hq4, zero_smul] at hfac
  exact hfac

/-! ### 3. 统一严格递增四次曲线维面穷尽性与 Gale 同构主定理 -/

/-- 从基数 `≥ 4` 的 `Fin n` 子集中提取四个严格递增元素 `u₀ < u₁ < u₂ < u₃`。 -/
private theorem extract_four_sorted {n : ℕ} {F : Finset (Fin n)} (h4 : 4 ≤ F.card) :
    ∃ u0 u1 u2 u3 : Fin n,
      u0 ∈ F ∧ u1 ∈ F ∧ u2 ∈ F ∧ u3 ∈ F ∧
      u0.1 < u1.1 ∧ u1.1 < u2.1 ∧ u2.1 < u3.1 := by
  have hne0 : F.Nonempty := Finset.card_pos.mp (by omega)
  let u0 := F.min' hne0
  have hu0 : u0 ∈ F := Finset.min'_mem F hne0
  let F1 := F.erase u0
  have hcard1 : 3 ≤ F1.card := by rw [card_erase_of_mem hu0]; omega
  have hne1 : F1.Nonempty := Finset.card_pos.mp (by omega)
  let u1 := F1.min' hne1
  have hu1_F1 : u1 ∈ F1 := Finset.min'_mem F1 hne1
  have hu1 : u1 ∈ F := mem_of_mem_erase hu1_F1
  have h01 : u0.1 < u1.1 := by
    have hle : u0 ≤ u1 := Finset.min'_le F u1 hu1
    have hne : u0 ≠ u1 := (ne_of_mem_erase hu1_F1).symm
    exact lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
  let F2 := F1.erase u1
  have hcard2 : 2 ≤ F2.card := by rw [card_erase_of_mem hu1_F1]; omega
  have hne2 : F2.Nonempty := Finset.card_pos.mp (by omega)
  let u2 := F2.min' hne2
  have hu2_F2 : u2 ∈ F2 := Finset.min'_mem F2 hne2
  have hu2_F1 : u2 ∈ F1 := mem_of_mem_erase hu2_F2
  have hu2 : u2 ∈ F := mem_of_mem_erase hu2_F1
  have h12 : u1.1 < u2.1 := by
    have hle : u1 ≤ u2 := Finset.min'_le F1 u2 hu2_F1
    have hne : u1 ≠ u2 := (ne_of_mem_erase hu2_F2).symm
    exact lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
  let F3 := F2.erase u2
  have hcard3 : 1 ≤ F3.card := by rw [card_erase_of_mem hu2_F2]; omega
  have hne3 : F3.Nonempty := Finset.card_pos.mp (by omega)
  let u3 := F3.min' hne3
  have hu3_F3 : u3 ∈ F3 := Finset.min'_mem F3 hne3
  have hu3_F2 : u3 ∈ F2 := mem_of_mem_erase hu3_F3
  have hu3 : u3 ∈ F := mem_of_mem_erase (mem_of_mem_erase hu3_F2)
  have h23 : u2.1 < u3.1 := by
    have hle : u2 ≤ u3 := Finset.min'_le F2 u3 hu3_F2
    have hne : u2 ≠ u3 := (ne_of_mem_erase hu3_F3).symm
    exact lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
  exact ⟨u0, u1, u2, u3, hu0, hu1, hu2, hu3, h01, h12, h23⟩

/-- 严格递增参数序列 `t : Fin n → ℝ` 在相邻下标 `m, m + 1` 上的二次乘积 `(t k - t m)(t k - t (m+1)) ≥ 0`。 -/
private theorem strictMono_consecutive_mul_nonneg {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t)
    (k : Fin n) (m : ℕ) (hm1 : m + 1 < n) :
    0 ≤ (t k - t ⟨m, by omega⟩) * (t k - t ⟨m + 1, hm1⟩) := by
  rcases le_or_gt k.1 m with hle | hgt
  · have hkm : k ≤ (⟨m, by omega⟩ : Fin n) := hle
    have hk_le1 : t k ≤ t ⟨m, by omega⟩ := ht.monotone hkm
    have hm_lt : t ⟨m, by omega⟩ < t ⟨m + 1, hm1⟩ := ht (show (⟨m, by omega⟩ : Fin n) < ⟨m + 1, hm1⟩ by simp)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hmk : (⟨m + 1, hm1⟩ : Fin n) ≤ k := by change m + 1 ≤ k.1; omega
    have hk_ge2 : t ⟨m + 1, hm1⟩ ≤ t k := ht.monotone hmk
    have hm_lt : t ⟨m, by omega⟩ < t ⟨m + 1, hm1⟩ := ht (show (⟨m, by omega⟩ : Fin n) < ⟨m + 1, hm1⟩ by simp)
    exact mul_nonneg (by linarith) (by linarith)

/-- **统一四次曲线维面完全刻画定理**：
    对任意 `n ≥ 5`、四维顶点序列 `P : Fin n → Fin 4 → ℝ`、严格递增参数 `t : Fin n → ℝ`、
    正权因子 `posScale : Fin n → ℝ` 与五维线性同构 `Φ : (Fin 5 → ℝ) ≃ₗ[ℝ] LiftSpace`，
    只要满足恒等式 `posScale k * ⟪homogeneous4 (P k), Φ q⟫ = evalQuartic q (t k)`，则无条件成立：
    1. `orthDiffSubspace P univ = ⊥`（仿射满维）；
    2. 逐对顶点严格分离 `pointSep` 与完全 2-邻接性 `exposedPairs = univ.powersetCard 2`；
    3. **Gale 维面精确穷尽与实现**：`facets4D P = galeFacetSet n (by omega)`，
       且 `(facets4D P).card = n * (n - 3) / 2`、`(ridges4D P).card = n * (n - 3)`！ -/
theorem quarticCurve_complete_characterization {n : ℕ} (hn : 5 ≤ n)
    (P : Fin n → Fin 4 → ℝ) (t : Fin n → ℝ) (ht : StrictMono t)
    (posScale : Fin n → ℝ) (hpos : ∀ k : Fin n, 0 < posScale k)
    (Φ : (Fin 5 → ℝ) ≃ₗ[ℝ] LiftSpace)
    (heval : ∀ (q : Fin 5 → ℝ) (k : Fin n),
      posScale k * ⟪homogeneous4 (P k), Φ q⟫ = evalQuartic q (t k)) :
    orthDiffSubspace P univ = ⊥ ∧
    (∀ i j : Fin n, i ≠ j → ∃ w : LiftSpace,
      ⟪homogeneous4 (P i), w⟫ = 0 ∧ 0 < ⟪homogeneous4 (P j), w⟫ ∧
      ∀ k : Fin n, 0 ≤ ⟪homogeneous4 (P k), w⟫) ∧
    exposedPairs (homogeneous4 ∘ P) = (univ : Finset (Fin n)).powersetCard 2 ∧
    facets4D P = galeFacetSet n (by omega) ∧
    (facets4D P).card = n * (n - 3) / 2 ∧
    (ridges4D P).card = n * (n - 3) := by
  have hn0 : 0 < n := by omega
  have hn4 : 4 ≤ n := by omega
  -- 辅助引理：从 Φ 求值恒等式直接读取内积符号与零点
  have h_inner_eq (q : Fin 5 → ℝ) (k : Fin n) :
      ⟪homogeneous4 (P k), Φ q⟫ = evalQuartic q (t k) / posScale k := by
    have h := heval q k
    have hp_ne : posScale k ≠ 0 := (hpos k).ne'
    field_simp [hp_ne]
    linarith
  -- 1. 满维性：orthDiffSubspace P univ = ⊥（利用前 5 个严格递增节点 0 < 1 < 2 < 3 < 4）
  have hfull : orthDiffSubspace P univ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    have hc_orth := (mem_orthDiffSubspace P univ c).mp hc
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let i3 : Fin n := ⟨3, by omega⟩
    let i4 : Fin n := ⟨4, by omega⟩
    let w : LiftSpace := affineLift4 c (-⟪toSpace4 (P i0), c⟫)
    let q : Fin 5 → ℝ := Φ.symm w
    have hΦq : Φ q = w := Φ.apply_symm_apply w
    have hq_zero (k : Fin n) : evalQuartic q (t k) = 0 := by
      rw [← heval q k, hΦq, homogeneous4_inner_affineLift4]
      have h0 := hc_orth k (mem_univ _) i0 (mem_univ _)
      rw [real_inner_comm, inner_sub_left] at h0
      have hdiff0 : ⟪toSpace4 (P k), c⟫ + -⟪toSpace4 (P i0), c⟫ = 0 := by linarith
      rw [hdiff0, mul_zero]
    have h01 : t i0 < t i1 := ht (show i0 < i1 by simp [i0, i1])
    have h12 : t i1 < t i2 := ht (show i1 < i2 by simp [i1, i2])
    have h23 : t i2 < t i3 := ht (show i2 < i3 by simp [i2, i3])
    have h34 : t i3 < t i4 := ht (show i3 < i4 by simp [i3, i4])
    have hq_eq0 : q = 0 := quartic_zero_of_five_roots q h01 h12 h23 h34
      (hq_zero i0) (hq_zero i1) (hq_zero i2) (hq_zero i3) (hq_zero i4)
    have hw_eq0 : w = 0 := by rw [← hΦq, hq_eq0, map_zero]
    ext idx
    have hcoord : w ⟨idx.1, by omega⟩ = 0 := by rw [hw_eq0]; rfl
    fin_cases idx <;> simpa [w, affineLift4] using hcoord
  -- 2. 逐顶点严格分离 pointSep：取二次型 (x - t i)²
  have pointSep : ∀ i j : Fin n, i ≠ j → ∃ w : LiftSpace,
      ⟪homogeneous4 (P i), w⟫ = 0 ∧ 0 < ⟪homogeneous4 (P j), w⟫ ∧
      ∀ k : Fin n, 0 ≤ ⟪homogeneous4 (P k), w⟫ := by
    intro i j hij
    let u := t i
    let q : Fin 5 → ℝ := ![u ^ 2, -2 * u, 1, 0, 0]
    have hq_ev (x : ℝ) : evalQuartic q x = (x - u) ^ 2 := by
      simp [evalQuartic, q]; ring
    refine ⟨Φ q, ?_, ?_, fun k => ?_⟩
    · rw [h_inner_eq, hq_ev]; dsimp [u]; simp
    · rw [h_inner_eq, hq_ev]
      have hne : t j - u ≠ 0 := sub_ne_zero.mpr (ht.injective.ne hij.symm)
      exact div_pos (sq_pos_of_ne_zero hne) (hpos j)
    · rw [h_inner_eq, hq_ev]
      exact div_nonneg (sq_nonneg _) (hpos k).le
  -- 3. 完全 2-邻接性 exposedPairs = univ.powersetCard 2：取四次型 (x - t i)²(x - t j)²
  have hexpPairs : exposedPairs (homogeneous4 ∘ P) = (univ : Finset (Fin n)).powersetCard 2 := by
    ext pair
    simp only [exposedPairs, mem_filter, and_iff_left_iff_imp]
    intro hpair
    obtain ⟨i, j, _hij, rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp hpair).2
    let q := monicQuarticCoeffs (t i) (t i) (t j) (t j)
    have hq_ev (k : Fin n) : evalQuartic q (t k) = (t k - t i) ^ 2 * (t k - t j) ^ 2 := by
      rw [evalQuartic_monicQuarticCoeffs]; ring
    refine ⟨Φ q, fun k => ?_, ?_⟩
    · dsimp only [Function.comp_apply]
      rw [h_inner_eq, hq_ev]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hpos k).le
    · ext k
      simp only [supportTrace, Function.comp_apply, mem_filter, mem_univ, true_and,
        mem_insert, mem_singleton, h_inner_eq, hq_ev, div_eq_zero_iff, (hpos k).ne', or_false,
        mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, ht.injective.eq_iff]
  -- 4. 关键核心：证明 facets4D P = galeFacetSet n hn4
  have hfacets_eq : facets4D P = galeFacetSet n hn4 := by
    apply Subset.antisymm
    · -- (a) Gale 穷尽性：facets4D P ⊆ galeFacetSet n hn4
      intro F hF
      have hF_exp : F ∈ exposedFacesOn P univ := (mem_filter.mp hF).1
      have hF_rank1 : Module.finrank ℝ (orthDiffSubspace P F) = 1 := (mem_filter.mp hF).2
      obtain ⟨hF_ne, w, hnn, htr⟩ := (mem_exposedFacesOn_univ_iff_supportTrace hn0 P F).mp hF_exp
      have hcard_ge4 : 4 ≤ F.card := by
        have h := four_le_finrank_orthDiff_add_card_sub_one P hF_ne
        rw [hF_rank1] at h
        omega
      obtain ⟨u0, u1, u2, u3, hu0, hu1, hu2, hu3, h01, h12, h23⟩ := extract_four_sorted hcard_ge4
      let q : Fin 5 → ℝ := Φ.symm w
      have hΦq : Φ q = w := Φ.apply_symm_apply w
      have hroot_of_mem {k : Fin n} (hk : k ∈ F) : evalQuartic q (t k) = 0 := by
        have hk_tr : k ∈ supportTrace (homogeneous4 ∘ P) w := htr ▸ hk
        have h0 : ⟪homogeneous4 (P k), w⟫ = 0 := (mem_filter.mp hk_tr).2
        rw [← heval q k, hΦq, h0, mul_zero]
      have ht01 : t u0 < t u1 := ht h01
      have ht12 : t u1 < t u2 := ht h12
      have ht23 : t u2 < t u3 := ht h23
      have hfac := quartic_factor_of_four_roots q ht01 ht12 ht23
        (hroot_of_mem hu0) (hroot_of_mem hu1) (hroot_of_mem hu2) (hroot_of_mem hu3)
      have hq_eval_all (k : Fin n) :
          evalQuartic q (t k) =
            (q 4) * ((t k - t u0) * (t k - t u1) * (t k - t u2) * (t k - t u3)) := by
        conv_lhs => rw [hfac]
        rw [evalQuartic_smul, evalQuartic_monicQuarticCoeffs]
      -- 首项系数 q 4 ≠ 0（否则 F = univ，与 finrank L(univ) = 0 ≠ 1 矛盾）
      have hq4_ne : q 4 ≠ 0 := by
        intro hq4_0
        have hF_univ : F = univ := by
          rw [← htr]
          ext k
          simp only [supportTrace, Function.comp_apply, mem_filter, mem_univ, true_and]
          rw [← hΦq, h_inner_eq, hq_eval_all, hq4_0, zero_mul, zero_div]
          simp
        rw [hF_univ, hfull, finrank_bot] at hF_rank1
        omega
      -- F 恰好等于这 4 个根组成的集合 {u0, u1, u2, u3}
      have hF_eq4 : F = {u0, u1, u2, u3} := by
        rw [← htr]
        ext k
        simp only [supportTrace, Function.comp_apply, mem_filter, mem_univ, true_and,
          mem_insert, mem_singleton, ← hΦq, h_inner_eq, hq_eval_all,
          div_eq_zero_iff, (hpos k).ne', or_false, mul_eq_zero, hq4_ne, false_or,
          sub_eq_zero, ht.injective.eq_iff]
        tauto
      -- 对所有 k : Fin n，四次式在 t k 处非负
      have hq_nonneg (k : Fin n) :
          0 ≤ (q 4) * ((t k - t u0) * (t k - t u1) * (t k - t u2) * (t k - t u3)) := by
        rw [← hq_eval_all k, ← heval q k, hΦq]
        exact mul_nonneg (hpos k).le (hnn k)
      unfold galeFacetSet
      rcases lt_or_gt_of_ne hq4_ne with hq4_neg | hq4_pos
      · -- q 4 < 0：边界 Gale 迹 {0, c+1, c+2, n-1}
        have hu0_zero : u0.1 = 0 := by
          by_contra hne
          let k : Fin n := ⟨0, by omega⟩
          have hk0 : t k < t u0 := ht (show k < u0 by change 0 < u0.1; omega)
          have h1 : t k - t u0 < 0 := by linarith
          have h2 : t k - t u1 < 0 := by linarith
          have h3 : t k - t u2 < 0 := by linarith
          have h4 : t k - t u3 < 0 := by linarith
          have hp12 : 0 < (t k - t u0) * (t k - t u1) := mul_pos_of_neg_of_neg h1 h2
          have hp34 : 0 < (t k - t u2) * (t k - t u3) := mul_pos_of_neg_of_neg h3 h4
          have hprod : 0 < (t k - t u0) * (t k - t u1) * (t k - t u2) * (t k - t u3) := by
            nlinarith
          have hneg : (q 4) * ((t k - t u0) * (t k - t u1) * (t k - t u2) * (t k - t u3)) < 0 :=
            mul_neg_of_neg_of_pos hq4_neg hprod
          linarith [hq_nonneg k]
        have hu3_last : u3.1 = n - 1 := by
          by_contra hne
          have hlt_last : u3.1 < n - 1 := by have := u3.2; omega
          let k : Fin n := ⟨n - 1, by omega⟩
          have h3k : t u3 < t k := ht (show u3 < k by exact hlt_last)
          have h1 : 0 < t k - t u0 := by linarith
          have h2 : 0 < t k - t u1 := by linarith
          have h3 : 0 < t k - t u2 := by linarith
          have h4 : 0 < t k - t u3 := by linarith
          have hprod : 0 < (t k - t u0) * (t k - t u1) * (t k - t u2) * (t k - t u3) := by
            positivity
          have hneg : (q 4) * ((t k - t u0) * (t k - t u1) * (t k - t u2) * (t k - t u3)) < 0 :=
            mul_neg_of_neg_of_pos hq4_neg hprod
          linarith [hq_nonneg k]
        have hu12_adj : u2.1 = u1.1 + 1 := by
          by_contra hne
          have hgap : u1.1 + 1 < u2.1 := by omega
          let k : Fin n := ⟨u1.1 + 1, by have := u2.2; omega⟩
          have h1k : t u1 < t k := ht (show u1 < k by change u1.1 < u1.1 + 1; omega)
          have hk2 : t k < t u2 := ht (show k < u2 by exact hgap)
          have f1 : 0 < t k - t u0 := by linarith
          have f2 : 0 < t k - t u1 := by linarith
          have f3 : t k - t u2 < 0 := by linarith
          have f4 : t k - t u3 < 0 := by linarith
          have hp12 : 0 < (t k - t u0) * (t k - t u1) := mul_pos f1 f2
          have hp34 : 0 < (t k - t u2) * (t k - t u3) := mul_pos_of_neg_of_neg f3 f4
          have hprod : 0 < (t k - t u0) * (t k - t u1) * (t k - t u2) * (t k - t u3) := by
            nlinarith
          have hneg : (q 4) * ((t k - t u0) * (t k - t u1) * (t k - t u2) * (t k - t u3)) < 0 :=
            mul_neg_of_neg_of_pos hq4_neg hprod
          linarith [hq_nonneg k]
        apply mem_union_right
        let c : Fin (n - 3) := ⟨u1.1 - 1, by omega⟩
        refine mem_image.mpr ⟨c, mem_univ c, ?_⟩
        rw [hF_eq4]
        unfold galeBdTrace
        have e0 : (⟨0, by omega⟩ : Fin n) = u0 := Fin.ext hu0_zero.symm
        have e1 : (⟨c.1 + 1, by omega⟩ : Fin n) = u1 := Fin.ext (by dsimp [c]; omega)
        have e2 : (⟨c.1 + 2, by omega⟩ : Fin n) = u2 := Fin.ext (by dsimp [c]; omega)
        have e3 : (⟨n - 1, by omega⟩ : Fin n) = u3 := Fin.ext hu3_last.symm
        rw [e0, e1, e2, e3]
      · -- 0 < q 4：内部 Gale 迹 {a, a+1, b+1, b+2}
        have hu01_adj : u1.1 = u0.1 + 1 := by
          by_contra hne
          have hgap : u0.1 + 1 < u1.1 := by omega
          let k : Fin n := ⟨u0.1 + 1, by have := u1.2; omega⟩
          have h0k : t u0 < t k := ht (show u0 < k by change u0.1 < u0.1 + 1; omega)
          have hk1 : t k < t u1 := ht (show k < u1 by exact hgap)
          have f1 : 0 < t k - t u0 := by linarith
          have f2 : t k - t u1 < 0 := by linarith
          have f3 : t k - t u2 < 0 := by linarith
          have f4 : t k - t u3 < 0 := by linarith
          have hn12 : (t k - t u0) * (t k - t u1) < 0 := mul_neg_of_pos_of_neg f1 f2
          have hp34 : 0 < (t k - t u2) * (t k - t u3) := mul_pos_of_neg_of_neg f3 f4
          have hprod : (t k - t u0) * (t k - t u1) * (t k - t u2) * (t k - t u3) < 0 := by
            nlinarith
          have hneg : (q 4) * ((t k - t u0) * (t k - t u1) * (t k - t u2) * (t k - t u3)) < 0 :=
            mul_neg_of_pos_of_neg hq4_pos hprod
          linarith [hq_nonneg k]
        have hu23_adj : u3.1 = u2.1 + 1 := by
          by_contra hne
          have hgap : u2.1 + 1 < u3.1 := by omega
          let k : Fin n := ⟨u2.1 + 1, by have := u3.2; omega⟩
          have h2k : t u2 < t k := ht (show u2 < k by change u2.1 < u2.1 + 1; omega)
          have hk3 : t k < t u3 := ht (show k < u3 by exact hgap)
          have f1 : 0 < t k - t u0 := by linarith
          have f2 : 0 < t k - t u1 := by linarith
          have f3 : 0 < t k - t u2 := by linarith
          have f4 : t k - t u3 < 0 := by linarith
          have hp123 : 0 < (t k - t u0) * (t k - t u1) * (t k - t u2) := by positivity
          have hprod : (t k - t u0) * (t k - t u1) * (t k - t u2) * (t k - t u3) < 0 :=
            mul_neg_of_pos_of_neg hp123 f4
          have hneg : (q 4) * ((t k - t u0) * (t k - t u1) * (t k - t u2) * (t k - t u3)) < 0 :=
            mul_neg_of_pos_of_neg hq4_pos hprod
          linarith [hq_nonneg k]
        apply mem_union_left
        let a : Fin (n - 2) := ⟨u0.1, by have := u3.2; omega⟩
        let b : Fin (n - 2) := ⟨u2.1 - 1, by have := u3.2; omega⟩
        refine mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_univ _, by dsimp [a, b]; omega⟩, ?_⟩
        rw [hF_eq4]
        unfold galeIntTrace
        have e0 : (⟨a.1, by omega⟩ : Fin n) = u0 := Fin.ext rfl
        have e1 : (⟨a.1 + 1, by omega⟩ : Fin n) = u1 := Fin.ext hu01_adj.symm
        have e2 : (⟨b.1 + 1, by omega⟩ : Fin n) = u2 := Fin.ext (by dsimp [b]; omega)
        have e3 : (⟨b.1 + 2, by omega⟩ : Fin n) = u3 := Fin.ext (by dsimp [b]; omega)
        rw [e0, e1, e2, e3]
    · -- (b) Gale 实现性：galeFacetSet n hn4 ⊆ facets4D P
      -- 先证通用引理：任意四个严格递增下标 {u0, u1, u2, u3} 若属于 exposedFacesOn P univ，则必满足 finrank L(F) = 1
      have h_rank1_of_exposed4 (u0 u1 u2 u3 : Fin n)
          (h01 : u0.1 < u1.1) (h12 : u1.1 < u2.1) (h23 : u2.1 < u3.1)
          (hexp : ({u0, u1, u2, u3} : Finset (Fin n)) ∈ exposedFacesOn P univ) :
          ({u0, u1, u2, u3} : Finset (Fin n)) ∈ facets4D P := by
        let F : Finset (Fin n) := {u0, u1, u2, u3}
        refine mem_filter.mpr ⟨hexp, ?_⟩
        -- 上界 finrank ≤ 1：L(F) 包含在单向量生成的一维子空间内
        let qm := monicQuarticCoeffs (t u0) (t u1) (t u2) (t u3)
        let vF : Space4 := linearPart4 (Φ qm)
        have hL_le : orthDiffSubspace P F ≤ Submodule.span ℝ {vF} := by
          intro c hc
          have hc_orth := (mem_orthDiffSubspace P F c).mp hc
          let w := affineLift4 c (-⟪toSpace4 (P u0), c⟫)
          let q := Φ.symm w
          have hΦq : Φ q = w := Φ.apply_symm_apply w
          have hroot {v : Fin n} (hv : v ∈ F) : evalQuartic q (t v) = 0 := by
            rw [← heval q v, hΦq, homogeneous4_inner_affineLift4]
            have h0 := hc_orth v hv u0 (by simp [F])
            rw [real_inner_comm, inner_sub_left] at h0
            have hdiff0 : ⟪toSpace4 (P v), c⟫ + -⟪toSpace4 (P u0), c⟫ = 0 := by linarith
            rw [hdiff0, mul_zero]
          have hfac := quartic_factor_of_four_roots q (ht h01) (ht h12) (ht h23)
            (hroot (by simp [F])) (hroot (by simp [F])) (hroot (by simp [F])) (hroot (by simp [F]))
          have hw_smul : w = (q 4) • Φ qm := by
            rw [← hΦq]
            conv_lhs => rw [hfac]
            rw [map_smul]
          have hc_eq : c = (q 4) • vF := by
            ext idx
            have hcoord : w ⟨idx.1, by omega⟩ = ((q 4) • Φ qm) ⟨idx.1, by omega⟩ :=
              congrFun (congrArg WithLp.ofLp hw_smul) ⟨idx.1, by omega⟩
            fin_cases idx <;> simpa [w, affineLift4, vF, linearPart4] using hcoord
          rw [hc_eq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton vF))
        have h_le1 : Module.finrank ℝ (orthDiffSubspace P F) ≤ 1 := by
          by_cases hvF0 : vF = 0
          · have hbot : Submodule.span ℝ ({vF} : Set Space4) = ⊥ := by rw [hvF0]; simp
            have h0 := Submodule.finrank_mono hL_le
            rw [hbot, finrank_bot] at h0
            omega
          · exact le_trans (Submodule.finrank_mono hL_le) (finrank_span_singleton hvF0).le
        -- 下界 1 ≤ finrank：暴露 F 的法向量 c ≠ 0（因 |F| = 4 < 5 ≤ n）且 c ∈ L(F)
        obtain ⟨c, hc_arg⟩ := (mem_exposedFacesOn_iff P univ F).mp hexp
        have hc_in_L : c ∈ orthDiffSubspace P F := by
          rw [mem_orthDiffSubspace]
          intro i hi j hj
          rw [← hc_arg] at hi hj
          have h1 := (mem_filter.mp hi).2 j (mem_univ j)
          have h2 := (mem_filter.mp hj).2 i (mem_univ i)
          rw [real_inner_comm, inner_sub_left]
          linarith
        have hc_ne0 : c ≠ 0 := by
          intro hc0
          subst hc0
          have harg0 : argminOn P univ 0 = univ := by
            ext k; simp [argminOn]
          rw [harg0] at hc_arg
          have hcardF : F.card = 4 := strict4_card_aux u0 u1 u2 u3 h01 h12 h23
          have hcardU : (univ : Finset (Fin n)).card = n := by rw [card_univ, Fintype.card_fin]
          rw [← hc_arg, hcardU] at hcardF
          omega
        have h_ge1 : 1 ≤ Module.finrank ℝ (orthDiffSubspace P F) := by
          rw [← finrank_span_singleton (K := ℝ) hc_ne0]
          refine Submodule.finrank_mono (fun x hx => ?_)
          rw [Submodule.mem_span_singleton] at hx
          obtain ⟨a, rfl⟩ := hx
          exact Submodule.smul_mem _ a hc_in_L
        exact le_antisymm h_le1 h_ge1
      -- 对 galeFacetSet 中每个元素分别验证四次支撑非负性与精确零迹
      intro F hF
      rcases mem_union.mp hF with h_int | h_bd
      · obtain ⟨ab, hab, rfl⟩ := mem_image.mp h_int
        have hlt : ab.1.1 < ab.2.1 := (mem_filter.mp hab).2
        let u0 : Fin n := ⟨ab.1.1, by omega⟩
        let u1 : Fin n := ⟨ab.1.1 + 1, by omega⟩
        let u2 : Fin n := ⟨ab.2.1 + 1, by omega⟩
        let u3 : Fin n := ⟨ab.2.1 + 2, by omega⟩
        apply h_rank1_of_exposed4 u0 u1 u2 u3 (by simp [u0, u1]) (by simp [u1, u2]; omega)
          (by simp [u2, u3])
        rw [mem_exposedFacesOn_univ_iff_supportTrace hn0 P]
        let q := monicQuarticCoeffs (t u0) (t u1) (t u2) (t u3)
        refine ⟨⟨u0, by simp [u0]⟩, Φ q, fun k => ?_, ?_⟩
        · rw [h_inner_eq, evalQuartic_monicQuarticCoeffs]
          have h1 := strictMono_consecutive_mul_nonneg ht k ab.1.1 (by omega)
          have h2 := strictMono_consecutive_mul_nonneg ht k (ab.2.1 + 1) (by omega)
          have hmul : (t k - t u0) * (t k - t u1) * (t k - t u2) * (t k - t u3) =
              ((t k - t u0) * (t k - t u1)) * ((t k - t u2) * (t k - t u3)) := by ring
          rw [hmul]
          exact div_nonneg (mul_nonneg h1 h2) (hpos k).le
        · ext k
          dsimp only [q]
          simp only [supportTrace, Function.comp_apply, mem_filter, mem_univ, true_and,
            mem_insert, mem_singleton, h_inner_eq, evalQuartic_monicQuarticCoeffs,
            div_eq_zero_iff, (hpos k).ne', or_false, mul_eq_zero, sub_eq_zero, ht.injective.eq_iff]
          tauto
      · obtain ⟨c, _, rfl⟩ := mem_image.mp h_bd
        have hc := c.2
        let u0 : Fin n := ⟨0, by omega⟩
        let u1 : Fin n := ⟨c.1 + 1, by omega⟩
        let u2 : Fin n := ⟨c.1 + 2, by omega⟩
        let u3 : Fin n := ⟨n - 1, by omega⟩
        apply h_rank1_of_exposed4 u0 u1 u2 u3 (by simp [u0, u1]) (by simp [u1, u2])
          (by simp [u2, u3]; omega)
        rw [mem_exposedFacesOn_univ_iff_supportTrace hn0 P]
        let q := (-1 : ℝ) • monicQuarticCoeffs (t u0) (t u1) (t u2) (t u3)
        have hq_ev (k : Fin n) : evalQuartic q (t k) =
            ((t k - t u0) * (t u3 - t k)) * ((t k - t u1) * (t k - t u2)) := by
          dsimp only [q]
          rw [evalQuartic_smul, evalQuartic_monicQuarticCoeffs]
          ring
        refine ⟨⟨u0, by simp [u0]⟩, Φ q, fun k => ?_, ?_⟩
        · rw [h_inner_eq, hq_ev]
          have hk0 : t u0 ≤ t k := ht.monotone (show u0 ≤ k by exact Nat.zero_le k.1)
          have hk3 : t k ≤ t u3 := ht.monotone (show k ≤ u3 by change k.1 ≤ n - 1; omega)
          have hend : 0 ≤ (t k - t u0) * (t u3 - t k) := mul_nonneg (by linarith) (by linarith)
          have hmid := strictMono_consecutive_mul_nonneg ht k (c.1 + 1) (by omega)
          exact div_nonneg (mul_nonneg hend hmid) (hpos k).le
        · ext k
          simp only [supportTrace, Function.comp_apply, mem_filter, mem_univ, true_and,
            mem_insert, mem_singleton, h_inner_eq, hq_ev,
            div_eq_zero_iff, (hpos k).ne', or_false, mul_eq_zero, sub_eq_zero]
          constructor
          · rintro ((h0 | h3) | (h1 | h2))
            · left; exact ht.injective h0
            · right; right; right; exact ht.injective h3.symm
            · right; left; exact ht.injective h1
            · right; right; left; exact ht.injective h2
          · rintro (rfl | rfl | rfl | rfl) <;> simp
  -- 5. 由 galeFacetSet 基数与无条件 4D Euler 关系立即读出 f₃ = n(n-3)/2 与 f₂ = n(n-3)！
  obtain ⟨hgale_card, _⟩ := galeFacetSet_card_and_size n hn
  have hfacets_card : (facets4D P).card = n * (n - 3) / 2 := by
    rw [hfacets_eq]; exact hgale_card
  obtain ⟨_, _, heu4, _, _, _, _⟩ := unconditional_rich_facets_of_4d_vertices P hfull pointSep
  have hridges_card : (ridges4D P).card = n * (n - 3) := by
    rw [hexpPairs, card_powersetCard, card_univ, Fintype.card_fin, Nat.cast_choose_two,
        hfacets_card] at heu4
    obtain ⟨_, h_two_mul⟩ := gale_count_identities_aux n hn4
    have h_f2_cast : ((n * (n - 3) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 3) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
    have h_m_cast : (2 : ℝ) * ((n * (n - 3) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 3) := by
      have h2r : (((2 * (n * (n - 3) / 2) : ℕ) : ℝ)) = ((n * (n - 3) : ℕ) : ℝ) := by
        exact_mod_cast h_two_mul
      rw [Nat.cast_mul] at h2r
      linarith [h2r, h_f2_cast]
    have h_ridge_real : ((ridges4D P).card : ℝ) = ((n * (n - 3) : ℕ) : ℝ) := by linarith
    exact_mod_cast h_ridge_real
  exact ⟨hfull, pointSep, hexpPairs, hfacets_eq, hfacets_card, hridges_card⟩

/-! ### 4. 实四维矩曲线 `moment4Curve n` 的 Gale 维面穷尽性与无条件常数 `8` 紧性 -/

/-- 标准多项式矩曲线的五维齐次线性同构 `Φ_poly : (Fin 5 → ℝ) ≃ₗ[ℝ] LiftSpace`。 -/
def polyQuarticEquiv : (Fin 5 → ℝ) ≃ₗ[ℝ] LiftSpace where
  toFun q := quarticLift (q 0) (q 1) (q 2) (q 3) (q 4)
  invFun w := ![w 4, w 0, w 1, w 2, w 3]
  map_add' q1 q2 := by
    ext idx; fin_cases idx <;> simp [quarticLift]
  map_smul' r q := by
    ext idx; fin_cases idx <;> simp [quarticLift]
  left_inv q := by
    funext idx; fin_cases idx <;> simp [quarticLift]
  right_inv w := by
    ext idx; fin_cases idx <;> simp [quarticLift]

/-- **命题 4.3(1)–(3)（实四维矩曲线 Gale 维面精确穷尽性与 `f`-向量完全定理）**：
    对一切 `n ≥ 5`，实四维矩曲线 `moment4Curve n` 不仅实现 `n(n - 3)/2` 个 Gale 四面体维面，
    而且其**全体**三维暴露维面集 `facets4D (moment4Curve n)` **精确等于** `galeFacetSet n`（无任何额外维面），
    完整满足 `f₀ = n, f₁ = C(n, 2), f₂ = n(n - 3), f₃ = n(n - 3)/2` 与 `4² · f_{≥ 4} = 8n(n - 3)`！ -/
theorem moment4_complete_gale_exhaustiveness (n : ℕ) (hn : 5 ≤ n) :
    let P := moment4Curve n
    orthDiffSubspace P univ = ⊥ ∧
    exposedPairs (homogeneous4 ∘ P) = (univ : Finset (Fin n)).powersetCard 2 ∧
    facets4D P = galeFacetSet n (by omega) ∧
    (facets4D P).card = n * (n - 3) / 2 ∧
    (ridges4D P).card = n * (n - 3) ∧
    (∀ F ∈ facets4D P, F.card = 4) ∧
    (4 : ℝ) ^ 2 * (((facets4D P).filter (fun F => 4 ≤ F.card)).card : ℝ) =
      8 * (n : ℝ) * ((n : ℝ) - 3) := by
  dsimp only
  let P := moment4Curve n
  have ht : StrictMono (fun i : Fin n => (i.1 : ℝ)) := fun i j hij =>
    Nat.cast_lt.mpr (show i.1 < j.1 from hij)
  have hev : ∀ (q : Fin 5 → ℝ) (k : Fin n),
      (1 : ℝ) * ⟪homogeneous4 (P k), polyQuarticEquiv q⟫ = evalQuartic q (k.1 : ℝ) := by
    intro q k
    simp [P, moment4Curve, moment4Pt, polyQuarticEquiv, quarticLift, homogeneous4, evalQuartic,
      PiLp.inner_apply, Fin.sum_univ_succ]
    ring
  obtain ⟨hfull, _, hexp, hfac, hf3, hf2⟩ :=
    quarticCurve_complete_characterization hn P (fun i => (i.1 : ℝ)) ht
      (fun _ => 1) (fun _ => zero_lt_one) polyQuarticEquiv hev
  obtain ⟨_, hcard4_gale⟩ := galeFacetSet_card_and_size n hn
  have hcard4 : ∀ F ∈ facets4D P, F.card = 4 := fun F hF => hcard4_gale F (hfac ▸ hF)
  have hfilt : (facets4D P).filter (fun F => 4 ≤ F.card) = facets4D P :=
    filter_eq_self.mpr fun F hF => (hcard4 F hF).ge
  have heq8 : (4 : ℝ) ^ 2 * (((facets4D P).filter (fun F => 4 ≤ F.card)).card : ℝ) =
      8 * (n : ℝ) * ((n : ℝ) - 3) := by
    rw [hfilt, hf3]
    obtain ⟨_, h_two_mul⟩ := gale_count_identities_aux n (by omega)
    have h_f2_cast : ((n * (n - 3) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 3) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
    have h_m_cast : (2 : ℝ) * ((n * (n - 3) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 3) := by
      have h2r : (((2 * (n * (n - 3) / 2) : ℕ) : ℝ)) = ((n * (n - 3) : ℕ) : ℝ) := by
        exact_mod_cast h_two_mul
      rw [Nat.cast_mul] at h2r
      linarith [h2r, h_f2_cast]
    linarith
  exact ⟨hfull, hexp, hfac, hf3, hf2, hcard4, heq8⟩

/-- **无 Euler 前提的真四维凸多胞体常数 `8` 最优性定理**：
    在彻底消除所有外部 Euler/脊面前提后，对任意 `C < 8`，
    不存在形如 `r² · |{F ∈ facets4D P : |F| ≥ r}| ≤ C n²` 的普适满维四维多胞体上界！ -/
theorem sharp_constant_eight_polytope4D (C : ℝ) (hC : C < 8) :
    ¬ (∀ (n : ℕ), 5 ≤ n →
        ∀ (P : Fin n → Fin 4 → ℝ),
          orthDiffSubspace P univ = ⊥ →
          (∀ i j : Fin n, i ≠ j → ∃ w : LiftSpace,
            ⟪homogeneous4 (P i), w⟫ = 0 ∧ 0 < ⟪homogeneous4 (P j), w⟫ ∧
            ∀ k : Fin n, 0 ≤ ⟪homogeneous4 (P k), w⟫) →
          (4 : ℝ) ^ 2 * (((facets4D P).filter (fun F => 4 ≤ F.card)).card : ℝ) ≤
            C * (n : ℝ) ^ 2) := by
  intro h_univ
  obtain ⟨k, hk⟩ := exists_nat_gt (24 / (8 - C))
  let N := max k 5
  have hN5 : 5 ≤ N := le_max_right k 5
  have hNk : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left k 5
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h_gt24 : 24 < (8 - C) * (N : ℝ) := by
    have hk' := (div_lt_iff₀ (by linarith : 0 < 8 - C)).mp hk
    nlinarith
  obtain ⟨hfull, _, _, _, _, _, heq8⟩ := moment4_complete_gale_exhaustiveness N hN5
  have h_leC := h_univ N hN5 (moment4Curve N) hfull (moment4Curve_pointSep N)
  rw [heq8] at h_leC
  nlinarith [mul_lt_mul_of_pos_right h_gt24 hN_pos]

/-! ### 5. 单位球面 `𝕊³` 上的三角矩曲线 `σ₄(θ)` 实现 -/

/-- `𝕊³` 三角矩曲线单点 `σ₄(θ) = (cos θ, sin θ, cos 2θ, sin 2θ) / √2`。 -/
def trigMoment4Pt (θ : ℝ) : Fin 4 → ℝ :=
  vec4R (Real.cos θ / Real.sqrt 2)
        (Real.sin θ / Real.sqrt 2)
        (Real.cos (2 * θ) / Real.sqrt 2)
        (Real.sin (2 * θ) / Real.sqrt 2)

/-- 角度序列 `θ : Fin n → ℝ` 采样的 `𝕊³` 三角矩曲线。 -/
def trigMoment4Curve {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) : Fin 4 → ℝ :=
  trigMoment4Pt (θ i)

/-- `trigMoment4Pt θ` 恒位于单位三维球面 `𝕊³ ⊂ ℝ⁴` 上（欧氏范数精确等于 `1`）。 -/
theorem trigMoment4Pt_norm_eq_one (θ : ℝ) :
    ‖toSpace4 (trigMoment4Pt θ)‖ = 1 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h_inner : ⟪toSpace4 (trigMoment4Pt θ), toSpace4 (trigMoment4Pt θ)⟫ = 1 := by
    simp only [toSpace4, PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      RCLike.inner_apply, conj_trivial]
    change (Real.cos θ / Real.sqrt 2) * (Real.cos θ / Real.sqrt 2) +
      ((Real.sin θ / Real.sqrt 2) * (Real.sin θ / Real.sqrt 2) +
        ((Real.cos (2 * θ) / Real.sqrt 2) * (Real.cos (2 * θ) / Real.sqrt 2) +
          ((Real.sin (2 * θ) / Real.sqrt 2) * (Real.sin (2 * θ) / Real.sqrt 2) + 0))) = 1
    have h1 := Real.cos_sq_add_sin_sq θ
    have h2 := Real.cos_sq_add_sin_sq (2 * θ)
    have h_alg :
        (Real.cos θ / Real.sqrt 2) * (Real.cos θ / Real.sqrt 2) +
          ((Real.sin θ / Real.sqrt 2) * (Real.sin θ / Real.sqrt 2) +
            ((Real.cos (2 * θ) / Real.sqrt 2) * (Real.cos (2 * θ) / Real.sqrt 2) +
              ((Real.sin (2 * θ) / Real.sqrt 2) * (Real.sin (2 * θ) / Real.sqrt 2) + 0))) =
        ((Real.cos θ ^ 2 + Real.sin θ ^ 2) + (Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2)) /
          (Real.sqrt 2 ^ 2) := by
      ring
    rw [h_alg, h1, h2, hsq2]
    norm_num
  rw [real_inner_self_eq_norm_sq] at h_inner
  have hnn : 0 ≤ ‖toSpace4 (trigMoment4Pt θ)‖ := norm_nonneg _
  nlinarith

/-- 三角矩曲线半角代换 `t = sin(θ/2) / cos(θ/2)` 对应的五维齐次线性同构 `Φ_trig`。 -/
def trigQuarticEquiv : (Fin 5 → ℝ) ≃ₗ[ℝ] LiftSpace where
  toFun q :=
    WithLp.toLp 2 (vec5R (Real.sqrt 2 * ((q 0 - q 4) / 2))
                         (Real.sqrt 2 * ((q 1 + q 3) / 4))
                         (Real.sqrt 2 * ((q 0 - q 2 + q 4) / 8))
                         (Real.sqrt 2 * ((q 1 - q 3) / 8))
                         ((3 * q 0 + q 2 + 3 * q 4) / 8))
  invFun w :=
    let a0 := w 0 / Real.sqrt 2
    let a1 := w 1 / Real.sqrt 2
    let a2 := w 2 / Real.sqrt 2
    let a3 := w 3 / Real.sqrt 2
    let a4 := w 4
    vec5R (a0 + a2 + a4)
          (2 * a1 + 4 * a3)
          (-6 * a2 + 2 * a4)
          (2 * a1 - 4 * a3)
          (-a0 + a2 + a4)
  map_add' q1 q2 := by
    ext idx
    fin_cases idx <;>
      (simp only [Pi.add_apply, PiLp.add_apply]; dsimp [vec5R]; ring)
  map_smul' r q := by
    ext idx
    fin_cases idx <;>
      (simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply];
       dsimp [vec5R]; ring)
  left_inv q := by
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    funext idx
    fin_cases idx <;>
      (dsimp [vec5R]; field_simp [hsqrt_ne]; ring)
  right_inv w := by
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext idx
    fin_cases idx <;>
      (dsimp [vec5R]; field_simp [hsqrt_ne]; ring)

private theorem trig_half_angle_identities {θ : ℝ} (hpos : 0 < θ) (hlt : θ < Real.pi) :
    let c := Real.cos (θ / 2)
    let s := Real.sin (θ / 2)
    let t := s / c
    0 < c ∧
    (1 + t ^ 2) * Real.cos θ = 1 - t ^ 2 ∧
    (1 + t ^ 2) * Real.sin θ = 2 * t ∧
    (1 + t ^ 2) ^ 2 * Real.cos (2 * θ) = 1 - 6 * t ^ 2 + t ^ 4 ∧
    (1 + t ^ 2) ^ 2 * Real.sin (2 * θ) = 4 * t - 4 * t ^ 3 := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc_ne : Real.cos (θ / 2) ≠ 0 := hc_pos.ne'
  have hs2 : Real.sin (θ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  have h1t2 : 1 + (Real.sin (θ / 2) / Real.cos (θ / 2)) ^ 2 = 1 / Real.cos (θ / 2) ^ 2 := by
    field_simp [hc_ne]
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  have hθ : θ = 2 * (θ / 2) := by ring
  have hcos1 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    conv_lhs => rw [hθ]
    exact Real.cos_two_mul (θ / 2)
  have hsin1 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [hθ]
    exact Real.sin_two_mul (θ / 2)
  have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  refine ⟨hc_pos, ?_, ?_, ?_, ?_⟩
  · rw [h1t2, hcos1, div_pow, hs2]; field_simp [hc_ne]; ring
  · rw [h1t2, hsin1]; field_simp [hc_ne]
  · rw [h1t2, hcos2, hcos1, div_pow, div_pow, div_pow]
    have hs4 : Real.sin (θ / 2) ^ 4 = (Real.sin (θ / 2) ^ 2) ^ 2 := by ring
    rw [hs4, hs2]; field_simp [hc_ne]; ring
  · rw [h1t2, hsin2, hsin1, hcos1, div_pow, div_pow]
    have hs3 : Real.sin (θ / 2) ^ 3 = Real.sin (θ / 2) * Real.sin (θ / 2) ^ 2 := by ring
    rw [hs3, hs2]; field_simp [hc_ne]; ring

/-- **命题 4.3(3)（`𝕊³` 内接三角矩曲线 Gale 维面精确同构实现定理）**：
    对一切 `n ≥ 5` 及 `(0, π)` 内任意严格递增角度序列 `0 < θ₀ < θ₁ < ... < θ_{n-1} < π`，
    球面曲线 `V = trigMoment4Curve θ` 全部顶点严格位于单位球面 `𝕊³` 上，
    且无条件满足满维性、完全 2-邻接性，其三维暴露维面族 `facets4D V` **精确等于** `galeFacetSet n`
    （共 `n(n - 3)/2` 个四面体维面，达到最优常数 `8` 等号 `4² · f_{≥ 4} = 8n(n - 3)`）！ -/
theorem trigMoment4Curve_on_S3_complete_gale {n : ℕ} (hn : 5 ≤ n)
    (θ : Fin n → ℝ) (hθ_mono : StrictMono θ)
    (hθ_pos : ∀ i : Fin n, 0 < θ i) (hθ_lt_pi : ∀ i : Fin n, θ i < Real.pi) :
    let V := trigMoment4Curve θ
    (∀ i : Fin n, ‖toSpace4 (V i)‖ = 1) ∧
    orthDiffSubspace V univ = ⊥ ∧
    exposedPairs (homogeneous4 ∘ V) = (univ : Finset (Fin n)).powersetCard 2 ∧
    facets4D V = galeFacetSet n (by omega) ∧
    (facets4D V).card = n * (n - 3) / 2 ∧
    (ridges4D V).card = n * (n - 3) ∧
    (∀ F ∈ facets4D V, F.card = 4) ∧
    (4 : ℝ) ^ 2 * (((facets4D V).filter (fun F => 4 ≤ F.card)).card : ℝ) =
      8 * (n : ℝ) * ((n : ℝ) - 3) := by
  dsimp only
  let V := trigMoment4Curve θ
  let t (k : Fin n) : ℝ := Real.sin (θ k / 2) / Real.cos (θ k / 2)
  let posScale (k : Fin n) : ℝ := (1 + (t k) ^ 2) ^ 2
  have hposScale (k : Fin n) : 0 < posScale k := by dsimp [posScale]; positivity
  -- 证明半角正切参数 t 严格递增
  have ht_mono : StrictMono t := by
    intro i j hij
    have hθ_ij : θ i < θ j := hθ_mono hij
    have hci : 0 < Real.cos (θ i / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_pos i, Real.pi_pos], by linarith [hθ_lt_pi i]⟩
    have hcj : 0 < Real.cos (θ j / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_pos j, Real.pi_pos], by linarith [hθ_lt_pi j]⟩
    have hdiff_sin : 0 < Real.sin (θ j / 2 - θ i / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ_pos i, hθ_lt_pi j])
    rw [Real.sin_sub] at hdiff_sin
    dsimp [t]
    rw [div_lt_div_iff₀ hci hcj]
    linarith
  -- 验证正权多项式求值恒等式
  have hev : ∀ (q : Fin 5 → ℝ) (k : Fin n),
      posScale k * ⟪homogeneous4 (V k), trigQuarticEquiv q⟫ = evalQuartic q (t k) := by
    intro q k
    obtain ⟨_, hid1, hid2, hid3, hid4⟩ := trig_half_angle_identities (hθ_pos k) (hθ_lt_pi k)
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h1_t2 : (1 + (t k) ^ 2) ^ 2 * Real.cos (θ k) = (1 + (t k) ^ 2) * (1 - (t k) ^ 2) := by
      calc (1 + (t k) ^ 2) ^ 2 * Real.cos (θ k)
          = (1 + (t k) ^ 2) * ((1 + (t k) ^ 2) * Real.cos (θ k)) := by ring
        _ = (1 + (t k) ^ 2) * (1 - (t k) ^ 2) := by rw [hid1]
    have h2_t2 : (1 + (t k) ^ 2) ^ 2 * Real.sin (θ k) = (1 + (t k) ^ 2) * (2 * t k) := by
      calc (1 + (t k) ^ 2) ^ 2 * Real.sin (θ k)
          = (1 + (t k) ^ 2) * ((1 + (t k) ^ 2) * Real.sin (θ k)) := by ring
        _ = (1 + (t k) ^ 2) * (2 * t k) := by rw [hid2]
    simp only [PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, RCLike.inner_apply,
      conj_trivial]
    dsimp only [posScale, V, trigMoment4Curve, trigMoment4Pt, homogeneous4, trigQuarticEquiv,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, evalQuartic, vec4R, vec5R,
      WithLp.ofLp_toLp, Fin.isValue]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ_zero_eq_one]
    have h_hom2 : (![trigMoment4Pt (θ k) 0, trigMoment4Pt (θ k) 1, trigMoment4Pt (θ k) 2,
        trigMoment4Pt (θ k) 3, (1 : ℝ)] : Fin 5 → ℝ) 2 = Real.cos (2 * θ k) / Real.sqrt 2 := rfl
    have h_hom3 : (![trigMoment4Pt (θ k) 0, trigMoment4Pt (θ k) 1, trigMoment4Pt (θ k) 2,
        trigMoment4Pt (θ k) 3, (1 : ℝ)] : Fin 5 → ℝ) 3 = Real.sin (2 * θ k) / Real.sqrt 2 := rfl
    have h_hom4 : (![trigMoment4Pt (θ k) 0, trigMoment4Pt (θ k) 1, trigMoment4Pt (θ k) 2,
        trigMoment4Pt (θ k) 3, (1 : ℝ)] : Fin 5 → ℝ) 4 = 1 := rfl
    change (1 + t k ^ 2) ^ 2 *
      ((Real.sqrt 2 * ((q 0 - q 4) / 2)) * (Real.cos (θ k) / Real.sqrt 2) +
        ((Real.sqrt 2 * ((q 1 + q 3) / 4)) * (Real.sin (θ k) / Real.sqrt 2) +
          ((Real.sqrt 2 * ((q 0 - q 2 + q 4) / 8)) * (Real.cos (2 * θ k) / Real.sqrt 2) +
            ((Real.sqrt 2 * ((q 1 - q 3) / 8)) * (Real.sin (2 * θ k) / Real.sqrt 2) +
              (((3 * q 0 + q 2 + 3 * q 4) / 8) * 1 + 0))))) =
      q 0 + q 1 * t k + q 2 * t k ^ 2 + q 3 * t k ^ 3 + q 4 * t k ^ 4
    have cancel_sqrt' (a b : ℝ) : (Real.sqrt 2 * b) * (a / Real.sqrt 2) = a * b := by
      field_simp [hsqrt_ne]
    rw [cancel_sqrt', cancel_sqrt', cancel_sqrt', cancel_sqrt']
    calc (1 + t k ^ 2) ^ 2 *
          (Real.cos (θ k) * ((q 0 - q 4) / 2) +
            (Real.sin (θ k) * ((q 1 + q 3) / 4) +
              (Real.cos (2 * θ k) * ((q 0 - q 2 + q 4) / 8) +
                (Real.sin (2 * θ k) * ((q 1 - q 3) / 8) +
                  ((3 * q 0 + q 2 + 3 * q 4) / 8 * 1 + 0)))))
        = ((1 + t k ^ 2) ^ 2 * Real.cos (θ k)) * ((q 0 - q 4) / 2) +
          ((1 + t k ^ 2) ^ 2 * Real.sin (θ k)) * ((q 1 + q 3) / 4) +
          ((1 + t k ^ 2) ^ 2 * Real.cos (2 * θ k)) * ((q 0 - q 2 + q 4) / 8) +
          ((1 + t k ^ 2) ^ 2 * Real.sin (2 * θ k)) * ((q 1 - q 3) / 8) +
          (1 + t k ^ 2) ^ 2 * ((3 * q 0 + q 2 + 3 * q 4) / 8) := by ring
      _ = q 0 + q 1 * t k + q 2 * t k ^ 2 + q 3 * t k ^ 3 + q 4 * t k ^ 4 := by
          rw [h1_t2, h2_t2, hid3, hid4]; ring
  obtain ⟨hfull, _, hexp, hfac, hf3, hf2⟩ :=
    quarticCurve_complete_characterization hn V t ht_mono posScale hposScale trigQuarticEquiv hev
  obtain ⟨_, hcard4_gale⟩ := galeFacetSet_card_and_size n hn
  have hcard4 : ∀ F ∈ facets4D V, F.card = 4 := fun F hF => hcard4_gale F (hfac ▸ hF)
  have hfilt : (facets4D V).filter (fun F => 4 ≤ F.card) = facets4D V :=
    filter_eq_self.mpr fun F hF => (hcard4 F hF).ge
  have heq8 : (4 : ℝ) ^ 2 * (((facets4D V).filter (fun F => 4 ≤ F.card)).card : ℝ) =
      8 * (n : ℝ) * ((n : ℝ) - 3) := by
    rw [hfilt, hf3]
    obtain ⟨_, h_two_mul⟩ := gale_count_identities_aux n (by omega)
    have h_f2_cast : ((n * (n - 3) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 3) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
    have h_m_cast : (2 : ℝ) * ((n * (n - 3) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 3) := by
      have h2r : (((2 * (n * (n - 3) / 2) : ℕ) : ℝ)) = ((n * (n - 3) : ℕ) : ℝ) := by
        exact_mod_cast h_two_mul
      rw [Nat.cast_mul] at h2r
      linarith [h2r, h_f2_cast]
    linarith
  exact ⟨fun i => trigMoment4Pt_norm_eq_one (θ i), hfull, hexp, hfac, hf3, hf2, hcard4, heq8⟩

/-! ### 6. `𝕊³` 内接四维多胞体无公共球极投影极点障碍定理 -/

private theorem finrank_inf_orth_ge_aux (W : Submodule ℝ Space4) (v : Space4) :
    Module.finrank ℝ W ≤
      Module.finrank ℝ (W ⊓ (Submodule.span ℝ {v})ᗮ : Submodule ℝ Space4) + 1 := by
  by_cases hall0 : ∀ y ∈ W, ⟪y, v⟫ = 0
  · have hW0 : (W ⊓ (Submodule.span ℝ {v})ᗮ : Submodule ℝ Space4) = W :=
      inf_eq_left.mpr fun y hy => (Submodule.mem_orthogonal _ _).mpr fun u hu => by
        rw [Submodule.mem_span_singleton] at hu
        obtain ⟨a, rfl⟩ := hu
        rw [real_inner_smul_left, real_inner_comm, hall0 y hy, mul_zero]
    rw [hW0]; omega
  · push Not at hall0
    obtain ⟨w, hw, hwv⟩ := hall0
    let φ : W →ₗ[ℝ] ℝ :=
      { toFun := fun y => ⟪(y : Space4), v⟫
        map_add' := fun x y => by simp [inner_add_left]
        map_smul' := fun r x => by simp [real_inner_smul_left] }
    have hrange : Module.finrank ℝ (LinearMap.range φ) = 1 := by
      have htop : LinearMap.range φ = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro r
        refine ⟨(r / ⟪w, v⟫) • ⟨w, hw⟩, ?_⟩
        simp [φ, real_inner_smul_left, div_mul_cancel₀ _ hwv]
      rw [htop, finrank_top, Module.finrank_self]
    have hker_equiv : LinearMap.ker φ ≃ₗ[ℝ] (W ⊓ (Submodule.span ℝ {v})ᗮ : Submodule ℝ Space4) :=
      { toFun := fun y => ⟨y.1.1, y.1.2, (Submodule.mem_orthogonal _ _).mpr fun u hu => by
          rw [Submodule.mem_span_singleton] at hu
          obtain ⟨a, rfl⟩ := hu
          have hy0 : ⟪(y.1 : Space4), v⟫ = 0 := y.2
          rw [real_inner_smul_left, real_inner_comm, hy0, mul_zero]⟩
        invFun := fun z => ⟨⟨z.1, z.2.1⟩, by
          have hmem : v ∈ Submodule.span ℝ ({v} : Set Space4) :=
            Submodule.subset_span (Set.mem_singleton v)
          have hz0 := (Submodule.mem_orthogonal _ z.1).mp z.2.2 v hmem
          simpa [φ, real_inner_comm] using hz0⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsum := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, LinearEquiv.finrank_eq hker_equiv] at hsum
    omega

/-- 仿射分离枢轴压缩引理：若 `c : Space4` 将 `p_inf` 与全体满维顶点 `P i` 严格分离（`⟪p_inf, c⟫ < ⟪P i, c⟫`），
    且 `finrank L(argmin c) ≤ d`，则可通过保持 `⟪p_inf - P i₀, ·⟫` 不变的正交枢轴步降至三维维面 `F ∈ facets4D P`！ -/
private theorem pivot_separating_to_facet {n : ℕ} (hn : 0 < n) (P : Fin n → Fin 4 → ℝ)
    (hfull : orthDiffSubspace P univ = ⊥) (p_inf : Fin 4 → ℝ) :
    ∀ (d : ℕ) (c : Space4),
      Module.finrank ℝ (orthDiffSubspace P (argminOn P univ c)) ≤ d →
      (∀ i : Fin n, ⟪toSpace4 p_inf, c⟫ < ⟪toSpace4 (P i), c⟫) →
      ∃ c_star : Space4,
        argminOn P univ c_star ∈ facets4D P ∧
        ∀ i : Fin n, ⟪toSpace4 p_inf, c_star⟫ < ⟪toSpace4 (P i), c_star⟫ := by
  intro d
  induction d with
  | zero =>
      intro c hd hsep
      have huniv : (univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
      obtain ⟨i0, hi0⟩ := argminOn_nonempty P huniv c
      have hc_in_L : c ∈ orthDiffSubspace P (argminOn P univ c) := by
        rw [mem_orthDiffSubspace]
        intro i hi j hj
        have h1 := (mem_filter.mp hi).2 j (mem_univ j)
        have h2 := (mem_filter.mp hj).2 i (mem_univ i)
        rw [real_inner_comm, inner_sub_left]; linarith
      have hrk0 : Module.finrank ℝ (orthDiffSubspace P (argminOn P univ c)) = 0 :=
        Nat.eq_zero_of_le_zero hd
      have hbot : orthDiffSubspace P (argminOn P univ c) = ⊥ :=
        (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot, hrk0])).symm
      have hc0 : c = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ hc_in_L)
      have hlt := hsep i0
      rw [hc0, inner_zero_right, inner_zero_right] at hlt
      exact False.elim (lt_irrefl 0 hlt)
  | succ d ih =>
      intro c hd hsep
      let F := argminOn P univ c
      have huniv : (univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
      obtain ⟨i0, hi0⟩ := argminOn_nonempty P huniv c
      by_cases h_le_d : Module.finrank ℝ (orthDiffSubspace P F) ≤ d
      · exact ih c h_le_d hsep
      · change Module.finrank ℝ (orthDiffSubspace P F) ≤ d + 1 at hd
        have hrk : Module.finrank ℝ (orthDiffSubspace P F) = d + 1 := by omega
        by_cases hd0 : d = 0
        · -- d + 1 = 1，已到达三维维面 facets4D P！
          subst hd0
          refine ⟨c, mem_filter.mpr ⟨(mem_exposedFacesOn_iff P univ F).mpr ⟨c, rfl⟩, hrk⟩, hsep⟩
        · -- d + 1 ≥ 2：在 L(F) ∩ span{p_inf - P i0}ᗮ 中取非零方向枢轴压缩维数
          let u_pole : Space4 := toSpace4 p_inf - toSpace4 (P i0)
          let K : Submodule ℝ Space4 := orthDiffSubspace P F ⊓ (Submodule.span ℝ {u_pole})ᗮ
          have hK_rk : 1 ≤ Module.finrank ℝ K := by
            have hge := finrank_inf_orth_ge_aux (orthDiffSubspace P F) u_pole
            change Module.finrank ℝ (orthDiffSubspace P F) ≤ Module.finrank ℝ K + 1 at hge
            omega
          have hK_ne_bot : K ≠ ⊥ := by
            intro hbot
            rw [hbot, finrank_bot] at hK_rk
            omega
          obtain ⟨d_raw, hd_mem, hd_ne⟩ := (Submodule.ne_bot_iff K).mp hK_ne_bot
          have hd_in_L : d_raw ∈ orthDiffSubspace P F := hd_mem.1
          have hd_pole : ⟪toSpace4 p_inf, d_raw⟫ = ⟪toSpace4 (P i0), d_raw⟫ := by
            have hm : u_pole ∈ Submodule.span ℝ ({u_pole} : Set Space4) :=
              Submodule.subset_span (Set.mem_singleton u_pole)
            have h0 := (Submodule.mem_orthogonal _ d_raw).mp hd_mem.2 u_pole hm
            dsimp [u_pole] at h0
            rw [inner_sub_left] at h0
            linarith
          -- 因 orthDiffSubspace P univ = ⊥ 且 d_raw ≠ 0，必存在 k1 使得 ⟪P k1, d_raw⟫ ≠ ⟪P i0, d_raw⟫
          have hex_diff : ∃ k1 : Fin n, ⟪toSpace4 (P k1), d_raw⟫ ≠ ⟪toSpace4 (P i0), d_raw⟫ := by
            by_contra hall_eq
            push Not at hall_eq
            have hd_univ : d_raw ∈ orthDiffSubspace P univ := by
              rw [mem_orthDiffSubspace]
              intro i _ j _
              rw [real_inner_comm, inner_sub_left, hall_eq i, hall_eq j, sub_self]
            rw [hfull] at hd_univ
            exact hd_ne ((Submodule.mem_bot ℝ).mp hd_univ)
          obtain ⟨k1, hk1_ne⟩ := hex_diff
          -- 选择符号使 v ∈ {d_raw, -d_raw} 满足 ⟪P k1, v⟫ < ⟪P i0, v⟫
          let v : Space4 := if ⟪toSpace4 (P k1), d_raw⟫ < ⟪toSpace4 (P i0), d_raw⟫ then d_raw else -d_raw
          have hv_in_L : v ∈ orthDiffSubspace P F := by
            dsimp [v]; split_ifs
            · exact hd_in_L
            · exact Submodule.neg_mem _ hd_in_L
          have hv_const : ∀ j ∈ F, ⟪toSpace4 (P j), v⟫ = ⟪toSpace4 (P i0), v⟫ := by
            intro j hj
            have h0 := (mem_orthDiffSubspace P F v).mp hv_in_L j hj i0 hi0
            rw [real_inner_comm, inner_sub_left] at h0
            linarith
          have hv_pole : ⟪toSpace4 p_inf, v⟫ = ⟪toSpace4 (P i0), v⟫ := by
            dsimp [v]; split_ifs
            · exact hd_pole
            · simp [inner_neg_right, hd_pole]
          have hvk1_lt : ⟪toSpace4 (P k1), v⟫ < ⟪toSpace4 (P i0), v⟫ := by
            dsimp [v]; split_ifs with hlt
            · exact hlt
            · simp only [inner_neg_right]
              have hgt : ⟪toSpace4 (P i0), d_raw⟫ < ⟪toSpace4 (P k1), d_raw⟫ :=
                lt_of_le_of_ne (le_of_not_gt hlt) hk1_ne.symm
              linarith
          let S_neg : Finset (Fin n) := univ.filter (fun k => ⟪toSpace4 (P k), v⟫ < ⟪toSpace4 (P i0), v⟫)
          have hS_ne : S_neg.Nonempty := ⟨k1, mem_filter.mpr ⟨mem_univ k1, hvk1_lt⟩⟩
          let ratioFn (k : Fin n) : ℝ :=
            (⟪toSpace4 (P k), c⟫ - ⟪toSpace4 (P i0), c⟫) /
            (⟪toSpace4 (P i0), v⟫ - ⟪toSpace4 (P k), v⟫)
          have hc_const : ∀ j ∈ F, ⟪toSpace4 (P j), c⟫ = ⟪toSpace4 (P i0), c⟫ := by
            intro j hj
            exact le_antisymm ((mem_filter.mp hj).2 i0 (mem_univ i0))
              ((mem_filter.mp hi0).2 j (mem_univ j))
          have hc_gt_of_Sneg : ∀ k ∈ S_neg, ⟪toSpace4 (P i0), c⟫ < ⟪toSpace4 (P k), c⟫ := by
            intro k hk
            have hkv : ⟪toSpace4 (P k), v⟫ < ⟪toSpace4 (P i0), v⟫ := (mem_filter.mp hk).2
            have hk_not_F : k ∉ F := fun hkF => by linarith [hv_const k hkF]
            have hle : ⟪toSpace4 (P i0), c⟫ ≤ ⟪toSpace4 (P k), c⟫ :=
              (mem_filter.mp hi0).2 k (mem_univ k)
            refine lt_of_le_of_ne hle fun heq => hk_not_F (mem_filter.mpr ⟨mem_univ k, fun j _ => ?_⟩)
            linarith [(mem_filter.mp hi0).2 j (mem_univ j)]
          let t_star : ℝ := S_neg.inf' hS_ne ratioFn
          obtain ⟨k_hit, hkhit_mem, hkhit_eq⟩ := Finset.exists_mem_eq_inf' hS_ne ratioFn
          have ht_pos : 0 < t_star := by
            rw [Finset.lt_inf'_iff]
            intro k hk
            have hnum : 0 < ⟪toSpace4 (P k), c⟫ - ⟪toSpace4 (P i0), c⟫ := by
              linarith [hc_gt_of_Sneg k hk]
            have hden : 0 < ⟪toSpace4 (P i0), v⟫ - ⟪toSpace4 (P k), v⟫ := by
              linarith [(mem_filter.mp hk).2]
            exact div_pos hnum hden
          let c' : Space4 := c + t_star • v
          -- 验证 i0 属于 argminOn P univ c' 且 F ⊆ argminOn P univ c' 且 k_hit ∈ argminOn P univ c'
          have hi0_le_all : ∀ k : Fin n, ⟪toSpace4 (P i0), c'⟫ ≤ ⟪toSpace4 (P k), c'⟫ := by
            intro k
            dsimp only [c']
            rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
            by_cases hkS : k ∈ S_neg
            · have hle_t : t_star ≤ ratioFn k := Finset.inf'_le ratioFn hkS
              have hden : 0 < ⟪toSpace4 (P i0), v⟫ - ⟪toSpace4 (P k), v⟫ := by
                linarith [(mem_filter.mp hkS).2]
              have hmul : t_star * (⟪toSpace4 (P i0), v⟫ - ⟪toSpace4 (P k), v⟫) ≤
                  ⟪toSpace4 (P k), c⟫ - ⟪toSpace4 (P i0), c⟫ :=
                (le_div_iff₀ hden).mp hle_t
              linarith
            · have hv_ge : ⟪toSpace4 (P i0), v⟫ ≤ ⟪toSpace4 (P k), v⟫ := by
                have hnot : ¬ (⟪toSpace4 (P k), v⟫ < ⟪toSpace4 (P i0), v⟫) := fun h =>
                  hkS (mem_filter.mpr ⟨mem_univ k, h⟩)
                linarith
              have hc_ge : ⟪toSpace4 (P i0), c⟫ ≤ ⟪toSpace4 (P k), c⟫ :=
                (mem_filter.mp hi0).2 k (mem_univ k)
              nlinarith
          have hF_sub_F' : F ⊆ argminOn P univ c' := by
            intro j hj
            refine mem_filter.mpr ⟨mem_univ j, fun k _ => ?_⟩
            have heqj : ⟪toSpace4 (P j), c'⟫ = ⟪toSpace4 (P i0), c'⟫ := by
              dsimp only [c']
              rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
                hc_const j hj, hv_const j hj]
            rw [heqj]
            exact hi0_le_all k
          have hkhit_in_F' : k_hit ∈ argminOn P univ c' := by
            refine mem_filter.mpr ⟨mem_univ k_hit, fun k _ => ?_⟩
            have hden : 0 < ⟪toSpace4 (P i0), v⟫ - ⟪toSpace4 (P k_hit), v⟫ := by
              linarith [(mem_filter.mp hkhit_mem).2]
            have hmul : t_star * (⟪toSpace4 (P i0), v⟫ - ⟪toSpace4 (P k_hit), v⟫) =
                ⟪toSpace4 (P k_hit), c⟫ - ⟪toSpace4 (P i0), c⟫ := by
              change S_neg.inf' hS_ne ratioFn * _ = _
              rw [hkhit_eq]
              dsimp only [ratioFn]
              exact div_mul_cancel₀ _ hden.ne'
            have heq_hit : ⟪toSpace4 (P k_hit), c'⟫ = ⟪toSpace4 (P i0), c'⟫ := by
              dsimp only [c']
              rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
              linarith
            rw [heq_hit]
            exact hi0_le_all k
          -- 正交差子空间真缩小：L(F') < L(F)，故 finrank L(F') ≤ d
          have hL_lt : orthDiffSubspace P (argminOn P univ c') < orthDiffSubspace P F := by
            refine lt_of_le_of_ne ?_ ?_
            · intro y hy
              rw [mem_orthDiffSubspace] at hy ⊢
              exact fun i hi j hj => hy i (hF_sub_F' hi) j (hF_sub_F' hj)
            · intro heq_sub
              have hv_in_F' : v ∈ orthDiffSubspace P (argminOn P univ c') := heq_sub ▸ hv_in_L
              have h0 := (mem_orthDiffSubspace P (argminOn P univ c') v).mp hv_in_F'
                k_hit hkhit_in_F' i0 (hF_sub_F' hi0)
              rw [real_inner_comm, inner_sub_left] at h0
              linarith [(mem_filter.mp hkhit_mem).2]
          have hrk_lt : Module.finrank ℝ (orthDiffSubspace P (argminOn P univ c')) <
              Module.finrank ℝ (orthDiffSubspace P F) :=
            Submodule.finrank_lt_finrank_of_lt hL_lt
          have hsep' : ∀ k : Fin n, ⟪toSpace4 p_inf, c'⟫ < ⟪toSpace4 (P k), c'⟫ := by
            intro k
            have hp_eq : ⟪toSpace4 p_inf, c'⟫ =
                ⟪toSpace4 p_inf, c⟫ + t_star * ⟪toSpace4 (P i0), v⟫ := by
              dsimp only [c']
              rw [inner_add_right, real_inner_smul_right, hv_pole]
            have hi0_eq : ⟪toSpace4 (P i0), c'⟫ =
                ⟪toSpace4 (P i0), c⟫ + t_star * ⟪toSpace4 (P i0), v⟫ := by
              dsimp only [c']
              rw [inner_add_right, real_inner_smul_right]
            linarith [hsep i0, hi0_le_all k]
          exact ih c' (by omega) hsep'

/-- **命题 4.3（`𝕊³` 内接满维四维多胞体无公共球极投影极点障碍定理）**：
    设 `P : Fin n → Fin 4 → ℝ` 是单位球面 `𝕊³` 上任意仿射满维顶点序列（`orthDiffSubspace P univ = ⊥`，
    `∀ i, ‖toSpace4 (P i)‖ = 1`），`p_inf ∈ 𝕊³` 是异于全体顶点的任意候选球极投影极点（`∀ i, p_inf ≠ P i`）。
    则必存在三维暴露维面 `F ∈ facets4D P`，使得：
    1. 存在暴露 `F` 的内向非负支撑形式 `w_F : LiftSpace`，满足 `⟪homogeneous4 p_inf, w_F⟫ < 0`；
    2. 对暴露 `F` 的**一切**内向非负支撑形式 `w : LiftSpace`（`∀ k, 0 ≤ ⟪homogeneous4 (P k), w⟫` 且
       `supportTrace (homogeneous4 ∘ P) w = F`），恒有 `⟪homogeneous4 p_inf, w⟫ < 0`！
    换言之，`p_inf` 严格落入 `F` 的外向开球冠内部，不存在任何异于顶点的单一极点能同时位于全部维面闭外球冠之外。 -/
theorem no_common_stereographic_pole_on_S3 {n : ℕ} (P : Fin n → Fin 4 → ℝ)
    (hfull : orthDiffSubspace P univ = ⊥)
    (hunit : ∀ i : Fin n, ‖toSpace4 (P i)‖ = 1)
    (p_inf : Fin 4 → ℝ) (hp_unit : ‖toSpace4 p_inf‖ = 1)
    (hp_ne : ∀ i : Fin n, p_inf ≠ P i) :
    ∃ F ∈ facets4D P,
      (∃ w_F : LiftSpace,
        (∀ k : Fin n, 0 ≤ ⟪homogeneous4 (P k), w_F⟫) ∧
        supportTrace (homogeneous4 ∘ P) w_F = F ∧
        ⟪homogeneous4 p_inf, w_F⟫ < 0) ∧
      (∀ w : LiftSpace,
        (∀ k : Fin n, 0 ≤ ⟪homogeneous4 (P k), w⟫) →
        supportTrace (homogeneous4 ∘ P) w = F →
        ⟪homogeneous4 p_inf, w⟫ < 0) := by
  have hn : 0 < n := by
    cases n with
    | zero =>
        have htop : orthDiffSubspace P (univ : Finset (Fin 0)) = ⊤ := by
          rw [Submodule.eq_top_iff']; intro c; rw [mem_orthDiffSubspace]; intro i; exact Fin.elim0 i
        rw [htop] at hfull; exact absurd hfull top_ne_bot
    | succ m => exact Nat.succ_pos m
  -- 第一步：以 c₀ = -toSpace4 p_inf 严格分离球面上的 p_inf 与所有其余球面顶点 P i
  let c0 : Space4 := -toSpace4 p_inf
  have hsep0 : ∀ i : Fin n, ⟪toSpace4 p_inf, c0⟫ < ⟪toSpace4 (P i), c0⟫ := by
    intro i
    have hdiff_ne : toSpace4 (P i) - toSpace4 p_inf ≠ 0 :=
      sub_ne_zero.mpr (fun heq => hp_ne i (by funext idx; exact (congrFun (congrArg WithLp.ofLp heq) idx).symm))
    have hnorm_pos : 0 < ‖toSpace4 (P i) - toSpace4 p_inf‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hdiff_ne)
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm (toSpace4 (P i)) (toSpace4 p_inf), hunit i, hp_unit] at hnorm_pos
    have hp_self : ⟪toSpace4 p_inf, toSpace4 p_inf⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hp_unit]; norm_num
    dsimp only [c0]
    rw [inner_neg_right, inner_neg_right, hp_self]
    linarith
  have hrk_le4 : Module.finrank ℝ (orthDiffSubspace P (argminOn P univ c0)) ≤ 4 := by
    calc Module.finrank ℝ (orthDiffSubspace P (argminOn P univ c0))
        ≤ Module.finrank ℝ Space4 := Submodule.finrank_le _
      _ = 4 := finrank_euclideanSpace_fin
  -- 第二步：枢轴降至三维维面 F* = argminOn P univ c_star ∈ facets4D P
  obtain ⟨c_star, hF_facet, hsep_star⟩ :=
    pivot_separating_to_facet hn P hfull p_inf 4 c0 hrk_le4 hsep0
  let F := argminOn P univ c_star
  have huniv : (univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  obtain ⟨i0, hi0⟩ := argminOn_nonempty P huniv c_star
  let w_F : LiftSpace := affineLift4 c_star (-⟪toSpace4 (P i0), c_star⟫)
  have hwF_nn : ∀ k : Fin n, 0 ≤ ⟪homogeneous4 (P k), w_F⟫ := by
    intro k
    rw [homogeneous4_inner_affineLift4]
    linarith [(mem_filter.mp hi0).2 k (mem_univ k)]
  have hwF_tr : supportTrace (homogeneous4 ∘ P) w_F = F := by
    ext k
    simp only [supportTrace, Function.comp_apply, mem_filter, mem_univ, true_and,
      w_F, homogeneous4_inner_affineLift4, F, argminOn, forall_true_left]
    constructor
    · intro hk0 j
      linarith [(mem_filter.mp hi0).2 j (mem_univ j)]
    · intro hmin
      linarith [hmin i0, (mem_filter.mp hi0).2 k (mem_univ k)]
  have hwF_neg : ⟪homogeneous4 p_inf, w_F⟫ < 0 := by
    dsimp [w_F]; rw [homogeneous4_inner_affineLift4]
    linarith [hsep_star i0]
  -- 第三步：因 finrank L(F) = 1，任何暴露 F 的内向非负支撑形式 w 必为 w_F 的严格正数倍！
  refine ⟨F, hF_facet, ⟨w_F, hwF_nn, hwF_tr, hwF_neg⟩, ?_⟩
  intro w hw_nn hw_tr
  have hrk1 : Module.finrank ℝ (orthDiffSubspace P F) = 1 := (mem_filter.mp hF_facet).2
  have hc_star_in_L : c_star ∈ orthDiffSubspace P F := by
    rw [mem_orthDiffSubspace]
    intro i hi j hj
    have h1 := (mem_filter.mp hi).2 j (mem_univ j)
    have h2 := (mem_filter.mp hj).2 i (mem_univ i)
    rw [real_inner_comm, inner_sub_left]; linarith
  have hc_star_ne0 : c_star ≠ 0 := by
    intro h0; have := hsep_star i0; rw [h0, inner_zero_right, inner_zero_right] at this; linarith
  have hspan_eq : Submodule.span ℝ ({c_star} : Set Space4) = orthDiffSubspace P F := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]; exact hc_star_in_L
    · rw [finrank_span_singleton hc_star_ne0, hrk1]
  have hi0_w0 : ⟪toSpace4 (P i0), linearPart4 w⟫ + w 4 = 0 := by
    rw [← homogeneous4_inner_eq_linearPart4]
    have : i0 ∈ supportTrace (homogeneous4 ∘ P) w := hw_tr ▸ hi0
    exact (mem_filter.mp this).2
  have hlw_in_L : linearPart4 w ∈ orthDiffSubspace P F := by
    rw [mem_orthDiffSubspace]
    intro i hi j hj
    rw [← hw_tr] at hi hj
    have hi0' : ⟪toSpace4 (P i), linearPart4 w⟫ + w 4 = 0 := by
      rw [← homogeneous4_inner_eq_linearPart4]; exact (mem_filter.mp hi).2
    have hj0' : ⟪toSpace4 (P j), linearPart4 w⟫ + w 4 = 0 := by
      rw [← homogeneous4_inner_eq_linearPart4]; exact (mem_filter.mp hj).2
    rw [real_inner_comm, inner_sub_left]; linarith
  rw [← hspan_eq, Submodule.mem_span_singleton] at hlw_in_L
  obtain ⟨α, hα_eq⟩ := hlw_in_L
  -- 取 F 外一点 k_out（因 L(univ) = ⊥ ≠ L(F)，必有 F ≠ univ）定出 α > 0
  have hF_ne_univ : F ≠ univ := by
    intro heq
    rw [heq, hfull, finrank_bot] at hrk1
    omega
  have h_sdiff_ne : (univ \ F).Nonempty := by
    by_contra hemp
    have hsub : univ ⊆ F := sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hemp)
    exact hF_ne_univ (Subset.antisymm (subset_univ _) hsub)
  obtain ⟨k_out, hk_sdiff⟩ := h_sdiff_ne
  have hk_not_F : k_out ∉ F := (mem_sdiff.mp hk_sdiff).2
  have hk_w_pos : 0 < ⟪homogeneous4 (P k_out), w⟫ := by
    have hge := hw_nn k_out
    refine lt_of_le_of_ne hge fun h0 => hk_not_F ?_
    rw [← hw_tr]
    exact mem_filter.mpr ⟨mem_univ k_out, h0.symm⟩
  have hk_wF_pos : 0 < ⟪homogeneous4 (P k_out), w_F⟫ := by
    have hge := hwF_nn k_out
    refine lt_of_le_of_ne hge fun h0 => hk_not_F ?_
    rw [← hwF_tr]
    exact mem_filter.mpr ⟨mem_univ k_out, h0.symm⟩
  have hw_eval_eq (p : Fin 4 → ℝ) : ⟪homogeneous4 p, w⟫ = α * ⟪homogeneous4 p, w_F⟫ := by
    rw [homogeneous4_inner_eq_linearPart4, ← hα_eq]
    have hw4 : w 4 = -α * ⟪toSpace4 (P i0), c_star⟫ := by
      rw [← hα_eq, real_inner_smul_right] at hi0_w0
      linarith
    dsimp [w_F]
    rw [homogeneous4_inner_affineLift4, real_inner_smul_right, hw4]
    ring
  have hα_pos : 0 < α := by
    have h := hw_eval_eq (P k_out)
    rw [h] at hk_w_pos
    exact pos_of_mul_pos_left hk_w_pos hk_wF_pos.le
  rw [hw_eval_eq p_inf]
  exact mul_neg_of_pos_of_neg hα_pos hwF_neg

/-- `𝕊³` 三角矩曲线无公共球极投影极点推论：对任意 `n ≥ 5` 与严格递增角度 `0 < θ₀ < ... < θ_{n-1} < π`，
    不存在任何异于顶点的球面极点 `p_inf ∈ 𝕊³` 能同时位于全部 `n(n - 3)/2` 个 Gale 维面的闭外球冠之外。 -/
theorem trigMoment4Curve_no_common_stereographic_pole {n : ℕ} (hn : 5 ≤ n)
    (θ : Fin n → ℝ) (hθ_mono : StrictMono θ)
    (hθ_pos : ∀ i : Fin n, 0 < θ i) (hθ_lt_pi : ∀ i : Fin n, θ i < Real.pi)
    (p_inf : Fin 4 → ℝ) (hp_unit : ‖toSpace4 p_inf‖ = 1)
    (hp_ne : ∀ i : Fin n, p_inf ≠ trigMoment4Curve θ i) :
    ∃ F ∈ galeFacetSet n (by omega),
      ∃ w_F : LiftSpace,
        (∀ k : Fin n, 0 ≤ ⟪homogeneous4 (trigMoment4Curve θ k), w_F⟫) ∧
        supportTrace (homogeneous4 ∘ trigMoment4Curve θ) w_F = F ∧
        ⟪homogeneous4 p_inf, w_F⟫ < 0 := by
  obtain ⟨hunit, hfull, _, hfac, _, _, _, _⟩ :=
    trigMoment4Curve_on_S3_complete_gale hn θ hθ_mono hθ_pos hθ_lt_pi
  obtain ⟨F, hF, hwF, _⟩ := no_common_stereographic_pole_on_S3
    (trigMoment4Curve θ) hfull hunit p_inf hp_unit hp_ne
  rw [hfac] at hF
  exact ⟨F, hF, hwF⟩

end
end EpsNets3D
