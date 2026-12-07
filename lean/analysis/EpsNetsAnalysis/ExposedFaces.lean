module

public import EpsNetsAnalysis.EmptyBalls
public import EpsNetsAnalysis.FacetCounts

@[expose] public section

namespace EpsNets3D
noncomputable section
open Finset
open scoped RealInnerProductSpace Classical BigOperators

/-- 四维点的齐次坐标。与五维向量的内积给出所有仿射形式。 -/
def homogeneous4 (p : Fin 4 → ℝ) : LiftSpace :=
  WithLp.toLp 2 ![p 0,p 1,p 2,p 3,1]

/-- 被同一个非负仿射形式恰好切出的顶点对。 -/
def exposedPairs {n : ℕ} (U : Fin n → LiftSpace) : Finset (Finset (Fin n)) :=
  (univ.powersetCard 2).filter fun t => ∃ w : LiftSpace, (∀ i, 0 ≤ ⟪U i,w⟫) ∧ supportTrace U w = t

/-- 同属于三个不可比支撑迹的一对顶点可被单个非负形式精确切出。 -/
theorem exposed_nonedge_at_most_two {n m : ℕ} (U : Fin n → LiftSpace) (W : Fin m → LiftSpace)
    (pointSep : ∀ i j, i ≠ j → ∃ w : LiftSpace, ⟪U i,w⟫ = 0 ∧
      0 < ⟪U j,w⟫ ∧ ∀ k, 0 ≤ ⟪U k,w⟫)
    (nonneg : ∀ e i, 0 ≤ ⟪U i,W e⟫)
    (anti : ∀ e f, e ≠ f → ¬ supportTrace U (W e) ⊆ supportTrace U (W f)) :
    ∀ t ∈ univ.powersetCard 2 \ exposedPairs U,
      (univ.filter (fun f => t ⊆ supportTrace U (W f))).card ≤ 2 := by
  classical
  intro t ht
  obtain ⟨ht2,hno⟩ := mem_sdiff.mp ht
  by_contra! hbad
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hbad
  let T : Finset (Fin m) := {a,b,c}
  have hT : T ∈ univ.powersetCard 3 := mem_powersetCard.mpr ⟨subset_univ _,by simp [T,hab,hac,hbc]⟩
  let I := univ.filter (fun i => ∀ e ∈ T, i ∈ supportTrace U (W e))
  have hI : I.card ≤ 2 := support_traces_k33 U W pointSep nonneg anti T hT
  have heq : t = I := by
    apply eq_of_subset_of_card_le
    · intro i hi
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      intro e he
      simp only [T,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl
      · exact (mem_filter.mp ha).2 hi
      · exact (mem_filter.mp hb).2 hi
      · exact (mem_filter.mp hc).2 hi
    · rw [(mem_powersetCard.mp ht2).2]; exact hI
  let v := W a + W b + W c
  apply hno
  refine mem_filter.mpr ⟨ht2,v,fun i => ?_,?_⟩
  · simp only [v,inner_add_right]
    exact add_nonneg (add_nonneg (nonneg a i) (nonneg b i)) (nonneg c i)
  · rw [heq]
    ext i
    simp [I,T,supportTrace,v,inner_add_right]
    constructor
    · intro h
      exact ⟨by linarith [nonneg a i,nonneg b i,nonneg c i],
        by linarith [nonneg a i,nonneg b i,nonneg c i],by linarith [nonneg a i,nonneg b i,nonneg c i]⟩
    · rintro ⟨h₁,h₂,h₃⟩; simp [h₁,h₂,h₃]

/-- 实四维支撑形式版本。棱直接由非负仿射形式定义，非棱共面界不再作为前提。
    每个顶点可分离、各指定维面不可比较，Euler 关系和脊面关联仍由调用者提供。 -/
theorem rich_facets_of_affine_supports {n m : ℕ} (P : Fin n → Fin 4 → ℝ) (W : Fin m → LiftSpace)
    (pointSep : ∀ i j, i ≠ j → ∃ w : LiftSpace, ⟪homogeneous4 (P i),w⟫ = 0 ∧
      0 < ⟪homogeneous4 (P j),w⟫ ∧ ∀ k, 0 ≤ ⟪homogeneous4 (P k),w⟫)
    (nonneg : ∀ e i, 0 ≤ ⟪homogeneous4 (P i),W e⟫)
    (anti : ∀ e f, e ≠ f → ¬ supportTrace (homogeneous4 ∘ P) (W e) ⊆ supportTrace (homogeneous4 ∘ P) (W f))
    (ridges : Fin m → ℕ) (f₂ r : ℕ) (hr : 3 ≤ r)
    (h4 : ∀ f, 4 ≤ (supportTrace (homogeneous4 ∘ P) (W f)).card)
    (eulerF : ∀ f, let V := supportTrace (homogeneous4 ∘ P) (W f)
      (V.card:ℝ) - ((V.powersetCard 2 ∩ exposedPairs (homogeneous4 ∘ P)).card:ℝ) + ridges f = 2)
    (ridgeSum : (∑ f, ridges f) = 2*f₂)
    (euler4 : (n:ℝ) - (exposedPairs (homogeneous4 ∘ P)).card + f₂ - m = 0) :
    (r:ℝ)^2*(univ.filter (fun f => r ≤ (supportTrace (homogeneous4 ∘ P) (W f)).card)).card ≤ 8*n*((n:ℝ)-3) := by
  let U := homogeneous4 ∘ P
  simpa using rich_facets_of_face_data (univ : Finset (Fin n)) univ (fun f => supportTrace U (W f))
    (exposedPairs U) ridges f₂ r hr (fun f _ => h4 f) (fun _ _ => subset_univ _)
    (filter_subset _ _) (exposed_nonedge_at_most_two U W pointSep nonneg anti)
    (fun f _ => eulerF f) ridgeSum (by simpa using euler4)

/-! ### 实四维矩曲线上的无条件 2-邻接性、Gale 暴露四面体维面族与常数 `8` 的紧性 -/

/-- 实四维矩曲线单点 `x ↦ (x, x², x³, x⁴)`。 -/
def moment4Pt (x : ℝ) : Fin 4 → ℝ :=
  ![x, x ^ 2, x ^ 3, x ^ 4]

/-- 采样于 `0, 1, ..., n - 1` 的 `n` 点实四维矩曲线（4 维循环多胞体顶点序列）。 -/
def moment4Curve (n : ℕ) (i : Fin n) : Fin 4 → ℝ :=
  moment4Pt (i.1 : ℝ)

/-- 四次多项式 `a + b x + c x² + d x³ + e x⁴` 对应的五维齐次支撑法向量。 -/
def quarticLift (a b c d e : ℝ) : LiftSpace :=
  WithLp.toLp 2 ![b, c, d, e, a]

private theorem moment4_quartic_eval (x a b c d e : ℝ) :
    ⟪homogeneous4 (moment4Pt x), quarticLift a b c d e⟫ =
      a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 := by
  simp [homogeneous4, moment4Pt, quarticLift, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ]
  ring

/-- 实四维矩曲线无条件满足逐顶点仿射严格分离性质 `pointSep`（通过非负二次型 `(x - i)²`）。 -/
theorem moment4Curve_pointSep (n : ℕ) :
    ∀ i j : Fin n, i ≠ j → ∃ w : LiftSpace,
      ⟪homogeneous4 (moment4Curve n i), w⟫ = 0 ∧
      0 < ⟪homogeneous4 (moment4Curve n j), w⟫ ∧
      ∀ k : Fin n, 0 ≤ ⟪homogeneous4 (moment4Curve n k), w⟫ := by
  intro i j hij
  let u : ℝ := i.1
  let w : LiftSpace := quarticLift (u ^ 2) (-2 * u) 1 0 0
  have heval (k : Fin n) : ⟪homogeneous4 (moment4Curve n k), w⟫ = ((k.1 : ℝ) - u) ^ 2 := by
    dsimp only [moment4Curve, w]
    rw [moment4_quartic_eval]
    ring
  refine ⟨w, ?_, ?_, fun k => by rw [heval k]; exact sq_nonneg _⟩
  · rw [heval i]; dsimp [u]; ring
  · rw [heval j]
    have hne : (j.1 : ℝ) - u ≠ 0 :=
      sub_ne_zero.mpr (by dsimp [u]; exact_mod_cast (Fin.val_ne_of_ne hij).symm)
    exact sq_pos_of_ne_zero hne

/-- **实四维矩曲线无条件 2-邻接性定理**：
    对任意 `n`，`moment4Curve n` 上任意一对不同顶点均由四次非负支撑形式 `(x - i)²(x - j)²` 精确切出，
    因此 `exposedPairs` 恒等于全体 `n.choose 2` 个二元顶点对！ -/
theorem moment4Curve_exposedPairs (n : ℕ) :
    exposedPairs (homogeneous4 ∘ moment4Curve n) = (univ : Finset (Fin n)).powersetCard 2 := by
  ext t
  simp only [exposedPairs, mem_filter, and_iff_left_iff_imp]
  intro ht
  obtain ⟨i, j, _hij, rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp ht).2
  let u : ℝ := i.1
  let v : ℝ := j.1
  let w : LiftSpace :=
    quarticLift (u ^ 2 * v ^ 2) (-2 * u * v * (u + v)) (u ^ 2 + 4 * u * v + v ^ 2) (-2 * (u + v)) 1
  have heval (k : Fin n) :
      ⟪(homogeneous4 ∘ moment4Curve n) k, w⟫ = ((k.1 : ℝ) - u) ^ 2 * ((k.1 : ℝ) - v) ^ 2 := by
    dsimp only [Function.comp_apply, moment4Curve, w]
    rw [moment4_quartic_eval]
    ring
  refine ⟨w, fun k => by rw [heval k]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
  ext k
  simp only [supportTrace, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, heval,
    mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, u, v, Nat.cast_inj, Fin.ext_iff]

/-- 严格递增四元组的基数恒为 `4`。 -/
private theorem strict4_card {n : ℕ} (u₀ u₁ u₂ u₃ : Fin n)
    (h01 : u₀.1 < u₁.1) (h12 : u₁.1 < u₂.1) (h23 : u₂.1 < u₃.1) :
    ({u₀, u₁, u₂, u₃} : Finset (Fin n)).card = 4 := by
  have h0 : u₀ ∉ ({u₁, u₂, u₃} : Finset (Fin n)) := by
    simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega
  have h1 : u₁ ∉ ({u₂, u₃} : Finset (Fin n)) := by
    simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega
  have h2 : u₂ ∉ ({u₃} : Finset (Fin n)) := by
    simp only [mem_singleton, Fin.ext_iff]; omega
  simp [h0, h1, h2]

/-- 两个严格递增四元组构成的有限集相等，当且仅当四个坐标逐项相等。 -/
private theorem strict4_eq {n : ℕ} (u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ : Fin n)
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

/-- 相邻整数因子 `(k - m)(k - (m + 1))` 在全体自然数 `k` 上恒非负。 -/
private theorem nat_consecutive_mul_nonneg (k m : ℕ) :
    (0 : ℝ) ≤ ((k : ℝ) - (m : ℝ)) * ((k : ℝ) - ((m : ℝ) + 1)) := by
  rcases le_or_gt k m with hle | hgt
  · have hk : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hk : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show m + 1 ≤ k by omega)
    exact mul_nonneg (by linarith) (by linarith)

/-- 严格有序下标对集合 `{(a, b) ∈ Fin k × Fin k | a < b}` 的基数等于 `k.choose 2`。 -/
private theorem card_lt_pairs (k : ℕ) :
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

/-- 内部 Gale 偶对 `(a, b)`（`0 ≤ a < b < n - 2`）生成的四面体顶点迹 `{a, a+1, b+1, b+2}`。 -/
private def intGaleTrace (n : ℕ) (hn : 4 ≤ n) (ab : Fin (n - 2) × Fin (n - 2)) : Finset (Fin n) :=
  {⟨ab.1.1, by omega⟩, ⟨ab.1.1 + 1, by omega⟩, ⟨ab.2.1 + 1, by omega⟩, ⟨ab.2.1 + 2, by omega⟩}

/-- 边界 Gale 指标 `c`（`0 ≤ c < n - 3`）生成的四面体顶点迹 `{0, c+1, c+2, n-1}`。 -/
private def bdGaleTrace (n : ℕ) (hn : 4 ≤ n) (c : Fin (n - 3)) : Finset (Fin n) :=
  {⟨0, by omega⟩, ⟨c.1 + 1, by omega⟩, ⟨c.1 + 2, by omega⟩, ⟨n - 1, by omega⟩}

/-- 内部 Gale 迹与边界 Gale 迹的组合计数恒等式：`(n - 2).choose 2 + (n - 3) = n * (n - 3) / 2`（`4 ≤ n`），
    且 `2 * (n * (n - 3) / 2) = n * (n - 3)`。 -/
private theorem gale_facet_count_identities (n : ℕ) (hn : 4 ≤ n) :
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

/-- **定理 32.2a（实四维矩曲线无条件暴露维面族、4D Euler 恒等式与常数 `8` 等号实现定理）**：
    对任意 `n ≥ 5`，记 `m = n * (n - 3) / 2`，在实四维矩曲线 `moment4Curve n` 上**无条件**存在 `m` 个五维齐次支撑形式
    `W : Fin m → LiftSpace`，同时满足 `rich_facets_of_affine_supports` 的全部几何与四维 Euler 前提：
    1. 逐顶点严格分离 `pointSep`、全局非负支撑 `nonneg`、迹两两互不包含 `anti`；
    2. 每个支撑迹恰好切出 `4` 个矩曲线顶点（四面体维面）；
    3. 全部维面 Euler 关系 `eulerF`、脊面双计数 `ridgeSum`（`ridges ≡ 4`, `f₂ = n(n-3)`）与四维 Euler 关系 `euler4`；
    4. `r = 4` 时关联上界取得**精确等号**：
       `(4 : ℝ)² * #{f | 4 ≤ |supportTrace(W f)|} = 8 * n * (n - 3)`！ -/
theorem moment4_unconditional_exposed_facets (n : ℕ) (hn : 5 ≤ n) :
    ∃ W : Fin (n * (n - 3) / 2) → LiftSpace,
      let P := moment4Curve n
      let U := homogeneous4 ∘ P
      (∀ i j, i ≠ j → ∃ w : LiftSpace, ⟪homogeneous4 (P i), w⟫ = 0 ∧
        0 < ⟪homogeneous4 (P j), w⟫ ∧ ∀ k, 0 ≤ ⟪homogeneous4 (P k), w⟫) ∧
      (∀ e i, 0 ≤ ⟪homogeneous4 (P i), W e⟫) ∧
      (∀ e f, e ≠ f → ¬ supportTrace U (W e) ⊆ supportTrace U (W f)) ∧
      (∀ f, (supportTrace U (W f)).card = 4) ∧
      (∀ f, let V := supportTrace U (W f)
        (V.card : ℝ) - ((V.powersetCard 2 ∩ exposedPairs U).card : ℝ) + (4 : ℕ) = 2) ∧
      ((∑ _f : Fin (n * (n - 3) / 2), (4 : ℕ)) = 2 * (n * (n - 3))) ∧
      ((n : ℝ) - (exposedPairs U).card + (n * (n - 3) : ℕ) - (n * (n - 3) / 2 : ℕ) = 0) ∧
      (4 : ℝ) ^ 2 * ((univ.filter (fun f => 4 ≤ (supportTrace U (W f)).card)).card : ℝ) =
        8 * (n : ℝ) * ((n : ℝ) - 3) := by
  classical
  have hn4 : 4 ≤ n := by omega
  let P := moment4Curve n
  let U := homogeneous4 ∘ P
  let intPairs : Finset (Fin (n - 2) × Fin (n - 2)) := univ.filter (fun ab => ab.1.1 < ab.2.1)
  let intSet : Finset (Finset (Fin n)) := intPairs.image (intGaleTrace n hn4)
  let bdSet : Finset (Finset (Fin n)) := (univ : Finset (Fin (n - 3))).image (bdGaleTrace n hn4)
  let galeSet : Finset (Finset (Fin n)) := intSet ∪ bdSet
  -- 1. 内部 Gale 迹单射且均由四次多项式 (x-a)(x-(a+1))(x-(b+1))(x-(b+2)) 非负精确切出
  have h_int_inj : Set.InjOn (intGaleTrace n hn4) intPairs := by
    intro ab1 h1 ab2 h2 heq
    have hlt1 : ab1.1.1 < ab1.2.1 := (mem_filter.mp h1).2
    have hlt2 : ab2.1.1 < ab2.2.1 := (mem_filter.mp h2).2
    have h4eq := strict4_eq
      ⟨ab1.1.1, by omega⟩ ⟨ab1.1.1 + 1, by omega⟩ ⟨ab1.2.1 + 1, by omega⟩ ⟨ab1.2.1 + 2, by omega⟩
      ⟨ab2.1.1, by omega⟩ ⟨ab2.1.1 + 1, by omega⟩ ⟨ab2.2.1 + 1, by omega⟩ ⟨ab2.2.1 + 2, by omega⟩
      (by simp) (by simp; omega) (by simp) (by simp) (by simp; omega) (by simp) heq
    simp only at h4eq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have h_int_realize : ∀ ab ∈ intPairs, (intGaleTrace n hn4 ab).card = 4 ∧
      ∃ w : LiftSpace, (∀ k, 0 ≤ ⟪U k, w⟫) ∧ supportTrace U w = intGaleTrace n hn4 ab := by
    intro ab hab
    have hlt : ab.1.1 < ab.2.1 := (mem_filter.mp hab).2
    refine ⟨strict4_card _ _ _ _ (by simp) (by simp; omega) (by simp), ?_⟩
    let p : ℝ := ab.1.1
    let q : ℝ := (ab.2.1 + 1 : ℕ)
    let w : LiftSpace := quarticLift
      (p * (p + 1) * q * (q + 1))
      (-(p * (p + 1) * (2 * q + 1) + q * (q + 1) * (2 * p + 1)))
      (p * (p + 1) + q * (q + 1) + (2 * p + 1) * (2 * q + 1))
      (-(2 * p + 1 + 2 * q + 1)) 1
    have heval (k : Fin n) : ⟪U k, w⟫ =
        (((k.1 : ℝ) - p) * ((k.1 : ℝ) - (p + 1))) * (((k.1 : ℝ) - q) * ((k.1 : ℝ) - (q + 1))) := by
      dsimp only [U, P, Function.comp_apply, moment4Curve, w]
      rw [moment4_quartic_eval]; ring
    refine ⟨w, fun k => ?_, ?_⟩
    · rw [heval k]
      exact mul_nonneg (nat_consecutive_mul_nonneg k.1 ab.1.1)
        (nat_consecutive_mul_nonneg k.1 (ab.2.1 + 1))
    · ext k
      simp only [supportTrace, intGaleTrace, mem_filter, mem_univ, true_and, mem_insert,
        mem_singleton, heval, mul_eq_zero, sub_eq_zero, Fin.ext_iff, p, q]
      constructor
      · intro h
        rcases h with (h1 | h2) | (h3 | h4)
        · left; exact_mod_cast h1
        · right; left; exact_mod_cast h2
        · right; right; left; exact_mod_cast h3
        · right; right; right; exact_mod_cast h4
      · intro h
        rcases h with h1 | h2 | h3 | h4
        · left; left; exact_mod_cast h1
        · left; right; exact_mod_cast h2
        · right; left; exact_mod_cast h3
        · right; right; exact_mod_cast h4
  -- 2. 边界 Gale 迹单射且均由四次多项式 x((n-1)-x)(x-(c+1))(x-(c+2)) 非负精确切出
  have h_bd_inj : Function.Injective (bdGaleTrace n hn4) := by
    intro c1 c2 heq
    have hc1 := c1.2; have hc2 := c2.2
    have h4eq := strict4_eq
      ⟨0, by omega⟩ ⟨c1.1 + 1, by omega⟩ ⟨c1.1 + 2, by omega⟩ ⟨n - 1, by omega⟩
      ⟨0, by omega⟩ ⟨c2.1 + 1, by omega⟩ ⟨c2.1 + 2, by omega⟩ ⟨n - 1, by omega⟩
      (by simp) (by simp) (by simp; omega) (by simp) (by simp) (by simp; omega) heq
    simp only at h4eq
    exact Fin.ext (by omega)
  have h_bd_realize : ∀ c : Fin (n - 3), (bdGaleTrace n hn4 c).card = 4 ∧
      ∃ w : LiftSpace, (∀ k, 0 ≤ ⟪U k, w⟫) ∧ supportTrace U w = bdGaleTrace n hn4 c := by
    intro c
    have hc := c.2
    refine ⟨strict4_card _ _ _ _ (by simp) (by simp) (by simp; omega), ?_⟩
    let p : ℝ := (c.1 + 1 : ℕ)
    let M : ℝ := (n - 1 : ℕ)
    let w : LiftSpace := quarticLift 0 (M * p * (p + 1)) (-(M * (2 * p + 1) + p * (p + 1))) (M + 2 * p + 1) (-1)
    have heval (k : Fin n) : ⟪U k, w⟫ =
        ((k.1 : ℝ) * (M - (k.1 : ℝ))) * (((k.1 : ℝ) - p) * ((k.1 : ℝ) - (p + 1))) := by
      dsimp only [U, P, Function.comp_apply, moment4Curve, w]
      rw [moment4_quartic_eval]; ring
    refine ⟨w, fun k => ?_, ?_⟩
    · rw [heval k]
      have hkM : (k.1 : ℝ) ≤ M := by dsimp [M]; exact_mod_cast (show k.1 ≤ n - 1 by omega)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k.1) (by linarith))
        (nat_consecutive_mul_nonneg k.1 (c.1 + 1))
    · ext k
      simp only [supportTrace, bdGaleTrace, mem_filter, mem_univ, true_and, mem_insert,
        mem_singleton, heval, mul_eq_zero, sub_eq_zero, Fin.ext_iff, p, M]
      constructor
      · intro h
        rcases h with (h0 | hM) | (h1 | h2)
        · left; exact_mod_cast h0
        · right; right; right
          exact_mod_cast hM.symm
        · right; left; exact_mod_cast h1
        · right; right; left; exact_mod_cast h2
      · intro h
        rcases h with h0 | h1 | h2 | hM
        · left; left; exact_mod_cast h0
        · right; left; exact_mod_cast h1
        · right; right; exact_mod_cast h2
        · left; right
          have hkeq : (k.1 : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hM
          linarith
  -- 3. n ≥ 5 时内部 Gale 迹与边界 Gale 迹完全不交，总基数恰好等于 n * (n - 3) / 2
  have h_disj : Disjoint intSet bdSet := by
    rw [Finset.disjoint_left]
    intro V hV_int hV_bd
    obtain ⟨ab, hab, rfl⟩ := mem_image.mp hV_int
    obtain ⟨c, _, heq⟩ := mem_image.mp hV_bd
    have hlt : ab.1.1 < ab.2.1 := (mem_filter.mp hab).2
    have hc := c.2
    have h4eq := strict4_eq
      ⟨ab.1.1, by omega⟩ ⟨ab.1.1 + 1, by omega⟩ ⟨ab.2.1 + 1, by omega⟩ ⟨ab.2.1 + 2, by omega⟩
      ⟨0, by omega⟩ ⟨c.1 + 1, by omega⟩ ⟨c.1 + 2, by omega⟩ ⟨n - 1, by omega⟩
      (by simp) (by simp; omega) (by simp) (by simp) (by simp) (by simp; omega) heq.symm
    simp only at h4eq
    omega
  obtain ⟨h_count_eq, h_two_mul⟩ := gale_facet_count_identities n hn4
  have h_gale_card : galeSet.card = n * (n - 3) / 2 := by
    dsimp only [galeSet]
    rw [card_union_of_disjoint h_disj,
        card_image_of_injOn h_int_inj,
        card_image_of_injective _ h_bd_inj,
        card_lt_pairs (n - 2), card_univ, Fintype.card_fin, h_count_eq]
  have h_all_gale : ∀ V ∈ galeSet, V.card = 4 ∧
      ∃ w : LiftSpace, (∀ k, 0 ≤ ⟪U k, w⟫) ∧ supportTrace U w = V := by
    intro V hV
    rcases mem_union.mp hV with h1 | h2
    · obtain ⟨ab, hab, rfl⟩ := mem_image.mp h1; exact h_int_realize ab hab
    · obtain ⟨c, _, rfl⟩ := mem_image.mp h2; exact h_bd_realize c
  -- 4. 用 Fin (n * (n - 3) / 2) 重标号 galeSet，提取支撑形式族 W
  let ev : Fin (n * (n - 3) / 2) ≃ {V // V ∈ galeSet} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact h_gale_card)).symm
  let W (f : Fin (n * (n - 3) / 2)) : LiftSpace :=
    Classical.choose (h_all_gale (ev f).1 (ev f).2).2
  have hW_nonneg (f : Fin (n * (n - 3) / 2)) (k : Fin n) : 0 ≤ ⟪U k, W f⟫ :=
    (Classical.choose_spec (h_all_gale (ev f).1 (ev f).2).2).1 k
  have hW_trace (f : Fin (n * (n - 3) / 2)) : supportTrace U (W f) = (ev f).1 :=
    (Classical.choose_spec (h_all_gale (ev f).1 (ev f).2).2).2
  have hW_card4 (f : Fin (n * (n - 3) / 2)) : (supportTrace U (W f)).card = 4 := by
    rw [hW_trace f]; exact (h_all_gale (ev f).1 (ev f).2).1
  have hW_anti : ∀ e f, e ≠ f → ¬ supportTrace U (W e) ⊆ supportTrace U (W f) := by
    intro e f hef hsub
    have heqV : (ev e).1 = (ev f).1 := by
      have h1 := hW_card4 e; have h2 := hW_card4 f
      rw [hW_trace e] at hsub h1
      rw [hW_trace f] at hsub h2
      exact eq_of_subset_of_card_le hsub (by omega)
    exact hef (ev.injective (Subtype.ext heqV))
  have h_exp : exposedPairs U = (univ : Finset (Fin n)).powersetCard 2 :=
    moment4Curve_exposedPairs n
  refine ⟨W, moment4Curve_pointSep n, hW_nonneg, hW_anti, hW_card4, ?_, ?_, ?_, ?_⟩
  · -- eulerF: 4 - 6 + 4 = 2
    intro f
    dsimp only
    have h_inter : (supportTrace U (W f)).powersetCard 2 ∩ exposedPairs U =
        (supportTrace U (W f)).powersetCard 2 := by
      rw [h_exp]
      exact inter_eq_left.mpr (powersetCard_mono (subset_univ _))
    rw [h_inter, card_powersetCard, hW_card4 f]
    have hc42 : Nat.choose 4 2 = 6 := by decide
    rw [hc42]
    norm_num
  · -- ridgeSum: 4 * m = 2 * n * (n - 3)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    linarith [h_two_mul]
  · -- euler4: n - C(n,2) + n(n-3) - n(n-3)/2 = 0
    rw [h_exp, card_powersetCard, card_univ, Fintype.card_fin, Nat.cast_choose_two]
    have h_f2_cast : ((n * (n - 3) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 3) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
    have h_m_cast : (2 : ℝ) * ((n * (n - 3) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 3) := by
      have h2r : (((2 * (n * (n - 3) / 2) : ℕ) : ℝ)) = ((n * (n - 3) : ℕ) : ℝ) := by
        exact_mod_cast h_two_mul
      rw [Nat.cast_mul] at h2r
      linarith [h2r, h_f2_cast]
    linarith
  · -- (4 : ℝ)^2 * m = 8 * n * (n - 3)
    have h_filt_univ : univ.filter (fun f => 4 ≤ (supportTrace U (W f)).card) = univ := by
      ext f; simp [hW_card4 f]
    rw [h_filt_univ, card_univ, Fintype.card_fin]
    have h_f2_cast : ((n * (n - 3) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 3) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
    have h_m_cast : (2 : ℝ) * ((n * (n - 3) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 3) := by
      have h2r : (((2 * (n * (n - 3) / 2) : ℕ) : ℝ)) = ((n * (n - 3) : ℕ) : ℝ) := by
        exact_mod_cast h_two_mul
      rw [Nat.cast_mul] at h2r
      linarith [h2r, h_f2_cast]
    linarith

/-- **定理 32.2a（常数 `8` 无条件渐近紧性定理）**：
    即便保留 `rich_facets_of_affine_supports` 的全部几何与四维 Euler 前提，且将上界放宽至 `C * n²`，
    对任意实常数 `C < 8` 也**不可能**对所有 `n ≥ 5` 成立！这在实四维空间上无条件封死了任何 `< 8` 的普适前导常数。 -/
theorem sharp_constant_eight_unconditional (C : ℝ) (hC : C < 8) :
    ¬ (∀ (n m : ℕ), 5 ≤ n →
        ∀ (P : Fin n → Fin 4 → ℝ) (W : Fin m → LiftSpace),
          (∀ i j, i ≠ j → ∃ w : LiftSpace, ⟪homogeneous4 (P i), w⟫ = 0 ∧
            0 < ⟪homogeneous4 (P j), w⟫ ∧ ∀ k, 0 ≤ ⟪homogeneous4 (P k), w⟫) →
          (∀ e i, 0 ≤ ⟪homogeneous4 (P i), W e⟫) →
          (∀ e f, e ≠ f → ¬ supportTrace (homogeneous4 ∘ P) (W e) ⊆ supportTrace (homogeneous4 ∘ P) (W f)) →
          (∀ f, 4 ≤ (supportTrace (homogeneous4 ∘ P) (W f)).card) →
          (∀ f, let V := supportTrace (homogeneous4 ∘ P) (W f)
            (V.card : ℝ) - ((V.powersetCard 2 ∩ exposedPairs (homogeneous4 ∘ P)).card : ℝ) + (4 : ℕ) = 2) →
          ((∑ _f : Fin m, (4 : ℕ)) = 2 * (n * (n - 3))) →
          ((n : ℝ) - (exposedPairs (homogeneous4 ∘ P)).card + (n * (n - 3) : ℕ) - (m : ℝ) = 0) →
          (4 : ℝ) ^ 2 * ((univ.filter (fun f => 4 ≤ (supportTrace (homogeneous4 ∘ P) (W f)).card)).card : ℝ) ≤
            C * (n : ℝ) ^ 2) := by
  intro h_univ
  obtain ⟨k, hk⟩ := exists_nat_gt (24 / (8 - C))
  let N := max k 5
  have hN5 : 5 ≤ N := le_max_right k 5
  have hNk : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left k 5
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h_gt24 : 24 < (8 - C) * (N : ℝ) := by
    have hk' : 24 < (8 - C) * (k : ℝ) := by
      have hm := (div_lt_iff₀ (by linarith : 0 < 8 - C)).mp hk
      linarith
    nlinarith
  obtain ⟨W, h_sep, h_nn, h_anti, h_c4, h_euF, h_rSum, h_eu4, h_eq8⟩ :=
    moment4_unconditional_exposed_facets N hN5
  have h_leC := h_univ N (N * (N - 3) / 2) hN5 (moment4Curve N) W
    h_sep h_nn h_anti (fun f => (h_c4 f).ge) h_euF h_rSum h_eu4
  rw [h_eq8] at h_leC
  nlinarith [mul_lt_mul_of_pos_right h_gt24 hN_pos]

end
end EpsNets3D
