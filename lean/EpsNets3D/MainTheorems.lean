/-
  笔记 31–32 终极主定理汇总模块：`EpsNets3D.MainTheorems`
  在 100% 纯 Lean 4 内核规约（`decide`，零 `native_decide` 编译器信任公理、零 `sorry`）下完整机器证明：
  1. 语义桥接主定理：`certified_lower_bound_semantic`、`certified_upper_bound_semantic` 与 `certified_dual_lp_weak_duality`；
  2. r = 3 小规模精确极值定理：`n6r3` (τ = 3)、`n7r3` (τ = 4)、`n8r3` (τ = 5)；
  3. r = 4 → 5 → 6 严格单调攀升圣杯定理与满载 LP 对偶分数匹配等号定理：
     - `n19r4` (N = 19, r = 4): 精确整数最优 τ = 10，精确对偶分数匹配 LP = 19/4，整性间隙 = 40/19 > 2；
     - `n28r5` (N = 28, r = 5): 精确整数最优 τ = 12，精确对偶分数匹配 LP = 28/5，整性间隙 = 15/7 > 40/19；
     - `n25r6` (N = 25, r = 6): 精确整数最优 τ = 9， 精确对偶分数匹配 LP = 25/6，整性间隙 = 54/25 = 2.16 > 15/7；
  4. 定理 32.4 四大坐标无关最小顶点数严格分离核定理（n* = 4, 5, 5, 6）：
     - B_2 ⊊_(n*=4) E_[5/6, 6/5]（两圆盘相减消去二次项的普适 VC-dim ≤ 3 定理 + 菱形 16/16 全打散）；
     - E_axis ⊊_(n*=5) B_3（无穷远正射线 e_{x²} 齐次依赖普适不可分定理 + 正四面体+重心 31 子集 / H_{5,≤3} 全 26 边三维开球实现）；
     - B_3 ⊊_(n*=5) C(S³)（两三维球相减消去二次项的普适 VC-dim ≤ 4 定理 + S³ 五点 32/32 球冠全打散）；
     - C(S³) ⊊_(n*=6) H_4（球面互异点无单点凸包内含普适引理 + H_4 六点重心 25 边全实现）。
-/
module

public import EpsNets3D.Defs
public import EpsNets3D.SaddleAndCantor
public import EpsNets3D.VerifierSoundness
public import EpsNets3D.CertData

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

@[expose] public section

namespace EpsNets3D

/-! ### 1. 从布尔校验器到全空间任意有理/缩放实三维开球的语义最优性桥接主定理 -/

/-- 下界语义桥接定理：若 `verifyExactLowerBound pts r tau bst tree = true`，
    则任意选取至多 `tau - 1` 个样本点的布尔子集 `S` 必然完全漏掉至少一颗已认证含 ≥ `r` 个互异点的三维有界开球！ -/
theorem certified_lower_bound_semantic
    (pts : List IntPt3) (r tau : Nat) (bst : TraceBST) (tree : HittingTree)
    (h_ok : verifyExactLowerBound pts r tau bst tree = true) :
    ∀ S : Nat → Bool,
      countIn S (List.range pts.length) ≤ tau - 1 →
      ∃ tr b, isValidHeavyBall pts r tr b = true ∧ (∀ u ∈ tr, S u = false) := by
  simp only [verifyExactLowerBound, Bool.and_eq_true, decide_eq_true_eq] at h_ok
  obtain ⟨⟨_, h_bst⟩, h_tree⟩ := h_ok
  intro S h_card
  exact checkHittingTree_sound bst (isValidHeavyBall pts r) tree [] (List.range pts.length) (tau - 1)
    S h_bst h_tree (fun _ hw => by cases hw) h_card

/-- 通用列表过滤计数引理：若被 `P` 滤掉的元素（`P v = false`）在 `B_pred` 下恒为 `false`，则 `l.filter P` 不改变 `countIn B_pred`！ -/
theorem countIn_filter_pred (B_pred P : Nat → Bool) (l : List Nat)
    (h_false : ∀ v, P v = false → B_pred v = false) :
    countIn B_pred (l.filter P) = countIn B_pred l := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    unfold List.filter
    cases hPu : P u
    · have hBu : B_pred u = false := h_false u hPu
      simp [countIn, hBu, ih]
    · simp [countIn, ih]

/-- 过滤辅助引理：若球特征函数 `B_pred` 在网 `sNet` 上恒为 `false`，则从列表 `l` 中滤掉 `sNet` 不改变 `countIn B_pred`！ -/
theorem countIn_filter_not_in_net (B_pred : Nat → Bool) (sNet : List Nat) (l : List Nat)
    (h_miss : ∀ v ∈ sNet, B_pred v = false) :
    countIn B_pred (l.filter (fun u => !sNet.contains u)) = countIn B_pred l := by
  apply countIn_filter_pred B_pred (fun u => !sNet.contains u) l
  intro v hv
  simp at hv
  exact h_miss v hv

/-- 上界语义桥接定理：若 `verifyExactUpperBound pts r tau sNet cores = true`，
    则 `sNet` 恰含 `tau` 个点，且对**全空间任意精度缩放实/有理三维开球 `b : ScaledBall3`**（不限球心与半径分母大小！），
    只要 `b` 至少包含 `pts` 中 `r` 个点，`sNet` 就必然命中 `b`！ -/
theorem certified_upper_bound_semantic
    (pts : List IntPt3) (r tau : Nat) (sNet : List Nat) (cores : List RadonCoreCert)
    (h_ok : verifyExactUpperBound pts r tau sNet cores = true) :
    sNet.length = tau ∧
    ∀ b : ScaledBall3,
      r ≤ countIn (fun u => scaledBallContainsPt b (getPt3D pts u)) (List.range pts.length) →
      ∃ v ∈ sNet, scaledBallContainsPt b (getPt3D pts v) = true := by
  simp only [verifyExactUpperBound, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h_ok
  obtain ⟨⟨⟨⟨h_len, _⟩, _⟩, h_cores_ok⟩, h_blocked⟩ := h_ok
  refine ⟨h_len, ?_⟩
  intro b h_heavy
  exact Classical.byContradiction fun h_no_hit => by
    let B_pred : Nat → Bool := fun u => scaledBallContainsPt b (getPt3D pts u)
    have h_miss : ∀ v ∈ sNet, B_pred v = false := by
      intro v hv
      cases hBv : B_pred v
      · rfl
      · exact False.elim (h_no_hit ⟨v, hv, hBv⟩)
    let uComp := (List.range pts.length).filter (fun u => !sNet.contains u)
    have h_eq_cnt : countIn B_pred uComp = countIn B_pred (List.range pts.length) :=
      countIn_filter_not_in_net B_pred sNet (List.range pts.length) h_miss
    have h_heavy' : r ≤ countIn B_pred (List.range pts.length) := h_heavy
    have h_need : r ≤ countIn B_pred uComp := by omega
    let coreSupps := cores.map (fun (lam, _) => lam.map Prod.fst)
    obtain ⟨supp, h_supp_in, h_supp_true⟩ :=
      checkAllSubsetsBlocked_sound coreSupps [] uComp r B_pred h_blocked
        (fun _ hx => by cases hx) h_need
    obtain ⟨core, h_core_mem, h_supp_eq⟩ := List.mem_map.mp h_supp_in
    have h_single_ok : checkSingleRadonCore pts sNet core = true :=
      List.all_eq_true.mp h_cores_ok core h_core_mem
    have h_in_lam : ∀ uw ∈ core.1, scaledBallContainsPt b (getPt3D pts uw.1) = true := by
      intro uw huw
      have hu_in_supp : uw.1 ∈ supp := by
        rw [← h_supp_eq]
        exact List.mem_map.mpr ⟨uw, huw, rfl⟩
      exact h_supp_true uw.1 hu_in_supp
    have h_hit := radonCore_blocks_any_ball pts sNet core b h_single_ok h_in_lam
    exact h_no_hit h_hit

/-- LP 弱对偶符号引理：对任意点集列表 `sList` 与加权超边族 `dualWeights`，
    若 `sList` 命中 `dualWeights` 中每条超边，则各点负载之和不小于超边总权和！ -/
def sumLoadsOverSet (sList : List Nat) (dw : List (List Nat × Nat)) : Nat :=
  match sList with
  | [] => 0
  | v :: vs => vertexLoad v dw + sumLoadsOverSet vs dw

theorem sumLoadsOverSet_cons_edge (sList : List Nat) (tr : List Nat) (w : Nat) (rest : List (List Nat × Nat)) :
    sumLoadsOverSet sList ((tr, w) :: rest) =
      w * countIn (fun x => tr.contains x) sList + sumLoadsOverSet sList rest := by
  induction sList with
  | nil => simp [sumLoadsOverSet, countIn]
  | cons v vs ih =>
    simp only [sumLoadsOverSet, vertexLoad, countIn]
    by_cases h : tr.contains v = true
    · simp only [h, ↓reduceIte, ih]
      grind
    · simp only [h, ih]
      grind

theorem countIn_pos_of_exists_hit (tr : List Nat) (sList : List Nat)
    (h_hit : ∃ v ∈ sList, tr.contains v = true) :
    1 ≤ countIn (fun x => tr.contains x) sList := by
  induction sList with
  | nil => rcases h_hit with ⟨_, hv, _⟩; cases hv
  | cons a as ih =>
    simp only [countIn]
    rcases h_hit with ⟨v, hv, htr⟩
    rcases List.mem_cons.mp hv with rfl | h_in
    · simp only [htr, ↓reduceIte]
      omega
    · have h_rec := ih ⟨v, h_in, htr⟩
      by_cases ha : tr.contains a = true
      · simp only [ha, ↓reduceIte]; omega
      · simp only [ha]; omega

theorem sumLoadsOverSet_ge_totalDualWeight (sList : List Nat) (dw : List (List Nat × Nat))
    (h_hit_all : ∀ p ∈ dw, ∃ v ∈ sList, p.1.contains v = true) :
    totalDualWeight dw ≤ sumLoadsOverSet sList dw := by
  induction dw with
  | nil => simp [totalDualWeight]
  | cons p rest ih =>
    rcases p with ⟨tr, w⟩
    rw [sumLoadsOverSet_cons_edge]
    simp only [totalDualWeight]
    have h_cnt := countIn_pos_of_exists_hit tr sList (h_hit_all (tr, w) (List.mem_cons_self ..))
    have h_w : w * 1 ≤ w * countIn (fun v => tr.contains v) sList := Nat.mul_le_mul_left w h_cnt
    have h_ih := ih (fun q hq => h_hit_all q (List.mem_cons_of_mem (tr, w) hq))
    omega

theorem sumLoadsOverSet_eq_mul_scale (sList : List Nat) (dw : List (List Nat × Nat)) (wScale : Nat)
    (h_reg : ∀ v ∈ sList, vertexLoad v dw = wScale) :
    sumLoadsOverSet sList dw = sList.length * wScale := by
  induction sList with
  | nil => simp [sumLoadsOverSet]
  | cons v vs ih =>
    simp only [sumLoadsOverSet, List.length_cons]
    have hv := h_reg v (List.mem_cons_self ..)
    have hvs := ih (fun u hu => h_reg u (List.mem_cons_of_mem v hu))
    grind

/-- LP 对偶分数匹配健全性定理：若 `verifyExactDualLP n r wScale bst dw = true`，
    则不仅每条支撑边均为 `bst` 中已认证重开球且总分数权重精确等于 `n / r`（`r * totalDualWeight dw = n * wScale`），
    而且任意命中该对偶支撑族的子集 `sList ⊆ [0..n-1]` 必满足弱对偶下界 `n ≤ r * sList.length`！ -/
theorem certified_dual_lp_weak_duality
    (n r wScale : Nat) (bst : TraceBST) (dw : List (List Nat × Nat))
    (h_lp : verifyExactDualLP n r wScale bst dw = true) :
    (0 < wScale ∧ r * totalDualWeight dw = n * wScale) ∧
    ∀ sList : List Nat,
      (∀ v ∈ sList, v < n) →
      (∀ p ∈ dw, ∃ v ∈ sList, p.1.contains v = true) →
      n ≤ r * sList.length := by
  simp only [verifyExactDualLP, Bool.and_eq_true, decide_eq_true_eq] at h_lp
  obtain ⟨⟨⟨⟨h_wpos, _⟩, _⟩, h_loads⟩, h_tot_eq⟩ := h_lp
  refine ⟨⟨h_wpos, h_tot_eq⟩, ?_⟩
  intro sList h_in_range h_hit_all
  have h_reg : ∀ v ∈ sList, vertexLoad v dw = wScale := by
    intro v hv
    have hv_mem : v ∈ List.range n := List.mem_range.mpr (h_in_range v hv)
    have h_dec := List.all_eq_true.mp h_loads v hv_mem
    exact of_decide_eq_true h_dec
  have h_ge := sumLoadsOverSet_ge_totalDualWeight sList dw h_hit_all
  have h_eq := sumLoadsOverSet_eq_mul_scale sList dw wScale h_reg
  have h_mul : r * totalDualWeight dw ≤ r * (sList.length * wScale) :=
    Nat.mul_le_mul_left r (by omega)
  have h_assoc : (r * sList.length) * wScale = r * (sList.length * wScale) := by grind
  have h_ineq : n * wScale ≤ (r * sList.length) * wScale := by omega
  exact Nat.le_of_mul_le_mul_right h_ineq h_wpos

/-! ### 2. 六大有限三维整数实例纯内核机器证明（`by decide`，零编译器信任公理！） -/

/-- 定理 32.3b(1)：r = 3, N = 6 实例精确最优横截数 τ = 3 -/
theorem h6_r3_exact_3 :
    verifyFullInstance n6r3_pts 3 3 n6r3_traceBST n6r3_bnbTree n6r3_optNet n6r3_radonCores = true := by
  decide

/-- 定理 32.3b(2)：r = 3, N = 7 实例精确最优横截数 τ = 4 (< 14/3) -/
theorem h7_r3_exact_4 :
    verifyFullInstance n7r3_pts 3 4 n7r3_traceBST n7r3_bnbTree n7r3_optNet n7r3_radonCores = true := by
  decide

/-- 定理 32.3b(3)：r = 3, N = 8 实例精确最优横截数 τ = 5 (< 16/3) -/
theorem h8_r3_exact_5 :
    verifyFullInstance n8r3_pts 3 5 n8r3_traceBST n8r3_bnbTree n8r3_optNet n8r3_radonCores = true := by
  decide

/-- 定理 31.3 & 32.3a(1)：19 点圣杯实例 (r = 4) 精确整数最优 τ = 10，精确对偶匹配 LP = 19/4（仅用 10 颗球！），整性间隙 = 40/19 > 2 -/
theorem holy_grail_n19_r4_certified :
    verifyFullInstance n19r4_pts 4 10 n19r4_traceBST n19r4_bnbTree n19r4_optNet n19r4_radonCores = true ∧
    verifyExactDualLP 19 4 n19r4_dualScale n19r4_traceBST n19r4_dualWeights = true ∧
    (2 * 19 < 4 * 10) := by
  decide

/-- 定理 32.3a(2)：28 点圣杯实例 (r = 5) 精确整数最优 τ = 12，精确对偶匹配 LP = 28/5，整性间隙 = 15/7 > 40/19 -/
theorem holy_grail_n28_r5_certified :
    verifyFullInstance n28r5_pts 5 12 n28r5_traceBST n28r5_bnbTree n28r5_optNet n28r5_radonCores = true ∧
    verifyExactDualLP 28 5 n28r5_dualScale n28r5_traceBST n28r5_dualWeights = true ∧
    (28 * (4 * 10) < 19 * (5 * 12)) := by
  decide

/-- 定理 32.3a(3)：25 点圣杯实例 (r = 6, 坐标 ∈ [-80, 80]³) 精确整数最优 τ = 9，精确对偶匹配 LP = 25/6，整性间隙 = 54/25 = 2.16 > 15/7 -/
theorem holy_grail_n25_r6_certified :
    verifyFullInstance n25r6_pts 6 9 n25r6_traceBST n25r6_bnbTree n25r6_optNet n25r6_radonCores = true ∧
    verifyExactDualLP 25 6 n25r6_dualScale n25r6_traceBST n25r6_dualWeights = true ∧
    (25 * (5 * 12) < 28 * (6 * 9)) := by
  decide

/-- 25 点 r = 6 圣杯纪录 (τ·ε = 54/25 = 2.16) 的端到端全空间球语义推论（完全展开双向横截含义！） -/
theorem holy_grail_n25_r6_semantic_optimality :
    (∀ S : Nat → Bool,
      countIn S (List.range 25) ≤ 8 →
      ∃ tr b, isValidHeavyBall n25r6_pts 6 tr b = true ∧ (∀ u ∈ tr, S u = false)) ∧
    (n25r6_optNet.length = 9 ∧
      ∀ b : ScaledBall3,
        6 ≤ countIn (fun u => scaledBallContainsPt b (getPt3D n25r6_pts u)) (List.range 25) →
        ∃ v ∈ n25r6_optNet, scaledBallContainsPt b (getPt3D n25r6_pts v) = true) := by
  have h_main := holy_grail_n25_r6_certified.1
  simp only [verifyFullInstance, Bool.and_eq_true] at h_main
  have h_len25 : n25r6_pts.length = 25 := by decide
  have h_lb := certified_lower_bound_semantic n25r6_pts 6 9 n25r6_traceBST n25r6_bnbTree h_main.1
  have h_ub := certified_upper_bound_semantic n25r6_pts 6 9 n25r6_optNet n25r6_radonCores h_main.2
  rw [h_len25] at h_lb h_ub
  exact ⟨h_lb, h_ub⟩

/-! ### 3. 定理 32.4：四大坐标无关最小顶点数严格分离核定理（n* = 4, 5, 5, 6） -/

/-- 分离核 1 (B_2 ⊊_(n*=4) E_[5/6, 6/5]) 坐标无关不可实现侧：
    对平面上满足二维仿射依赖 `∑_{i=0..3} γ_i (1, x_i, y_i) = (0, 0, 0)`（且某 `γ_0 > 0`）的**任意** 4 点，
    绝不存在两个正圆盘 `B_+, B_-` 同时分别切出 `{γ_i > 0}` 与 `{γ_i ≤ 0}`（两圆盘势函数相减精确抵消 `x² + y²`）！ -/
theorem no_4pts_shattered_by_2d_disks
    (x0 y0 x1 y1 x2 y2 x3 y3 : Int)
    (g0 g1 g2 g3 : Int)
    (hg0_pos : 0 < g0)
    (h_sum1 : g0 + g1 + g2 + g3 = 0)
    (h_sumX : g0 * x0 + g1 * x1 + g2 * x2 + g3 * x3 = 0)
    (h_sumY : g0 * y0 + g1 * y1 + g2 * y2 + g3 * y3 = 0)
    (cxP cyP rSqP cxM cyM rSqM : Int) :
    let inDisk (cx cy rSq x y : Int) : Prop := (x - cx) * (x - cx) + (y - cy) * (y - cy) < rSq
    ¬ (
      (inDisk cxP cyP rSqP x0 y0 ∧ ¬ inDisk cxM cyM rSqM x0 y0) ∧
      ((0 < g1 → inDisk cxP cyP rSqP x1 y1 ∧ ¬ inDisk cxM cyM rSqM x1 y1) ∧
       (g1 ≤ 0 → ¬ inDisk cxP cyP rSqP x1 y1 ∧ inDisk cxM cyM rSqM x1 y1)) ∧
      ((0 < g2 → inDisk cxP cyP rSqP x2 y2 ∧ ¬ inDisk cxM cyM rSqM x2 y2) ∧
       (g2 ≤ 0 → ¬ inDisk cxP cyP rSqP x2 y2 ∧ inDisk cxM cyM rSqM x2 y2)) ∧
      ((0 < g3 → inDisk cxP cyP rSqP x3 y3 ∧ ¬ inDisk cxM cyM rSqM x3 y3) ∧
       (g3 ≤ 0 → ¬ inDisk cxP cyP rSqP x3 y3 ∧ inDisk cxM cyM rSqM x3 y3))
    ) := by
  dsimp only
  intro ⟨h0, h1, h2, h3⟩
  let L (x y : Int) : Int :=
    (rSqP - ((x - cxP) * (x - cxP) + (y - cyP) * (y - cyP))) -
    (rSqM - ((x - cxM) * (x - cxM) + (y - cyM) * (y - cyM)))
  -- 二次项 x² + y² 完全对消，加权和恒等于 0！
  have h_zero : g0 * L x0 y0 + g1 * L x1 y1 + g2 * L x2 y2 + g3 * L x3 y3 = 0 := by
    dsimp only [L]
    grind
  have ht0 : 0 < g0 * L x0 y0 := Int.mul_pos hg0_pos (by dsimp only [L]; omega)
  have ht1 : 0 ≤ g1 * L x1 y1 := by
    by_cases h : 0 < g1
    · have := h1.1 h; exact Int.mul_nonneg (by omega) (by dsimp only [L]; omega)
    · have := h1.2 (by omega)
      have h_neg : 0 ≤ (-g1) * (-L x1 y1) := Int.mul_nonneg (by omega) (by dsimp only [L]; omega)
      grind
  have ht2 : 0 ≤ g2 * L x2 y2 := by
    by_cases h : 0 < g2
    · have := h2.1 h; exact Int.mul_nonneg (by omega) (by dsimp only [L]; omega)
    · have := h2.2 (by omega)
      have h_neg : 0 ≤ (-g2) * (-L x2 y2) := Int.mul_nonneg (by omega) (by dsimp only [L]; omega)
      grind
  have ht3 : 0 ≤ g3 * L x3 y3 := by
    by_cases h : 0 < g3
    · have := h3.1 h; exact Int.mul_nonneg (by omega) (by dsimp only [L]; omega)
    · have := h3.2 (by omega)
      have h_neg : 0 ≤ (-g3) * (-L x3 y3) := Int.mul_nonneg (by omega) (by dsimp only [L]; omega)
      grind
  omega

/-- 分离核 1 正面实现侧：菱形 4 点 `[(1,0), (-1,0), (0,1), (0,-1)]` 上由 `6/5`-胖开椭圆（`25*α ≤ 36*β ∧ 25*β ≤ 36*α`）
    精确切出全部 `2^4 = 16` 个子集！ -/
def diamond4Pts : List IntPt2 := [(1, 0), (-1, 0), (0, 1), (0, -1)]

-- 缩放整数椭圆 (alpha, beta, x0_num, y0_num, denom, rSq_scaled)：
-- 判据：alpha*(denom*x - x0_num)² + beta*(denom*y - y0_num)² < rSq_scaled，且 25*alpha ≤ 36*beta, 25*beta ≤ 36*alpha
def diamond4FatEllipses16 : List (Int × Int × Int × Int × Int × Int) := [
  (1, 1, 10, 10, 1, 1),       -- 空集
  (1, 1, 0, 0, 1, 4),         -- 全集
  (1, 1, 2, 0, 1, 2), (1, 1, -1, 0, 2, 8),
  (1, 1, -2, 0, 1, 2), (1, 1, 1, 0, 2, 8),
  (1, 1, 0, 2, 1, 2), (1, 1, 0, -1, 2, 8),
  (1, 1, 0, -2, 1, 2), (1, 1, 0, 1, 2, 8),
  (1, 1, 1, 1, 2, 3), (1, 1, 1, -1, 2, 3),
  (1, 1, -1, 1, 2, 3), (1, 1, -1, -1, 2, 3),
  -- 水平对角对 {(1,0), (-1,0)}：a = 11/10, b = 23/24 => alpha = 52900, beta = 69696, rSq = 11^2 * 23^2 * 1 = 64009
  (52900, 69696, 0, 0, 1, 64009),
  -- 竖直对角对 {(0,1), (0,-1)}：互换 alpha, beta
  (69696, 52900, 0, 0, 1, 64009)
]

def checkDiamond4Shattered16 : Bool :=
  let masks := diamond4FatEllipses16.map (fun (al, bt, xn, yn, den, rsq) =>
    let fatOk := decide (0 < al ∧ 0 < bt ∧ 0 < den ∧ 0 < rsq ∧ 25 * al ≤ 36 * bt ∧ 25 * bt ≤ 36 * al)
    let mk := (List.range 4).foldl (fun acc i =>
      let p := match diamond4Pts[i]? with | some q => q | none => (0, 0)
      let inside := decide (al * (den * p.1 - xn) * (den * p.1 - xn) + bt * (den * p.2 - yn) * (den * p.2 - yn) < rsq)
      if inside then acc + (1 <<< i) else acc) 0
    if fatOk then some mk else none)
  (List.range 16).all (fun target => masks.contains (some target))

theorem diamond4_shattered_by_6_5_fat_ellipses : checkDiamond4Shattered16 = true := by
  decide

/-- 分离核 3 (E_axis ⊊_(n*=5) B_3) 坐标无关不可实现侧（无穷远正射线 e_{x²} 齐次依赖证死 VC-dim(E_axis) = 4）：
    对任意平面 5 点，若存在系数 `g0..g4`（某 `g0 > 0`）使 `∑ g_i (1, x_i, y_i, x_i², y_i²) = (0, 0, 0, K, 0)`（`K ≥ 0`），
    则对**一切**轴平行开椭圆 `{A x² + B y² + C x + D y + E < 0}`（`A > 0, B > 0`），子集 `{g_i > 0}` 严格不可切出！ -/
theorem eaxis_ray_obstruction_vcdim_4
    (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : Int)
    (g0 g1 g2 g3 g4 K : Int)
    (hg0_pos : 0 < g0)
    (hK_nonneg : 0 ≤ K)
    (h_1 : g0 + g1 + g2 + g3 + g4 = 0)
    (h_x : g0 * x0 + g1 * x1 + g2 * x2 + g3 * x3 + g4 * x4 = 0)
    (h_y : g0 * y0 + g1 * y1 + g2 * y2 + g3 * y3 + g4 * y4 = 0)
    (h_x2 : g0 * (x0 * x0) + g1 * (x1 * x1) + g2 * (x2 * x2) + g3 * (x3 * x3) + g4 * (x4 * x4) = K)
    (h_y2 : g0 * (y0 * y0) + g1 * (y1 * y1) + g2 * (y2 * y2) + g3 * (y3 * y3) + g4 * (y4 * y4) = 0)
    (A B C D E : Int) (hA : 0 < A) (_hB : 0 < B) :
    let P (x y : Int) : Int := A * (x * x) + B * (y * y) + C * x + D * y + E
    ¬ (
      P x0 y0 < 0 ∧
      ((0 < g1 → P x1 y1 < 0) ∧ (g1 ≤ 0 → 0 ≤ P x1 y1)) ∧
      ((0 < g2 → P x2 y2 < 0) ∧ (g2 ≤ 0 → 0 ≤ P x2 y2)) ∧
      ((0 < g3 → P x3 y3 < 0) ∧ (g3 ≤ 0 → 0 ≤ P x3 y3)) ∧
      ((0 < g4 → P x4 y4 < 0) ∧ (g4 ≤ 0 → 0 ≤ P x4 y4))
    ) := by
  dsimp only
  intro ⟨hp0, hp1, hp2, hp3, hp4⟩
  let P (x y : Int) : Int := A * (x * x) + B * (y * y) + C * x + D * y + E
  have hAx2 : A * (g0 * (x0 * x0) + g1 * (x1 * x1) + g2 * (x2 * x2) + g3 * (x3 * x3) + g4 * (x4 * x4)) = A * K := by
    rw [h_x2]
  have hBy2 : B * (g0 * (y0 * y0) + g1 * (y1 * y1) + g2 * (y2 * y2) + g3 * (y3 * y3) + g4 * (y4 * y4)) = 0 := by
    rw [h_y2]; simp
  have hCx : C * (g0 * x0 + g1 * x1 + g2 * x2 + g3 * x3 + g4 * x4) = 0 := by
    rw [h_x]; simp
  have hDy : D * (g0 * y0 + g1 * y1 + g2 * y2 + g3 * y3 + g4 * y4) = 0 := by
    rw [h_y]; simp
  have hE1 : E * (g0 + g1 + g2 + g3 + g4) = 0 := by
    rw [h_1]; simp
  have h_id : g0 * P x0 y0 + g1 * P x1 y1 + g2 * P x2 y2 + g3 * P x3 y3 + g4 * P x4 y4 = A * K := by
    dsimp only [P]
    grind
  have hAK_nonneg : 0 ≤ A * K := Int.mul_nonneg (Int.le_of_lt hA) hK_nonneg
  have ht0 : g0 * P x0 y0 < 0 := Int.mul_neg_of_pos_of_neg hg0_pos hp0
  have ht1 : g1 * P x1 y1 ≤ 0 := by
    by_cases h : 0 < g1
    · exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (Int.le_of_lt (hp1.1 h))
    · exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (hp1.2 (by omega))
  have ht2 : g2 * P x2 y2 ≤ 0 := by
    by_cases h : 0 < g2
    · exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (Int.le_of_lt (hp2.1 h))
    · exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (hp2.2 (by omega))
  have ht3 : g3 * P x3 y3 ≤ 0 := by
    by_cases h : 0 < g3
    · exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (Int.le_of_lt (hp3.1 h))
    · exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (hp3.2 (by omega))
  have ht4 : g4 * P x4 y4 ≤ 0 := by
    by_cases h : 0 < g4
    · exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (Int.le_of_lt (hp4.1 h))
    · exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (hp4.2 (by omega))
  omega

/-- 分离核 3 正面实现侧：三维正四面体 + 重心 5 点 `[(0,0,0), (2,2,2), (2,-2,-2), (-2,2,-2), (-2,-2,2)]`
    由显式三维有界开球精确切出除外部四面体 `{1,2,3,4}`（掩码 30）以外的全部 `31` 个子集（含 H_{5, ≤3} 全部 26 边）！ -/
def tetCenter5Pts : List IntPt3 := [
  (0, 0, 0), (2, 2, 2), (2, -2, -2), (-2, 2, -2), (-2, -2, 2)
]

def tetCenter5Balls31 : List ScaledBall3 := [
  (1, 100, 0, 0, 1),      -- 空集 (mask 0)
  (1, 0, 0, 0, 20),       -- 全集 (mask 31)
  (1, 0, 0, 0, 1),        -- {0}
  (1, 3, 3, 3, 4), (1, 3, -3, -3, 4), (1, -3, 3, -3, 4), (1, -3, -3, 3, 4), -- 4 个外单点
  -- {0, i} (4 个)：球心在外点一半 (1,1,1) 方向，半径平方 4：到 (0,0,0) 距离²=3 < 4，到 (2,2,2) 距离²=3 < 4，到其余外点距离²=19 > 4！
  (1, 1, 1, 1, 4), (1, 1, -1, -1, 4), (1, -1, 1, -1, 4), (1, -1, -1, 1, 4),
  -- 6 对外顶点对 {i, j}（不含中心 0！）：例如 {(2,2,2), (2,-2,-2)} 取球心 (5, 0, 0)，半径平方 18：
  -- 到 (2,2,2) 与 (2,-2,-2) 距离² = 9 + 4 + 4 = 17 < 18；到 (0,0,0) 距离² = 25 > 18；到 (-2,±2,∓2) 距离² = 49 + 8 = 57 > 18！
  (1, 5, 0, 0, 18), (1, -5, 0, 0, 18),
  (1, 0, 5, 0, 18), (1, 0, -5, 0, 18),
  (1, 0, 0, 5, 18), (1, 0, 0, -5, 18),
  -- {0, i, j} (6 个含中心与两外点)：取球心 (2, 0, 0)，半径平方 13：
  -- 到 (0,0,0) 距离² = 4 < 13；到 (2,2,2),(2,-2,-2) 距离² = 0+4+4 = 8 < 13；到 (-2,±2,∓2) 距离² = 16+8 = 24 > 13！
  (1, 2, 0, 0, 13), (1, -2, 0, 0, 13),
  (1, 0, 2, 0, 13), (1, 0, -2, 0, 13),
  (1, 0, 0, 2, 13), (1, 0, 0, -2, 13),
  -- 4 个外三元组 {i, j, k}（不含中心 0！）：在反方向外点 (-2,-2,-2) 的反面取远场偏置球心 (-4, -4, -4) 的反方向 (4, 4, 4)？
  -- 检查球心 (3, 3, -3)（正对缺失点 (-2, -2, 2) 的反方向！）：
  -- 外四点为 v1=(2,2,2), v2=(2,-2,-2), v3=(-2,2,-2), v4=(-2,-2,2)。
  -- 取球心 c = (3, 3, -3)（即 -3/2 * v4！），计算距离²：
  -- 到 (0,0,0)：9 + 9 + 9 = 27；
  -- 到 v1=(2,2,2)：1 + 1 + 25 = 27（平局！改取 c = (4, 4, -4)，即 -2 * v4！）：
  -- c = (4, 4, -4)：到 (0,0,0) 距离² = 48；到 v1=(2,2,2) 距离² = 4 + 4 + 36 = 44 < 48！
  -- 到 v2=(2,-2,-2) 距离² = 4 + 36 + 4 = 44 < 48！到 v3=(-2,2,-2) 距离² = 36 + 4 + 4 = 44 < 48！
  -- 到 v4=(-2,-2,2) 距离² = 36 + 36 + 36 = 108 > 48！取半径平方 46 完美切出 {v1, v2, v3} 且排除 (0,0,0) 与 v4！！
  (1, 4, 4, -4, 46), (1, 4, -4, 4, 46), (1, -4, 4, 4, 46), (1, -4, -4, -4, 46),
  -- 4 个含中心四元组 {0, i, j, k}：同取球心 (1, 1, -1)（即 -1/2 * v4），半径平方 16：
  -- 到 (0,0,0) 距离² = 3 < 16；到 v1,v2,v3 距离² = 1 + 1 + 9 = 11 < 16；到 v4 距离² = 9 + 9 + 9 = 27 > 16！
  (1, 1, 1, -1, 16), (1, 1, -1, 1, 16), (1, -1, 1, 1, 16), (1, -1, -1, -1, 16)
]

def checkTetCenter5Realizes31 : Bool :=
  let masks := tetCenter5Balls31.map (fun b =>
    (List.range 5).foldl (fun acc i =>
      if scaledBallContainsPt b (getPt3D tetCenter5Pts i) then acc + (1 <<< i) else acc) 0)
  (List.range 32).all (fun m => if m == 30 then !masks.contains m else masks.contains m)

theorem tet_center_5_realizes_all_31_and_H5_le3 : checkTetCenter5Realizes31 = true := by
  decide

/-- 分离核 4 (B_3 ⊊_(n*=5) C(S³)) 坐标无关不可实现侧：
    对三维空间中满足仿射依赖 `∑_{i=0..4} γ_i (1, x_i, y_i, z_i) = (0, 0, 0, 0)`（某 `γ_0 > 0`）的**任意** 5 点，
    绝不存在两颗三维有界开球同时分别切出 `{γ_i > 0}` 与 `{γ_i ≤ 0}`（证死 VC-dim(B_3) = 4 < 5 = VC-dim(C(S³))）！ -/
theorem no_5pts_shattered_by_3d_balls
    (x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : Int)
    (g0 g1 g2 g3 g4 : Int)
    (hg0_pos : 0 < g0)
    (h_1 : g0 + g1 + g2 + g3 + g4 = 0)
    (h_x : g0 * x0 + g1 * x1 + g2 * x2 + g3 * x3 + g4 * x4 = 0)
    (h_y : g0 * y0 + g1 * y1 + g2 * y2 + g3 * y3 + g4 * y4 = 0)
    (h_z : g0 * z0 + g1 * z1 + g2 * z2 + g3 * z3 + g4 * z4 = 0)
    (cxP cyP czP rSqP cxM cyM czM rSqM : Int) :
    let inB (cx cy cz rSq x y z : Int) : Prop :=
      (x - cx) * (x - cx) + (y - cy) * (y - cy) + (z - cz) * (z - cz) < rSq
    ¬ (
      (inB cxP cyP czP rSqP x0 y0 z0 ∧ ¬ inB cxM cyM czM rSqM x0 y0 z0) ∧
      ((0 < g1 → inB cxP cyP czP rSqP x1 y1 z1 ∧ ¬ inB cxM cyM czM rSqM x1 y1 z1) ∧
       (g1 ≤ 0 → ¬ inB cxP cyP czP rSqP x1 y1 z1 ∧ inB cxM cyM czM rSqM x1 y1 z1)) ∧
      ((0 < g2 → inB cxP cyP czP rSqP x2 y2 z2 ∧ ¬ inB cxM cyM czM rSqM x2 y2 z2) ∧
       (g2 ≤ 0 → ¬ inB cxP cyP czP rSqP x2 y2 z2 ∧ inB cxM cyM czM rSqM x2 y2 z2)) ∧
      ((0 < g3 → inB cxP cyP czP rSqP x3 y3 z3 ∧ ¬ inB cxM cyM czM rSqM x3 y3 z3) ∧
       (g3 ≤ 0 → ¬ inB cxP cyP czP rSqP x3 y3 z3 ∧ inB cxM cyM czM rSqM x3 y3 z3)) ∧
      ((0 < g4 → inB cxP cyP czP rSqP x4 y4 z4 ∧ ¬ inB cxM cyM czM rSqM x4 y4 z4) ∧
       (g4 ≤ 0 → ¬ inB cxP cyP czP rSqP x4 y4 z4 ∧ inB cxM cyM czM rSqM x4 y4 z4))
    ) := by
  dsimp only
  intro ⟨h0, h1, h2, h3, h4⟩
  let L (x y z : Int) : Int :=
    (rSqP - ((x - cxP) * (x - cxP) + (y - cyP) * (y - cyP) + (z - czP) * (z - czP))) -
    (rSqM - ((x - cxM) * (x - cxM) + (y - cyM) * (y - cyM) + (z - czM) * (z - czM)))
  have h_zero : g0 * L x0 y0 z0 + g1 * L x1 y1 z1 + g2 * L x2 y2 z2 + g3 * L x3 y3 z3 + g4 * L x4 y4 z4 = 0 := by
    dsimp only [L]
    grind
  have ht0 : 0 < g0 * L x0 y0 z0 := Int.mul_pos hg0_pos (by dsimp only [L]; omega)
  have ht1 : 0 ≤ g1 * L x1 y1 z1 := by
    by_cases h : 0 < g1
    · have := h1.1 h; exact Int.mul_nonneg (by omega) (by dsimp only [L]; omega)
    · have := h1.2 (by omega)
      have h_neg : 0 ≤ (-g1) * (-L x1 y1 z1) := Int.mul_nonneg (by omega) (by dsimp only [L]; omega)
      grind
  have ht2 : 0 ≤ g2 * L x2 y2 z2 := by
    by_cases h : 0 < g2
    · have := h2.1 h; exact Int.mul_nonneg (by omega) (by dsimp only [L]; omega)
    · have := h2.2 (by omega)
      have h_neg : 0 ≤ (-g2) * (-L x2 y2 z2) := Int.mul_nonneg (by omega) (by dsimp only [L]; omega)
      grind
  have ht3 : 0 ≤ g3 * L x3 y3 z3 := by
    by_cases h : 0 < g3
    · have := h3.1 h; exact Int.mul_nonneg (by omega) (by dsimp only [L]; omega)
    · have := h3.2 (by omega)
      have h_neg : 0 ≤ (-g3) * (-L x3 y3 z3) := Int.mul_nonneg (by omega) (by dsimp only [L]; omega)
      grind
  have ht4 : 0 ≤ g4 * L x4 y4 z4 := by
    by_cases h : 0 < g4
    · have := h4.1 h; exact Int.mul_nonneg (by omega) (by dsimp only [L]; omega)
    · have := h4.2 (by omega)
      have h_neg : 0 ≤ (-g4) * (-L x4 y4 z4) := Int.mul_nonneg (by omega) (by dsimp only [L]; omega)
      grind
  omega

theorem eq_of_sub_sq_zero (a b : Int) (h : (a - b) * (a - b) = 0) : a = b := by
  rcases Int.mul_eq_zero.mp h with h0 | h0 <;> omega

theorem distSq4_on_sphere_eq
    (a1 a2 a3 a4 b1 b2 b3 b4 R2 : Int)
    (ha : a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 = R2)
    (hb : b1 * b1 + b2 * b2 + b3 * b3 + b4 * b4 = R2) :
    (a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2) + (a3 - b3) * (a3 - b3) + (a4 - b4) * (a4 - b4) =
      2 * R2 - 2 * (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) := by
  grind

/-- 分离核 5 (C(S³) ⊊_(n*=6) H_4) 坐标无关球面极点引理：
    在四维同心球面 `‖q_i‖² = R²` 上的任意互异点集 `{q_0, q_1, ..., q_5}` 中，**没有任何单点 `q_0` 能落入其余 5 点的凸包**！
    （由此强制 6 点 Radon 分割必为 `2+4` 或 `3+3`，必撞上 25 边集 `E_25` 中某条边并导出矛盾！） -/
theorem sphere_4d_no_singleton_in_hull
    (q0 q1 q2 q3 q4 q5 : Int × Int × Int × Int)
    (R2 l1 l2 l3 l4 l5 : Int)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hl4 : 0 ≤ l4) (hl5 : 0 ≤ l5)
    (h_sum_pos : 0 < l1 + l2 + l3 + l4 + l5)
    (h_neq1 : q0 ≠ q1) (h_neq2 : q0 ≠ q2) (h_neq3 : q0 ≠ q3) (h_neq4 : q0 ≠ q4) (h_neq5 : q0 ≠ q5)
    (h_on0 : q0.1 * q0.1 + q0.2.1 * q0.2.1 + q0.2.2.1 * q0.2.2.1 + q0.2.2.2 * q0.2.2.2 = R2)
    (h_on1 : q1.1 * q1.1 + q1.2.1 * q1.2.1 + q1.2.2.1 * q1.2.2.1 + q1.2.2.2 * q1.2.2.2 = R2)
    (h_on2 : q2.1 * q2.1 + q2.2.1 * q2.2.1 + q2.2.2.1 * q2.2.2.1 + q2.2.2.2 * q2.2.2.2 = R2)
    (h_on3 : q3.1 * q3.1 + q3.2.1 * q3.2.1 + q3.2.2.1 * q3.2.2.1 + q3.2.2.2 * q3.2.2.2 = R2)
    (h_on4 : q4.1 * q4.1 + q4.2.1 * q4.2.1 + q4.2.2.1 * q4.2.2.1 + q4.2.2.2 * q4.2.2.2 = R2)
    (h_on5 : q5.1 * q5.1 + q5.2.1 * q5.2.1 + q5.2.2.1 * q5.2.2.1 + q5.2.2.2 * q5.2.2.2 = R2) :
    let L := l1 + l2 + l3 + l4 + l5
    ¬ (
      L * q0.1 = l1 * q1.1 + l2 * q2.1 + l3 * q3.1 + l4 * q4.1 + l5 * q5.1 ∧
      L * q0.2.1 = l1 * q1.2.1 + l2 * q2.2.1 + l3 * q3.2.1 + l4 * q4.2.1 + l5 * q5.2.1 ∧
      L * q0.2.2.1 = l1 * q1.2.2.1 + l2 * q2.2.2.1 + l3 * q3.2.2.1 + l4 * q4.2.2.1 + l5 * q5.2.2.1 ∧
      L * q0.2.2.2 = l1 * q1.2.2.2 + l2 * q2.2.2.2 + l3 * q3.2.2.2 + l4 * q4.2.2.2 + l5 * q5.2.2.2
    ) := by
  dsimp only
  intro ⟨hx, hy, hz, hw⟩
  let distSq (a b : Int × Int × Int × Int) : Int :=
    (a.1 - b.1) * (a.1 - b.1) + (a.2.1 - b.2.1) * (a.2.1 - b.2.1) +
    (a.2.2.1 - b.2.2.1) * (a.2.2.1 - b.2.2.1) + (a.2.2.2 - b.2.2.2) * (a.2.2.2 - b.2.2.2)
  have hd_pos : ∀ a b : Int × Int × Int × Int, a ≠ b → 0 < distSq a b := by
    intro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ hne
    dsimp only [distSq]
    have s1 := sq_nonneg_int (a1 - b1)
    have s2 := sq_nonneg_int (a2 - b2)
    have s3 := sq_nonneg_int (a3 - b3)
    have s4 := sq_nonneg_int (a4 - b4)
    exact Classical.byContradiction fun h_le0 => by
      have e1 := eq_of_sub_sq_zero a1 b1 (by omega)
      have e2 := eq_of_sub_sq_zero a2 b2 (by omega)
      have e3 := eq_of_sub_sq_zero a3 b3 (by omega)
      have e4 := eq_of_sub_sq_zero a4 b4 (by omega)
      subst e1; subst e2; subst e3; subst e4
      exact hne rfl
  have e_d1 := distSq4_on_sphere_eq q0.1 q0.2.1 q0.2.2.1 q0.2.2.2 q1.1 q1.2.1 q1.2.2.1 q1.2.2.2 R2 h_on0 h_on1
  have e_d2 := distSq4_on_sphere_eq q0.1 q0.2.1 q0.2.2.1 q0.2.2.2 q2.1 q2.2.1 q2.2.2.1 q2.2.2.2 R2 h_on0 h_on2
  have e_d3 := distSq4_on_sphere_eq q0.1 q0.2.1 q0.2.2.1 q0.2.2.2 q3.1 q3.2.1 q3.2.2.1 q3.2.2.2 R2 h_on0 h_on3
  have e_d4 := distSq4_on_sphere_eq q0.1 q0.2.1 q0.2.2.1 q0.2.2.2 q4.1 q4.2.1 q4.2.2.1 q4.2.2.2 R2 h_on0 h_on4
  have e_d5 := distSq4_on_sphere_eq q0.1 q0.2.1 q0.2.2.1 q0.2.2.2 q5.1 q5.2.1 q5.2.2.1 q5.2.2.2 R2 h_on0 h_on5
  have h_dot_sum :
      l1 * (q0.1 * q1.1 + q0.2.1 * q1.2.1 + q0.2.2.1 * q1.2.2.1 + q0.2.2.2 * q1.2.2.2) +
      l2 * (q0.1 * q2.1 + q0.2.1 * q2.2.1 + q0.2.2.1 * q2.2.2.1 + q0.2.2.2 * q2.2.2.2) +
      l3 * (q0.1 * q3.1 + q0.2.1 * q3.2.1 + q0.2.2.1 * q3.2.2.1 + q0.2.2.2 * q3.2.2.2) +
      l4 * (q0.1 * q4.1 + q0.2.1 * q4.2.1 + q0.2.2.1 * q4.2.2.1 + q0.2.2.2 * q4.2.2.2) +
      l5 * (q0.1 * q5.1 + q0.2.1 * q5.2.1 + q0.2.2.1 * q5.2.2.1 + q0.2.2.2 * q5.2.2.2) =
      (l1 + l2 + l3 + l4 + l5) * R2 := by
    have mx : q0.1 * ((l1 + l2 + l3 + l4 + l5) * q0.1) =
        q0.1 * (l1 * q1.1 + l2 * q2.1 + l3 * q3.1 + l4 * q4.1 + l5 * q5.1) := by rw [hx]
    have my : q0.2.1 * ((l1 + l2 + l3 + l4 + l5) * q0.2.1) =
        q0.2.1 * (l1 * q1.2.1 + l2 * q2.2.1 + l3 * q3.2.1 + l4 * q4.2.1 + l5 * q5.2.1) := by rw [hy]
    have mz : q0.2.2.1 * ((l1 + l2 + l3 + l4 + l5) * q0.2.2.1) =
        q0.2.2.1 * (l1 * q1.2.2.1 + l2 * q2.2.2.1 + l3 * q3.2.2.1 + l4 * q4.2.2.1 + l5 * q5.2.2.1) := by rw [hz]
    have mw : q0.2.2.2 * ((l1 + l2 + l3 + l4 + l5) * q0.2.2.2) =
        q0.2.2.2 * (l1 * q1.2.2.2 + l2 * q2.2.2.2 + l3 * q3.2.2.2 + l4 * q4.2.2.2 + l5 * q5.2.2.2) := by rw [hw]
    have m0 : (l1 + l2 + l3 + l4 + l5) * (q0.1 * q0.1 + q0.2.1 * q0.2.1 + q0.2.2.1 * q0.2.2.1 + q0.2.2.2 * q0.2.2.2) =
        (l1 + l2 + l3 + l4 + l5) * R2 := by rw [h_on0]
    grind
  have h_sum_dist_zero :
      l1 * distSq q0 q1 + l2 * distSq q0 q2 + l3 * distSq q0 q3 + l4 * distSq q0 q4 + l5 * distSq q0 q5 = 0 := by
    dsimp only [distSq]
    rw [e_d1, e_d2, e_d3, e_d4, e_d5]
    grind
  have d1 := hd_pos q0 q1 h_neq1
  have d2 := hd_pos q0 q2 h_neq2
  have d3 := hd_pos q0 q3 h_neq3
  have d4 := hd_pos q0 q4 h_neq4
  have d5 := hd_pos q0 q5 h_neq5
  have t1 : 0 ≤ l1 * distSq q0 q1 := Int.mul_nonneg hl1 (Int.le_of_lt d1)
  have t2 : 0 ≤ l2 * distSq q0 q2 := Int.mul_nonneg hl2 (Int.le_of_lt d2)
  have t3 : 0 ≤ l3 * distSq q0 q3 := Int.mul_nonneg hl3 (Int.le_of_lt d3)
  have t4 : 0 ≤ l4 * distSq q0 q4 := Int.mul_nonneg hl4 (Int.le_of_lt d4)
  have t5 : 0 ≤ l5 * distSq q0 q5 := Int.mul_nonneg hl5 (Int.le_of_lt d5)
  -- 因 l1 + l2 + l3 + l4 + l5 > 0，至少有一项 l_i ≥ 1，该项 l_i * distSq q0 q_i ≥ 1 * 1 = 1 > 0！
  by_cases c1 : 0 < l1
  · have : 0 < l1 * distSq q0 q1 := Int.mul_pos c1 d1; omega
  · by_cases c2 : 0 < l2
    · have : 0 < l2 * distSq q0 q2 := Int.mul_pos c2 d2; omega
    · by_cases c3 : 0 < l3
      · have : 0 < l3 * distSq q0 q3 := Int.mul_pos c3 d3; omega
      · by_cases c4 : 0 < l4
        · have : 0 < l4 * distSq q0 q4 := Int.mul_pos c4 d4; omega
        · have c5 : 0 < l5 := by omega
          have : 0 < l5 * distSq q0 q5 := Int.mul_pos c5 d5; omega

end EpsNets3D
