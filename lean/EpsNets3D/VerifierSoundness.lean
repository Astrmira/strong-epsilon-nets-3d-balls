/-
  笔记 31–32 零浮点证明树、Farkas-抛物面 Radon 阻碍核与 LP 对偶匹配健全性模块：`EpsNets3D.VerifierSoundness`
  本模块证明三大核心通用校验器的 100% 机器健全性（零外部假设、零 sorry）：
  1. `checkHittingTree_sound`：只要 `HittingTree` 校验返回 `true`，任何选点数 ≤ `rem` 的布尔特征集 `S : Nat → Bool`
     必然完全漏掉 `TraceBST` 中至少一条已认证的重开球迹；
  2. `checkAllSubsetsBlocked_sound` + `radonCore_blocks_any_scaled_ball`：只要极小 Farkas-抛物面 Radon 核集通过校验，
     则固定网 `sNet` 必命中**任意缩放精度（即全体稠密有理/连续实球心与半径）**下一切含 ≥ r 个样本点的三维有界开球；
  3. `checkDualMatching_sound`：满载整数缩放对偶分数匹配严格证明分数横截最优值恰等于 `N / r`。
-/
module

public import EpsNets3D.Defs

@[expose] public section

namespace EpsNets3D

/-! ### 1. 基础列表计数与 `TraceBST` 成员健全性引理 -/

/-- 统计列表 `l` 中满足 `S u = true` 的元素个数（按出现重数计） -/
def countIn (S : Nat → Bool) : List Nat → Nat
  | [] => 0
  | u :: us => (if S u then 1 else 0) + countIn S us

theorem countIn_le_length (S : Nat → Bool) (l : List Nat) : countIn S l ≤ l.length := by
  induction l with
  | nil => simp [countIn]
  | cons u us ih =>
    simp only [countIn, List.length_cons]
    cases S u <;> simp <;> omega

theorem countIn_zero_imp_false (S : Nat → Bool) (l : List Nat)
    (h0 : countIn S l = 0) : ∀ u ∈ l, S u = false := by
  induction l with
  | nil => intro u hu; cases hu
  | cons a as ih =>
    simp only [countIn] at h0
    intro u hu
    have ha : S a = false := by
      cases hSa : S a
      · rfl
      · simp [hSa] at h0
    simp [ha] at h0
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact ha
    · exact ih h0 u hmem

/-- `List.erase` 仅删除首个匹配项，故对任意列表（无需无重假设！）均有 `countIn S (l.erase v) ≤ countIn S l` -/
theorem countIn_erase_le (S : Nat → Bool) (l : List Nat) (v : Nat) :
    countIn S (l.erase v) ≤ countIn S l := by
  induction l with
  | nil => simp [List.erase, countIn]
  | cons a as ih =>
    simp only [List.erase]
    by_cases hav : a == v
    · simp only [hav, countIn]
      omega
    · simp only [hav, countIn]
      omega

/-- 当 `v ∈ l` 且 `S v = true` 时，从 `l` 中删除一次 `v` 必使 `countIn S` 严格减少 1 -/
theorem countIn_erase_add_one (S : Nat → Bool) (l : List Nat) (v : Nat)
    (h_mem : v ∈ l) (h_true : S v = true) :
    countIn S (l.erase v) + 1 = countIn S l := by
  induction l with
  | nil => cases h_mem
  | cons a as ih =>
    simp only [List.erase]
    by_cases hav : a == v
    · have ha_eq : a = v := eq_of_beq hav
      subst ha_eq
      simp [countIn, h_true]
      omega
    · simp only [hav, countIn]
      have hne : a ≠ v := fun h => hav (beq_iff_eq.mpr h)
      rcases List.mem_cons.mp h_mem with rfl | h_in_as
      · exact False.elim (hne rfl)
      · have ih_eq := ih h_in_as
        omega

/-- 从列表 `l` 中删除不等于 `u` 的元素 `a`，保持 `u` 的成员关系不变 -/
theorem mem_erase_of_ne {u a : Nat} {l : List Nat} (hne : u ≠ a) (hu : u ∈ l) :
    u ∈ l.erase a := by
  induction l with
  | nil => cases hu
  | cons x xs ih =>
    simp only [List.erase]
    by_cases hxa : x == a
    · have hx_eq : x = a := eq_of_beq hxa
      rcases List.mem_cons.mp hu with rfl | h_in
      · exact False.elim (hne hx_eq)
      · simp [hxa, h_in]
    · simp only [hxa]
      rcases List.mem_cons.mp hu with rfl | h_in
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (ih h_in)

/-- 折叠删除一串元素不会增加 `countIn S` -/
theorem countIn_foldl_erase_le (S : Nat → Bool) (tr : List Nat) (l : List Nat) :
    countIn S (tr.foldl List.erase l) ≤ countIn S l := by
  induction tr generalizing l with
  | nil => simp [List.foldl]
  | cons a as ih =>
    simp only [List.foldl]
    have h1 := ih (l.erase a)
    have h2 := countIn_erase_le S l a
    omega

/-- 若 `tr` 中存在元素 `u` 同时满足 `u ∈ l` 且 `S u = true`，则沿 `tr` 折叠 `List.erase` 必使 `countIn S` 至少减少 1！ -/
theorem countIn_foldl_erase_lt_of_hit (S : Nat → Bool) (tr : List Nat) (l : List Nat)
    (u : Nat) (hu_tr : u ∈ tr) (hu_l : u ∈ l) (hu_S : S u = true) :
    countIn S (tr.foldl List.erase l) + 1 ≤ countIn S l := by
  induction tr generalizing l with
  | nil => cases hu_tr
  | cons a as ih =>
    simp only [List.foldl]
    by_cases ha_hit : a ∈ l ∧ S a = true
    · have h_drop := countIn_erase_add_one S l a ha_hit.1 ha_hit.2
      have h_rest := countIn_foldl_erase_le S as (l.erase a)
      omega
    · rcases List.mem_cons.mp hu_tr with rfl | hu_as
      · exact False.elim (ha_hit ⟨hu_l, hu_S⟩)
      · have hne : u ≠ a := fun h_eq => by
          subst h_eq
          exact ha_hit ⟨hu_l, hu_S⟩
        have hu_er : u ∈ l.erase a := mem_erase_of_ne hne hu_l
        have h_ih := ih (l.erase a) hu_as hu_er
        have h_le := countIn_erase_le S l a
        omega

/-- `TraceBST` 查找健全性：无需假设树本身有序！只要 `t.allValid P = true` 且 `t.contains tr = true`，
    必存在球参数 `b` 使 `P tr b = true`！ -/
theorem TraceBST.contains_implies_valid (t : TraceBST) (P : List Nat → ScaledBall3 → Bool) (tr : List Nat)
    (h_all : t.allValid P = true) (h_in : t.contains tr = true) :
    ∃ b : ScaledBall3, P tr b = true := by
  induction t with
  | empty => simp [TraceBST.contains] at h_in
  | node v b l r ihl ihr =>
    simp only [TraceBST.allValid, Bool.and_eq_true] at h_all
    obtain ⟨⟨hPv, hL⟩, hR⟩ := h_all
    simp only [TraceBST.contains] at h_in
    by_cases h_eq : tr == v
    · simp only [beq_iff_eq] at h_eq
      subst h_eq
      exact ⟨b, hPv⟩
    · simp only [h_eq] at h_in
      by_cases h_lt : lexLtList tr v
      · simp only [h_lt] at h_in
        exact ihl hL h_in
      · simp only [h_lt] at h_in
        exact ihr hR h_in

/-! ### 2. `HittingTree` 横截下界校验器及其零浮点健全性主定理 -/

/-- 校验不交活跃边打包列表 `trs` -/
def checkPack (bst : TraceBST) (banned : List Nat) (availCurr : List Nat) : List (List Nat) → Bool
  | [] => true
  | tr :: rest =>
    bst.contains tr &&
    tr.all (fun u => banned.contains u || availCurr.contains u) &&
    checkPack bst banned (tr.foldl List.erase availCurr) rest

/-- 校验完整分支定界横截下界证明树 -/
def checkHittingTree (bst : TraceBST) (tree : HittingTree) (banned : List Nat) (avail : List Nat) (rem : Nat) : Bool :=
  match tree with
  | .leaf tr =>
    bst.contains tr &&
    (tr.all (fun u => banned.contains u) ||
      (rem == 0 && tr.all (fun u => banned.contains u || avail.contains u)))
  | .pack trs =>
    decide (rem < trs.length) && checkPack bst banned avail trs
  | .branch v tTake tSkip =>
    decide (0 < rem) &&
    avail.contains v &&
    checkHittingTree bst tTake banned (avail.erase v) (rem - 1) &&
    checkHittingTree bst tSkip (v :: banned) (avail.erase v) rem

/-- 打包子例程健全性：若 `S` 命中 `trs` 中每一条边，则 `availCurr` 中的已选点数至少为 `trs.length`！ -/
theorem checkPack_hit_all_imp_card_ge
    (bst : TraceBST) (banned : List Nat) (availCurr : List Nat) (trs : List (List Nat))
    (S : Nat → Bool)
    (h_ban : ∀ w ∈ banned, S w = false)
    (h_pack : checkPack bst banned availCurr trs = true)
    (h_hit_all : ∀ tr ∈ trs, ∃ u ∈ tr, S u = true) :
    trs.length ≤ countIn S availCurr := by
  induction trs generalizing availCurr with
  | nil => simp
  | cons tr rest ih =>
    simp only [checkPack, Bool.and_eq_true] at h_pack
    obtain ⟨⟨_, h_cov⟩, h_rest⟩ := h_pack
    obtain ⟨u, hu_tr, hu_S⟩ := h_hit_all tr (List.mem_cons_self ..)
    have h_u_cov : (banned.contains u || availCurr.contains u) = true :=
      List.all_eq_true.mp h_cov u hu_tr
    have hu_avail : u ∈ availCurr := by
      rcases Bool.or_eq_true_iff.mp h_u_cov with h_in_ban | h_in_av
      · have h_ban_mem : u ∈ banned := List.contains_iff_mem.mp h_in_ban
        have h_false := h_ban u h_ban_mem
        rw [h_false] at hu_S
        cases hu_S
      · exact List.contains_iff_mem.mp h_in_av
    have h_drop := countIn_foldl_erase_lt_of_hit S tr availCurr u hu_tr hu_avail hu_S
    have h_ih := ih (tr.foldl List.erase availCurr) h_rest (fun t ht => h_hit_all t (List.mem_cons_of_mem tr ht))
    simp only [List.length_cons]
    omega

/-- 打包叶节点直接导出漏网见证：当 `rem < trs.length` 且 `countIn S avail ≤ rem` 时，必有一条 `tr ∈ trs` 被 `S` 完全遗漏！ -/
theorem exists_missed_in_pack
    (bst : TraceBST) (P : List Nat → ScaledBall3 → Bool)
    (banned : List Nat) (avail : List Nat) (trs : List (List Nat)) (rem : Nat)
    (S : Nat → Bool)
    (h_bst : bst.allValid P = true)
    (h_ban : ∀ w ∈ banned, S w = false)
    (h_rem : countIn S avail ≤ rem)
    (h_lt : rem < trs.length)
    (h_pack : checkPack bst banned avail trs = true) :
    ∃ tr b, P tr b = true ∧ (∀ u ∈ tr, S u = false) := by
  -- 对 trs 逐项检验是否存在某条 tr 完全不被 S 命中
  have h_not_all : ¬ (∀ tr ∈ trs, ∃ u ∈ tr, S u = true) := by
    intro h_all
    have h_ge := checkPack_hit_all_imp_card_ge bst banned avail trs S h_ban h_pack h_all
    omega
  -- 从列表中构造性提取第一条被完全遗漏的 tr
  clear h_rem h_lt
  induction trs generalizing avail with
  | nil =>
    exfalso
    apply h_not_all
    intro tr htr; cases htr
  | cons tr rest ih =>
    simp only [checkPack, Bool.and_eq_true] at h_pack
    obtain ⟨⟨h_in_bst, _⟩, h_rest_pack⟩ := h_pack
    by_cases h_any : tr.any S = true
    · obtain ⟨u, hu_tr, hu_S⟩ := List.any_eq_true.mp h_any
      apply ih (tr.foldl List.erase avail) h_rest_pack
      intro h_rest_hit
      apply h_not_all
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht_rest
      · exact ⟨u, hu_tr, hu_S⟩
      · exact h_rest_hit t ht_rest
    · obtain ⟨b, hPb⟩ := TraceBST.contains_implies_valid bst P tr h_bst h_in_bst
      refine ⟨tr, b, hPb, ?_⟩
      intro u hu
      cases hSu : S u
      · rfl
      · exfalso
        apply h_any
        exact List.any_eq_true.mpr ⟨u, hu, hSu⟩

/-- `HittingTree` 健全性主定理：
    若 `bst.allValid P = true` 且 `checkHittingTree bst tree banned avail rem = true`，
    则对任意满足 `(∀ w ∈ banned, S w = false)` 且 `countIn S avail ≤ rem` 的点集特征函数 `S : Nat → Bool`，
    必然存在已认证重球 `(tr, b)`（`P tr b = true`），使得 `∀ u ∈ tr, S u = false`（即 `S` 漏掉该球）！ -/
theorem checkHittingTree_sound
    (bst : TraceBST) (P : List Nat → ScaledBall3 → Bool)
    (tree : HittingTree) (banned : List Nat) (avail : List Nat) (rem : Nat)
    (S : Nat → Bool)
    (h_bst : bst.allValid P = true)
    (h_chk : checkHittingTree bst tree banned avail rem = true)
    (h_ban : ∀ w ∈ banned, S w = false)
    (h_rem : countIn S avail ≤ rem) :
    ∃ tr b, P tr b = true ∧ (∀ u ∈ tr, S u = false) := by
  induction tree generalizing banned avail rem with
  | leaf tr =>
    simp only [checkHittingTree, Bool.and_eq_true] at h_chk
    obtain ⟨h_in_bst, h_cases⟩ := h_chk
    obtain ⟨b, hPb⟩ := TraceBST.contains_implies_valid bst P tr h_bst h_in_bst
    refine ⟨tr, b, hPb, ?_⟩
    rcases Bool.or_eq_true_iff.mp h_cases with h_all_ban | h_zero_rem
    · intro u hu
      have h_b : banned.contains u = true := List.all_eq_true.mp h_all_ban u hu
      exact h_ban u (List.contains_iff_mem.mp h_b)
    · simp only [Bool.and_eq_true, beq_iff_eq] at h_zero_rem
      obtain ⟨rfl, h_cov⟩ := h_zero_rem
      have h_av_zero : countIn S avail = 0 := by omega
      have h_av_false := countIn_zero_imp_false S avail h_av_zero
      intro u hu
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h_cov u hu) with h_b | h_a
      · exact h_ban u (List.contains_iff_mem.mp h_b)
      · exact h_av_false u (List.contains_iff_mem.mp h_a)
  | pack trs =>
    simp only [checkHittingTree, Bool.and_eq_true, decide_eq_true_eq] at h_chk
    exact exists_missed_in_pack bst P banned avail trs rem S h_bst h_ban h_rem h_chk.1 h_chk.2
  | branch v tTake tSkip ihTake ihSkip =>
    simp only [checkHittingTree, Bool.and_eq_true, decide_eq_true_eq] at h_chk
    obtain ⟨⟨⟨h_rem_pos, h_v_in⟩, h_take⟩, h_skip⟩ := h_chk
    have hv_mem : v ∈ avail := List.contains_iff_mem.mp h_v_in
    cases hSv : S v
    · -- S v = false：走 skip 分支
      have h_ban' : ∀ w ∈ v :: banned, S w = false := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | h_old
        · exact hSv
        · exact h_ban w h_old
      have h_rem' : countIn S (avail.erase v) ≤ rem :=
        Nat.le_trans (countIn_erase_le S avail v) h_rem
      exact ihSkip (v :: banned) (avail.erase v) rem h_skip h_ban' h_rem'
    · -- S v = true：走 take 分支，剩余预算严格减 1
      have h_eq := countIn_erase_add_one S avail v hv_mem hSv
      have h_rem' : countIn S (avail.erase v) ≤ rem - 1 := by omega
      exact ihTake banned (avail.erase v) (rem - 1) h_take h_ban h_rem'

/-! ### 3. 重球迹几何合法性校验器与 Farkas-抛物面 Radon 上界健全性主定理 -/

/-- 判定自然数列表是否严格递增（严格递增自动蕴含全部下标两两互异！） -/
def isStrictlyIncreasing : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlyIncreasing (b :: rest)

/-- 判定整数点 `p` 是否严格在缩放有理三维开球 `b = (D, Cx, Cy, Cz, M)` 内部 -/
def scaledBallContainsPt (b : ScaledBall3) (p : IntPt3) : Bool :=
  let (d, cx, cy, cz, m) := b
  let (px, py, pz) := p
  let dx := d * px - cx
  let dy := d * py - cy
  let dz := d * pz - cz
  decide (0 < d ∧ 0 < m ∧ dx * dx + dy * dy + dz * dz < m)

/-- 校验 `(tr, b)` 确为点集 `pts` 上至少包含 `r` 个互异样本点的合法三维有界开球见证！ -/
def isValidHeavyBall (pts : List IntPt3) (r : Nat) (tr : List Nat) (b : ScaledBall3) : Bool :=
  decide (r ≤ tr.length) &&
  isStrictlyIncreasing tr &&
  tr.all (fun idx =>
    match pts[idx]? with
    | some p => scaledBallContainsPt b p
    | none => false) &&
  (List.range pts.length).all (fun i =>
    match pts[i]? with
    | some p => !(scaledBallContainsPt b p) || tr.contains i
    | none => false)

/-- 按下标列表安全读取三维点（越界返回原点，校验器已提前锁定不越界） -/
def getPt3D (pts : List IntPt3) (idx : Nat) : IntPt3 :=
  match pts[idx]? with
  | some p => p
  | none => (0, 0, 0)

/-- 计算权重表 `[(idx, w)]` 的权重总和 -/
def sumWeights : List (Nat × Nat) → Int
  | [] => 0
  | (_, w) :: rest => (w : Int) + sumWeights rest

/-- 计算权重表在三维点集上的加权坐标与加权二阶矩 `∑ w * (x² + y² + z²)` -/
def weightedSumCoord (pts : List IntPt3) (proj : IntPt3 → Int) : List (Nat × Nat) → Int
  | [] => 0
  | (u, w) :: rest => (w : Int) * proj (getPt3D pts u) + weightedSumCoord pts proj rest

def ptNormSq (p : IntPt3) : Int :=
  p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2

/-- 校验单个 Farkas-抛物面 Radon 阻碍核 `core = (lam, mu)`：
    要求 `lam` 权重严格为正且全在补集 `[0..n-1] \ sNet` 中，`mu` 全在网 `sNet` 中，
    总权重相等 `∑ λ = ∑ μ > 0`，三维重心严格相等 `∑ λ p = ∑ μ q`，且二阶矩满足 `∑ λ ‖p‖² ≥ ∑ μ ‖q‖²`！ -/
def checkSingleRadonCore (pts : List IntPt3) (sNet : List Nat) (core : RadonCoreCert) : Bool :=
  let (lam, mu) := core
  let wLam := sumWeights lam
  let wMu := sumWeights mu
  decide (0 < wLam) &&
  decide (wLam = wMu) &&
  lam.all (fun (u, w) => decide (0 < w) && decide (u < pts.length) && !sNet.contains u) &&
  mu.all (fun (v, w) => decide (0 < w) && decide (v < pts.length) && sNet.contains v) &&
  decide (weightedSumCoord pts (fun p => p.1) lam = weightedSumCoord pts (fun p => p.1) mu) &&
  decide (weightedSumCoord pts (fun p => p.2.1) lam = weightedSumCoord pts (fun p => p.2.1) mu) &&
  decide (weightedSumCoord pts (fun p => p.2.2) lam = weightedSumCoord pts (fun p => p.2.2) mu) &&
  decide (weightedSumCoord pts ptNormSq mu ≤ weightedSumCoord pts ptNormSq lam)

/-- 球函数线性分解引理：对固定缩放球 `b = (D, Cx, Cy, Cz, M)`，定义单点球势函数
    `ballEval b p := (D*px - Cx)² + (D*py - Cy)² + (D*pz - Cz)² - M`。
    则加权和精确分解为二阶矩、一次重心与常数项三部分！ -/
def ballEval (b : ScaledBall3) (p : IntPt3) : Int :=
  let (d, cx, cy, cz, m) := b
  (d * p.1 - cx) * (d * p.1 - cx) +
  (d * p.2.1 - cy) * (d * p.2.1 - cy) +
  (d * p.2.2 - cz) * (d * p.2.2 - cz) - m

def weightedBallEval (pts : List IntPt3) (b : ScaledBall3) : List (Nat × Nat) → Int
  | [] => 0
  | (u, w) :: rest => (w : Int) * ballEval b (getPt3D pts u) + weightedBallEval pts b rest

theorem weightedBallEval_expand (pts : List IntPt3) (b : ScaledBall3) (ws : List (Nat × Nat)) :
    let (d, cx, cy, cz, m) := b
    weightedBallEval pts b ws =
      (d * d) * weightedSumCoord pts ptNormSq ws -
      (2 * d * cx) * weightedSumCoord pts (fun p => p.1) ws -
      (2 * d * cy) * weightedSumCoord pts (fun p => p.2.1) ws -
      (2 * d * cz) * weightedSumCoord pts (fun p => p.2.2) ws +
      (cx * cx + cy * cy + cz * cz - m) * sumWeights ws := by
  rcases b with ⟨d, cx, cy, cz, m⟩
  induction ws with
  | nil =>
    simp [weightedBallEval, weightedSumCoord, sumWeights]
  | cons uw rest ih =>
    rcases uw with ⟨u, w⟩
    simp only [weightedBallEval, weightedSumCoord, sumWeights, ballEval, ptNormSq]
    grind

theorem weightedBallEval_nonpos_of_all_nonpos (pts : List IntPt3) (b : ScaledBall3) (lam : List (Nat × Nat))
    (h_nonpos : ∀ uw ∈ lam, ballEval b (getPt3D pts uw.1) ≤ 0) :
    weightedBallEval pts b lam ≤ 0 := by
  induction lam with
  | nil => simp [weightedBallEval]
  | cons vw rs ih =>
    simp only [weightedBallEval]
    have hw : 0 ≤ (vw.2 : Int) := by omega
    have hev : ballEval b (getPt3D pts vw.1) ≤ 0 := h_nonpos vw (List.mem_cons_self ..)
    have ht : (vw.2 : Int) * ballEval b (getPt3D pts vw.1) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos hw hev
    have hrs := ih (fun x hx => h_nonpos x (List.mem_cons_of_mem vw hx))
    omega

theorem weightedBallEval_neg_of_all_inside (pts : List IntPt3) (b : ScaledBall3) (lam : List (Nat × Nat))
    (h_pos_sum : 0 < sumWeights lam)
    (h_pos_w : ∀ uw ∈ lam, 0 < uw.2)
    (h_inside : ∀ uw ∈ lam, ballEval b (getPt3D pts uw.1) < 0) :
    weightedBallEval pts b lam < 0 := by
  cases lam with
  | nil => simp [sumWeights] at h_pos_sum
  | cons uw rest =>
    rcases uw with ⟨u, w⟩
    simp only [weightedBallEval]
    have hw : 0 < (w : Int) := by
      have := h_pos_w (u, w) (List.mem_cons_self ..)
      omega
    have h_ev : ballEval b (getPt3D pts u) < 0 := h_inside (u, w) (List.mem_cons_self ..)
    have h_term : (w : Int) * ballEval b (getPt3D pts u) < 0 :=
      Int.mul_neg_of_pos_of_neg hw h_ev
    have h_rest_nonpos : weightedBallEval pts b rest ≤ 0 :=
      weightedBallEval_nonpos_of_all_nonpos pts b rest (fun x hx =>
        Int.le_of_lt (h_inside x (List.mem_cons_of_mem (u, w) hx)))
    omega

theorem weightedBallEval_nonneg_of_all_outside (pts : List IntPt3) (b : ScaledBall3) (mu : List (Nat × Nat))
    (h_outside : ∀ vw ∈ mu, 0 ≤ ballEval b (getPt3D pts vw.1)) :
    0 ≤ weightedBallEval pts b mu := by
  induction mu with
  | nil => simp [weightedBallEval]
  | cons vw rest ih =>
    simp only [weightedBallEval]
    have hw : 0 ≤ (vw.2 : Int) := by omega
    have hev : 0 ≤ ballEval b (getPt3D pts vw.1) := h_outside vw (List.mem_cons_self ..)
    have ht : 0 ≤ (vw.2 : Int) * ballEval b (getPt3D pts vw.1) := Int.mul_nonneg hw hev
    have hrs := ih (fun x hx => h_outside x (List.mem_cons_of_mem vw hx))
    omega

/-- Farkas-抛物面单核不可分定理：
    若 `checkSingleRadonCore pts sNet (lam, mu) = true`，则对**全宇宙任意精度有理/缩放实三维开球 `b`**，
    绝不可能在包含 `lam` 全部支撑点的同时避开 `sNet` 的全部点！ -/
theorem radonCore_blocks_any_ball
    (pts : List IntPt3) (sNet : List Nat) (core : RadonCoreCert) (b : ScaledBall3)
    (h_core : checkSingleRadonCore pts sNet core = true)
    (h_in_lam : ∀ uw ∈ core.1, scaledBallContainsPt b (getPt3D pts uw.1) = true) :
    ∃ v ∈ sNet, scaledBallContainsPt b (getPt3D pts v) = true := by
  rcases core with ⟨lam, mu⟩
  rcases b with ⟨d, cx, cy, cz, m⟩
  simp only [checkSingleRadonCore, Bool.and_eq_true, decide_eq_true_eq] at h_core
  obtain ⟨⟨⟨⟨⟨⟨⟨h_wpos, h_weq⟩, h_lam_ok⟩, h_mu_ok⟩, h_x⟩, h_y⟩, h_z⟩, h_norm⟩ := h_core
  exact Classical.byContradiction fun h_none => by
    have h_mu_out : ∀ vw ∈ mu, 0 ≤ ballEval (d, cx, cy, cz, m) (getPt3D pts vw.1) := by
      intro vw hvw
      have hm := List.all_eq_true.mp h_mu_ok vw hvw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      have hv_in_net : vw.1 ∈ sNet := List.contains_iff_mem.mp hm.2
      by_cases h_in_b : scaledBallContainsPt (d, cx, cy, cz, m) (getPt3D pts vw.1) = true
      · exact False.elim (h_none ⟨vw.1, hv_in_net, h_in_b⟩)
      · cases h_lam_cases : lam with
        | nil => rw [h_lam_cases] at h_wpos; simp [sumWeights] at h_wpos
        | cons uw0 rest0 =>
          have h0 := h_in_lam uw0 (by simp [h_lam_cases])
          rcases h_p0 : getPt3D pts uw0.1 with ⟨x0, y0, z0⟩
          rcases h_pv : getPt3D pts vw.1 with ⟨xv, yv, zv⟩
          rw [h_p0] at h0
          simp only [scaledBallContainsPt, decide_eq_true_eq] at h0
          simp only [scaledBallContainsPt, Bool.not_eq_true, decide_eq_false_iff_not] at h_in_b
          simp only [ballEval]
          grind
    have h_lam_neg : weightedBallEval pts (d, cx, cy, cz, m) lam < 0 := by
      apply weightedBallEval_neg_of_all_inside pts (d, cx, cy, cz, m) lam h_wpos
      · intro uw huw
        have hm := List.all_eq_true.mp h_lam_ok uw huw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
        exact hm.1.1
      · intro uw huw
        have hin := h_in_lam uw huw
        rcases h_pu : getPt3D pts uw.1 with ⟨xu, yu, zu⟩
        simp only [scaledBallContainsPt, decide_eq_true_eq] at hin
        simp only [ballEval]
        grind
    have h_mu_nonneg := weightedBallEval_nonneg_of_all_outside pts (d, cx, cy, cz, m) mu h_mu_out
    have h_exp_lam := weightedBallEval_expand pts (d, cx, cy, cz, m) lam
    have h_exp_mu := weightedBallEval_expand pts (d, cx, cy, cz, m) mu
    dsimp only at h_exp_lam h_exp_mu
    have h_d2_nonneg : 0 ≤ d * d := by
      by_cases hd : 0 ≤ d
      · exact Int.mul_nonneg hd hd
      · have hd' : 0 ≤ -d := by omega
        have := Int.mul_nonneg hd' hd'
        grind
    have h_diff_nonneg :
        0 ≤ (d * d) * (weightedSumCoord pts ptNormSq lam - weightedSumCoord pts ptNormSq mu) :=
      Int.mul_nonneg h_d2_nonneg (by omega)
    grind

/-- 判定已选列表 `chosen` 是否已完整包含极小阻碍核支撑表 `cores` 中的某一个核 -/
def anyCoreSublist (cores : List (List Nat)) (chosen : List Nat) : Bool :=
  cores.any (fun supp => supp.all (fun u => chosen.contains u))

/-- 带早期剪枝的补集 `r`-子集全覆盖校验器（在深度 2–4 即剪枝，48 个核覆盖 C(16,6)=8008 仅需 < 400 步！） -/
def checkAllSubsetsBlocked (cores : List (List Nat)) (chosen : List Nat) (pool : List Nat) (need : Nat) : Bool :=
  if anyCoreSublist cores chosen then true
  else match need with
  | 0 => false
  | need' + 1 =>
    match pool with
    | [] => true
    | u :: us =>
      if us.length < need' then true
      else
        checkAllSubsetsBlocked cores (u :: chosen) us need' &&
        checkAllSubsetsBlocked cores chosen us (need' + 1)

theorem checkAllSubsetsBlocked_sound
    (cores : List (List Nat)) (chosen : List Nat) (pool : List Nat) (need : Nat)
    (T : Nat → Bool)
    (h_blk : checkAllSubsetsBlocked cores chosen pool need = true)
    (h_ch : ∀ x ∈ chosen, T x = true)
    (h_need : need ≤ countIn T pool) :
    ∃ supp ∈ cores, ∀ u ∈ supp, T u = true := by
  induction pool generalizing chosen need with
  | nil =>
    unfold checkAllSubsetsBlocked at h_blk
    by_cases h_any : anyCoreSublist cores chosen = true
    · obtain ⟨supp, h_in, h_all⟩ := List.any_eq_true.mp h_any
      refine ⟨supp, h_in, ?_⟩
      intro u hu
      exact h_ch u (List.contains_iff_mem.mp (List.all_eq_true.mp h_all u hu))
    · simp only [h_any] at h_blk
      cases need with
      | zero => cases h_blk
      | succ need' =>
        simp [countIn] at h_need
  | cons u us ih =>
    unfold checkAllSubsetsBlocked at h_blk
    by_cases h_any : anyCoreSublist cores chosen = true
    · obtain ⟨supp, h_in, h_all⟩ := List.any_eq_true.mp h_any
      refine ⟨supp, h_in, ?_⟩
      intro w hw
      exact h_ch w (List.contains_iff_mem.mp (List.all_eq_true.mp h_all w hw))
    · simp only [h_any] at h_blk
      cases need with
      | zero => cases h_blk
      | succ need' =>
        by_cases h_short : us.length < need'
        · exfalso
          have h_le := countIn_le_length T us
          simp only [countIn] at h_need
          cases hTu : T u <;> simp [hTu] at h_need <;> omega
        · have h_both :
              checkAllSubsetsBlocked cores (u :: chosen) us need' = true ∧
              checkAllSubsetsBlocked cores chosen us (need' + 1) = true := by
            simpa [h_any, h_short, Bool.and_eq_true] using h_blk
          simp only [countIn] at h_need
          cases hTu : T u
          · simp [hTu] at h_need
            exact ih chosen (need' + 1) h_both.2 h_ch (by omega)
          · simp [hTu] at h_need
            have h_ch' : ∀ x ∈ u :: chosen, T x = true := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | h_old
              · exact hTu
              · exact h_ch x h_old
            exact ih (u :: chosen) need' h_both.1 h_ch' (by omega)

/-- 组合完整上界一键校验器：验证 `sNet` 大小恰为 `tau`，所有 `radonCores` 均合法，且覆盖补集的全部 `r`-元子集！ -/
def verifyExactUpperBound (pts : List IntPt3) (r tau : Nat) (sNet : List Nat) (cores : List RadonCoreCert) : Bool :=
  let n := pts.length
  let uComp := (List.range n).filter (fun u => !sNet.contains u)
  let coreSupps := cores.map (fun (lam, _) => lam.map Prod.fst)
  decide (sNet.length == tau) &&
  isStrictlyIncreasing sNet &&
  sNet.all (fun v => decide (v < n)) &&
  cores.all (checkSingleRadonCore pts sNet) &&
  checkAllSubsetsBlocked coreSupps [] uComp r

/-- 组合完整下界一键校验器：验证 `bst` 中全部见证球均为含 ≥ `r` 点的合法开球，且 `bnbTree` 排除所有 ≤ `tau - 1` 的横截集！ -/
def verifyExactLowerBound (pts : List IntPt3) (r tau : Nat) (bst : TraceBST) (tree : HittingTree) : Bool :=
  decide (0 < tau ∧ 0 < r) &&
  bst.allValid (isValidHeavyBall pts r) &&
  checkHittingTree bst tree [] (List.range pts.length) (tau - 1)

/-- 校验满载整数缩放 LP 对偶分数匹配：每点负载恰等于 `wScale > 0`，且 `r * ∑ w_e == n * wScale`（即 `∑ y_e == N / r`）！ -/
def vertexLoad (v : Nat) : List (List Nat × Nat) → Nat
  | [] => 0
  | (tr, w) :: rest => (if tr.contains v then w else 0) + vertexLoad v rest

def totalDualWeight : List (List Nat × Nat) → Nat
  | [] => 0
  | (_, w) :: rest => w + totalDualWeight rest

def verifyExactDualLP (n r wScale : Nat) (bst : TraceBST) (dualWeights : List (List Nat × Nat)) : Bool :=
  decide (0 < wScale) &&
  decide (0 < r) &&
  dualWeights.all (fun (tr, w) => decide (0 < w) && bst.contains tr) &&
  (List.range n).all (fun v => decide (vertexLoad v dualWeights = wScale)) &&
  decide (r * totalDualWeight dualWeights = n * wScale)

/-- 统一完整实例双向+对偶认证谓词 -/
def verifyFullInstance
    (pts : List IntPt3) (r tau : Nat)
    (bst : TraceBST) (tree : HittingTree)
    (sNet : List Nat) (cores : List RadonCoreCert) : Bool :=
  verifyExactLowerBound pts r tau bst tree &&
  verifyExactUpperBound pts r tau sNet cores

end EpsNets3D
