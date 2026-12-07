/-
  补充有限实例与空外接球折叠健全性模块：`EpsNets3D.ExtraCertSoundness`
  在 100% 纯 Lean 4 内核规约（`by decide`，零 `native_decide`、零 `sorry`）下证明：
  1. `h9_r3_exact_5`：9 点实例 `n9r3` (N = 9, r = 3, 48 条 3-球迹) 在全体连续开球族上的精确最优横截数 τ = 5（结合普适上界 `H_9 ≤ 6` 给出 `5 ≤ H_9 ≤ 6`）；
  2. `n19r4_empty_balls_exact_tau_7F`：19 点圣杯实例 `P_{19,4}` 限制到空外接球边界迹（65 颗空外接球）时，在任意线性有序域 `F`（涵盖 ℝ）上的精确横截数从 10 严格坍缩至 `τ_empty = 7 < 10`；
  3. `n25r6_confined_lower_boundF`：25 点实例的全部样本点与下界证明树使用的 780 颗有理见证球均限制在开板条 `|x| < 10^7` 内，为任意 `t ≥ 1` 互不相交平移实现 `τ·ε ≥ 54/25` 提供零浮点几何隔离桥接。
-/
module

public import EpsNets3D.Defs
public import EpsNets3D.VerifierSoundness
public import EpsNets3D.CertData
public import EpsNets3D.MainTheorems
public import EpsNets3D.RealSpaceAndR3Universal

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

@[expose] public section

namespace EpsNets3D

attribute [local instance] Classical.propDecidable

/-! ### 1. `N = 9, r = 3` 精确最优横截数 `τ = 5` 内核认证 -/

/-- `r = 3, N = 9` 整数见证集 `n9r3_pts` 的双向精确最优横截数 `τ = 5`（确立 `H_9 ≥ 5`）。 -/
theorem h9_r3_exact_5 :
    verifyFullInstance n9r3_pts 3 5 n9r3_traceBST n9r3_bnbTree n9r3_optNet n9r3_radonCores = true := by
  decide

/-! ### 2. 空外接球边界迹校验器与 `P_{19,4}` 空球折叠定理（`τ_empty = 7 < 10`） -/

/-- 整数点 `p ∈ ℤ³`（嵌入 `F³`）恰好位于连续开球 `B : ContinuousBall3 F` 的球面边界 `∂B` 上。 -/
def ContinuousBall3.onBoundaryInt {F : Type} [Lean.Grind.Field F] [LT F]
    (B : ContinuousBall3 F) (p : IntPt3) : Prop :=
  contBallEvalF B p = 0

/-- 判定整数点 `p` 是否恰好位于缩放有理球 `b = (D, Cx, Cy, Cz, M)` 的球面边界上。 -/
def scaledBallOnBoundaryPt (b : ScaledBall3) (p : IntPt3) : Bool :=
  let (d, _, _, _, m) := b
  decide (0 < d ∧ 0 < m ∧ ballEval b p = 0)

theorem scaledToContinuousBall_onBoundary_iff {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (b : ScaledBall3) (hd : 0 < b.1) (hm : 0 < b.2.2.2.2) (p : IntPt3) :
    (scaledToContinuousBall (F := F) b hd hm).onBoundaryInt p ↔ scaledBallOnBoundaryPt b p = true := by
  rcases b with ⟨d, cx, cy, cz, m⟩
  rcases p with ⟨px, py, pz⟩
  dsimp only [scaledToContinuousBall, ContinuousBall3.onBoundaryInt, contBallEvalF,
    scaledBallOnBoundaryPt] at hd hm ⊢
  have hdF : (0 : F) < zCast d := zCast_pos_of_pos (F := F) hd
  have hd2 : (0 : F) < zCast d * zCast d := mul_pos_F hdF hdF
  let evInt : Int := ballEval (d, cx, cy, cz, m) (px, py, pz)
  have h_ident :
      ((zCast px - zCast cx / zCast d) * (zCast px - zCast cx / zCast d) +
       (zCast py - zCast cy / zCast d) * (zCast py - zCast cy / zCast d) +
       (zCast pz - zCast cz / zCast d) * (zCast pz - zCast cz / zCast d) -
       zCast m / (zCast d * zCast d)) * (zCast d * zCast d) =
      (zCast evInt : F) := by
    dsimp only [evInt, ballEval]
    unfold zCast at hdF hd2 ⊢
    grind
  constructor
  · intro h_bd
    have h_zeroF : (zCast evInt : F) = 0 := by
      rw [← h_ident, h_bd]
      grind
    have h_ev0 : evInt = 0 := Classical.byContradiction fun h_ne => by
      by_cases h_lt : evInt < 0
      · have := zCast_lt_of_lt (F := F) h_lt
        rw [zCast_zero] at this
        grind
      · have h_gt : 0 < evInt := by omega
        have := zCast_pos_of_pos (F := F) h_gt
        grind
    simp only [decide_eq_true_eq]
    exact ⟨hd, hm, h_ev0⟩
  · intro h_sc
    simp only [decide_eq_true_eq] at h_sc
    have h_ev0 : evInt = 0 := h_sc.2.2
    rw [h_ev0, zCast_zero] at h_ident
    exact Classical.byContradiction fun h_ne => by
      let lhsF : F :=
        (zCast px - zCast cx / zCast d) * (zCast px - zCast cx / zCast d) +
        (zCast py - zCast cy / zCast d) * (zCast py - zCast cy / zCast d) +
        (zCast pz - zCast cz / zCast d) * (zCast pz - zCast cz / zCast d) -
        zCast m / (zCast d * zCast d)
      have h_mul0 : lhsF * (zCast d * zCast d) = 0 := h_ident
      have h_ne' : lhsF ≠ 0 := h_ne
      by_cases h_lt : lhsF < 0
      · have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h_lt hd2
        grind
      · have h_gt : (0 : F) < lhsF := by grind
        have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h_gt hd2
        grind

/-- 校验 `(tr, b)` 为点集 `pts` 上内部全空（`B ∩ pts = ∅`）且球面边界恰切出 `tr`（`|tr| ≥ r`）的合法空球见证。 -/
def isValidEmptyBoundaryBall (pts : List IntPt3) (r : Nat) (tr : List Nat) (b : ScaledBall3) : Bool :=
  decide (r ≤ tr.length) &&
  isStrictlyIncreasing tr &&
  tr.all (fun idx =>
    match pts[idx]? with
    | some p => scaledBallOnBoundaryPt b p
    | none => false) &&
  (List.range pts.length).all (fun i =>
    match pts[i]? with
    | some p => !(scaledBallContainsPt b p) && (!(scaledBallOnBoundaryPt b p) || tr.contains i)
    | none => false)

/-- 校验单个空球边界四面体仿射内点阻碍核 `((u0, u1, u2, u3), z, (a0, a1, a2, a3))`。 -/
def checkSingleEmptyBaryCore (pts : List IntPt3) (core : EmptyBaryCoreCert) : Bool :=
  let ((u0, u1, u2, u3), z, (a0, a1, a2, a3)) := core
  let p0 := getPt3D pts u0
  let p1 := getPt3D pts u1
  let p2 := getPt3D pts u2
  let p3 := getPt3D pts u3
  let pz := getPt3D pts z
  let dSum := a0 + a1 + a2 + a3
  decide (u0 < pts.length ∧ u1 < pts.length ∧ u2 < pts.length ∧ u3 < pts.length ∧ z < pts.length) &&
  decide (0 < dSum) &&
  decide (a0 * p0.1 + a1 * p1.1 + a2 * p2.1 + a3 * p3.1 = dSum * pz.1) &&
  decide (a0 * p0.2.1 + a1 * p1.2.1 + a2 * p2.2.1 + a3 * p3.2.1 = dSum * pz.2.1) &&
  decide (a0 * p0.2.2 + a1 * p1.2.2 + a2 * p2.2.2 + a3 * p3.2.2 = dSum * pz.2.2) &&
  decide (dSum * ptNormSq pz < a0 * ptNormSq p0 + a1 * ptNormSq p1 + a2 * ptNormSq p2 + a3 * ptNormSq p3)

/-- **连续空开球边界四元组不可实现定理**：
    只要 `checkSingleEmptyBaryCore pts core = true`，则对任意线性有序域 `F`（涵盖实数域 ℝ）上
    任意满足 `B ∩ pts = ∅` 的连续开球 `B : ContinuousBall3 F`，`core` 的四个顶点绝不可能同时落在球面 `∂B` 上！ -/
theorem emptyBaryCore_blocks_any_empty_continuous_ballF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (pts : List IntPt3) (core : EmptyBaryCoreCert) (B : ContinuousBall3 F)
    (h_core : checkSingleEmptyBaryCore pts core = true)
    (h_empty : ∀ i < pts.length, ¬ B.containsInt (getPt3D pts i)) :
    let ((u0, u1, u2, u3), _, _) := core
    ¬ (B.onBoundaryInt (getPt3D pts u0) ∧ B.onBoundaryInt (getPt3D pts u1) ∧
       B.onBoundaryInt (getPt3D pts u2) ∧ B.onBoundaryInt (getPt3D pts u3)) := by
  rcases core with ⟨⟨u0, u1, u2, u3⟩, z, ⟨a0, a1, a2, a3⟩⟩
  dsimp only
  simp only [checkSingleEmptyBaryCore, Bool.and_eq_true, decide_eq_true_eq] at h_core
  obtain ⟨⟨⟨⟨⟨h_bounds, h_dpos⟩, h_x⟩, h_y⟩, h_z⟩, h_norm⟩ := h_core
  intro ⟨hb0, hb1, hb2, hb3⟩
  let p0 := getPt3D pts u0
  let p1 := getPt3D pts u1
  let p2 := getPt3D pts u2
  let p3 := getPt3D pts u3
  let pz := getPt3D pts z
  let dSum : Int := a0 + a1 + a2 + a3
  have hz_out : ¬ B.containsInt pz := h_empty z h_bounds.2.2.2.2
  have hz_nonneg : (0 : F) ≤ contBallEvalF B pz := by
    dsimp only [ContinuousBall3.containsInt, ContinuousBall3.contains, contBallEvalF] at hz_out ⊢
    grind
  have hdF_pos : (0 : F) < zCast dSum := zCast_pos_of_pos (F := F) h_dpos
  have h_lhs_nonneg : (0 : F) ≤ zCast dSum * contBallEvalF B pz :=
    mul_nonneg_F (by grind) hz_nonneg
  have h_exp_z :
      zCast dSum * contBallEvalF B pz =
        zCast (dSum * ptNormSq pz) -
        (2 * B.cx) * zCast (dSum * pz.1) -
        (2 * B.cy) * zCast (dSum * pz.2.1) -
        (2 * B.cz) * zCast (dSum * pz.2.2) +
        (B.cx * B.cx + B.cy * B.cy + B.cz * B.cz - B.rSq) * zCast dSum := by
    dsimp only [contBallEvalF, ptNormSq]
    unfold zCast; grind
  have h_exp_u :
      zCast a0 * contBallEvalF B p0 + zCast a1 * contBallEvalF B p1 +
      zCast a2 * contBallEvalF B p2 + zCast a3 * contBallEvalF B p3 =
        zCast (a0 * ptNormSq p0 + a1 * ptNormSq p1 + a2 * ptNormSq p2 + a3 * ptNormSq p3) -
        (2 * B.cx) * zCast (a0 * p0.1 + a1 * p1.1 + a2 * p2.1 + a3 * p3.1) -
        (2 * B.cy) * zCast (a0 * p0.2.1 + a1 * p1.2.1 + a2 * p2.2.1 + a3 * p3.2.1) -
        (2 * B.cz) * zCast (a0 * p0.2.2 + a1 * p1.2.2 + a2 * p2.2.2 + a3 * p3.2.2) +
        (B.cx * B.cx + B.cy * B.cy + B.cz * B.cz - B.rSq) * zCast dSum := by
    dsimp only [contBallEvalF, ptNormSq, dSum]
    unfold zCast; grind
  have h_u_zero :
      zCast a0 * contBallEvalF B p0 + zCast a1 * contBallEvalF B p1 +
      zCast a2 * contBallEvalF B p2 + zCast a3 * contBallEvalF B p3 = 0 := by
    dsimp only [ContinuousBall3.onBoundaryInt, p0, p1, p2, p3] at hb0 hb1 hb2 hb3 ⊢
    rw [hb0, hb1, hb2, hb3]
    grind
  rw [h_x, h_y, h_z] at h_exp_u
  have h_normF :
      (zCast (dSum * ptNormSq pz) : F) <
      zCast (a0 * ptNormSq p0 + a1 * ptNormSq p1 + a2 * ptNormSq p2 + a3 * ptNormSq p3) :=
    zCast_lt_of_lt (F := F) h_norm
  grind

/-- 按字典序枚举列表 `pool` 的全部 `k`-元子列表。 -/
def enumSubsets : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, u :: us => (enumSubsets k us).map (u :: ·) ++ enumSubsets (k + 1) us

theorem exists_mem_enumSubsets (k : Nat) (pool : List Nat) (T : Nat → Bool)
    (h_need : k ≤ countIn T pool) :
    ∃ sub ∈ enumSubsets k pool, ∀ u ∈ sub, T u = true := by
  induction pool generalizing k with
  | nil =>
    cases k with
    | zero => exact ⟨[], by simp [enumSubsets], fun _ hu => by cases hu⟩
    | succ k' => simp [countIn] at h_need
  | cons u us ih =>
    cases k with
    | zero => exact ⟨[], by simp [enumSubsets], fun _ hu => by cases hu⟩
    | succ k' =>
      simp only [countIn] at h_need
      cases hTu : T u
      · simp [hTu] at h_need
        obtain ⟨sub, h_mem, h_all⟩ := ih (k' + 1) h_need
        exact ⟨sub, List.mem_append_right _ h_mem, h_all⟩
      · simp [hTu] at h_need
        obtain ⟨sub, h_mem, h_all⟩ := ih k' (by omega)
        refine ⟨u :: sub, List.mem_append_left _ (List.mem_map.mpr ⟨sub, h_mem, rfl⟩), ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw_sub
        · exact hTu
        · exact h_all w hw_sub

/-- 空外接球完整双向实例校验器（下界证明树 + 补集全部 `C(n - tau, 4)` 四面体内点阻碍核线性对齐校验）。 -/
def verifyExactEmptyInstance
    (pts : List IntPt3) (r tau : Nat)
    (bst : TraceBST) (tree : HittingTree)
    (sNet : List Nat) (cores : List EmptyBaryCoreCert) : Bool :=
  let n := pts.length
  let uComp := (List.range n).filter (fun u => !sNet.contains u)
  let coreTuples := cores.map (fun ((u0, u1, u2, u3), _, _) => [u0, u1, u2, u3])
  decide (0 < tau ∧ r == 4) &&
  bst.allValid (isValidEmptyBoundaryBall pts r) &&
  checkHittingTree bst tree [] (List.range n) (tau - 1) &&
  decide (sNet.length == tau) &&
  isStrictlyIncreasing sNet &&
  sNet.all (fun v => decide (v < n)) &&
  cores.all (checkSingleEmptyBaryCore pts) &&
  decide (enumSubsets 4 uComp = coreTuples)

/-- `P_{19,4}` 限制在 65 颗空外接球上的双向精确最优横截数 `τ_empty = 7` 纯内核认证（`by decide`）。 -/
theorem n19r4_empty_certified :
    verifyExactEmptyInstance n19r4_pts 4 7
      n19r4_emptyBST n19r4_emptyBnbTree n19r4_emptyOptNet n19r4_emptyBaryCores = true := by
  decide

/-- **`P_{19,4}` 连续空球横截折叠定理（`τ_empty = 7 < 10`）**：
    对包含实数域 `ℝ` 在内的任意线性有序域 `F`：
    1. 任何大小 `≤ 6` 的子集 `S` 都漏掉某颗内部全空（`B ∩ P_{19,4} = ∅`）且球面边界恰含 `P_{19,4}` 中 4 个点的连续开球 `B : ContinuousBall3 F`；
    2. 大小恰为 `7`（`< 10`）的网 `n19r4_emptyOptNet` 命中 `F³` 中**每一颗**内部全空且球面边界含 `≥ 4` 个样本点的连续开球边界！ -/
theorem n19r4_empty_balls_exact_tau_7F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] :
    (∀ S : Nat → Bool,
      countIn S (List.range n19r4_pts.length) ≤ 6 →
      ∃ (tr : List Nat) (B : ContinuousBall3 F),
        4 ≤ tr.length ∧ isStrictlyIncreasing tr = true ∧
        (∀ i < n19r4_pts.length, ¬ B.containsInt (getPt3D n19r4_pts i)) ∧
        (∀ idx ∈ tr, idx < n19r4_pts.length ∧ B.onBoundaryInt (getPt3D n19r4_pts idx)) ∧
        (∀ u ∈ tr, S u = false) ∧
        (∀ i < n19r4_pts.length, S i = true → ¬ B.onBoundaryInt (getPt3D n19r4_pts i))) ∧
    (n19r4_emptyOptNet.length = 7 ∧ isStrictlyIncreasing n19r4_emptyOptNet = true ∧
      (∀ v ∈ n19r4_emptyOptNet, v < n19r4_pts.length) ∧
      ∀ (B : ContinuousBall3 F) (onBdBool : Nat → Bool),
        (∀ i < n19r4_pts.length, ¬ B.containsInt (getPt3D n19r4_pts i)) →
        (∀ u < n19r4_pts.length, (onBdBool u = true ↔ B.onBoundaryInt (getPt3D n19r4_pts u))) →
        4 ≤ countIn onBdBool (List.range n19r4_pts.length) →
        ∃ v ∈ n19r4_emptyOptNet, B.onBoundaryInt (getPt3D n19r4_pts v)) := by
  have h_full := n19r4_empty_certified
  simp only [verifyExactEmptyInstance, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h_full
  obtain ⟨⟨⟨⟨⟨⟨⟨_, h_bst⟩, h_tree⟩, h_len⟩, h_inc_net⟩, h_net_range⟩, h_cores_ok⟩, h_enum_eq⟩ := h_full
  constructor
  · intro S hS
    obtain ⟨tr, b, h_valid, h_miss⟩ :=
      checkHittingTree_sound n19r4_emptyBST (isValidEmptyBoundaryBall n19r4_pts 4)
        n19r4_emptyBnbTree [] (List.range n19r4_pts.length) 6
        S h_bst h_tree (fun _ hw => by cases hw) hS
    simp only [isValidEmptyBoundaryBall, Bool.and_eq_true, decide_eq_true_eq] at h_valid
    obtain ⟨⟨⟨hr_len, h_inc⟩, h_tr_all⟩, h_all_pts⟩ := h_valid
    cases tr with
    | nil => simp at hr_len
    | cons idx0 rest =>
      have h0_ok := List.all_eq_true.mp h_tr_all idx0 (List.mem_cons_self ..)
      cases h_get0 : n19r4_pts[idx0]? with
      | none => rw [h_get0] at h0_ok; cases h0_ok
      | some p0 =>
        rw [h_get0] at h0_ok
        have h_dm : 0 < b.1 ∧ 0 < b.2.2.2.2 := by
          rcases b with ⟨d, cx, cy, cz, m⟩
          simp only [scaledBallOnBoundaryPt, decide_eq_true_eq] at h0_ok
          exact ⟨h0_ok.1, h0_ok.2.1⟩
        let B := scaledToContinuousBall (F := F) b h_dm.1 h_dm.2
        have h_empty_and_only (i : Nat) (hi : i < n19r4_pts.length) :
            ¬ B.containsInt (getPt3D n19r4_pts i) ∧
            (B.onBoundaryInt (getPt3D n19r4_pts i) → i ∈ idx0 :: rest) := by
          have hp := List.all_eq_true.mp h_all_pts i (List.mem_range.mpr hi)
          cases h_gi : n19r4_pts[i]? with
          | none => rw [List.getElem?_eq_getElem hi] at h_gi; cases h_gi
          | some pi =>
            rw [h_gi] at hp
            have h_get3 : getPt3D n19r4_pts i = pi := by simp [getPt3D, h_gi]
            rw [h_get3]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
            constructor
            · intro h_in
              have h_sc := (scaledToContinuousBall_iff (F := F) b h_dm.1 h_dm.2 pi).mp h_in
              rw [hp.1] at h_sc; cases h_sc
            · intro h_bd
              have h_sc := (scaledToContinuousBall_onBoundary_iff (F := F) b h_dm.1 h_dm.2 pi).mp h_bd
              rcases Bool.or_eq_true_iff.mp hp.2 with h_nbd | h_mem
              · simp [h_sc] at h_nbd
              · exact List.contains_iff_mem.mp h_mem
        refine ⟨idx0 :: rest, B, hr_len, h_inc, fun i hi => (h_empty_and_only i hi).1, ?_, h_miss, ?_⟩
        · intro idx h_idx
          have h_i_ok := List.all_eq_true.mp h_tr_all idx h_idx
          cases h_geti : n19r4_pts[idx]? with
          | none => rw [h_geti] at h_i_ok; cases h_i_ok
          | some pi =>
            rw [h_geti] at h_i_ok
            have h_lt_len : idx < n19r4_pts.length := (List.getElem?_eq_some_iff.mp h_geti).1
            have h_get3 : getPt3D n19r4_pts idx = pi := by simp [getPt3D, h_geti]
            rw [h_get3]
            exact ⟨h_lt_len, (scaledToContinuousBall_onBoundary_iff (F := F) b h_dm.1 h_dm.2 pi).mpr h_i_ok⟩
        · intro i hi hSi h_bd
          have h_mem := (h_empty_and_only i hi).2 h_bd
          have h_false := h_miss i h_mem
          rw [h_false] at hSi; cases hSi
  · refine ⟨h_len, h_inc_net, fun v hv => of_decide_eq_true (List.all_eq_true.mp h_net_range v hv), ?_⟩
    intro B onBdBool h_empty h_iff h_heavy
    exact Classical.byContradiction fun h_no_hit => by
      have h_miss_bool : ∀ v ∈ n19r4_emptyOptNet, onBdBool v = false := by
        intro v hv
        have hv_lt : v < n19r4_pts.length := of_decide_eq_true (List.all_eq_true.mp h_net_range v hv)
        cases hB : onBdBool v
        · rfl
        · exfalso
          exact h_no_hit ⟨v, hv, (h_iff v hv_lt).mp hB⟩
      let uComp := (List.range n19r4_pts.length).filter (fun u => !n19r4_emptyOptNet.contains u)
      have h_eq_cnt : countIn onBdBool uComp = countIn onBdBool (List.range n19r4_pts.length) :=
        countIn_filter_not_in_net onBdBool n19r4_emptyOptNet (List.range n19r4_pts.length) h_miss_bool
      have h_need : 4 ≤ countIn onBdBool uComp := by omega
      obtain ⟨sub, h_sub_mem, h_sub_true⟩ := exists_mem_enumSubsets 4 uComp onBdBool h_need
      rw [h_enum_eq] at h_sub_mem
      obtain ⟨core, h_core_mem, h_sub_eq⟩ := List.mem_map.mp h_sub_mem
      have h_single_ok : checkSingleEmptyBaryCore n19r4_pts core = true :=
        List.all_eq_true.mp h_cores_ok core h_core_mem
      rcases core with ⟨⟨u0, u1, u2, u3⟩, z, ⟨a0, a1, a2, a3⟩⟩
      dsimp only at h_sub_eq
      subst h_sub_eq
      have h_bounds : u0 < n19r4_pts.length ∧ u1 < n19r4_pts.length ∧
          u2 < n19r4_pts.length ∧ u3 < n19r4_pts.length := by
        simp only [checkSingleEmptyBaryCore, Bool.and_eq_true, decide_eq_true_eq] at h_single_ok
        exact ⟨h_single_ok.1.1.1.1.1.1, h_single_ok.1.1.1.1.1.2.1,
               h_single_ok.1.1.1.1.1.2.2.1, h_single_ok.1.1.1.1.1.2.2.2.1⟩
      have hb0 : B.onBoundaryInt (getPt3D n19r4_pts u0) :=
        (h_iff u0 h_bounds.1).mp (h_sub_true u0 (by simp))
      have hb1 : B.onBoundaryInt (getPt3D n19r4_pts u1) :=
        (h_iff u1 h_bounds.2.1).mp (h_sub_true u1 (by simp))
      have hb2 : B.onBoundaryInt (getPt3D n19r4_pts u2) :=
        (h_iff u2 h_bounds.2.2.1).mp (h_sub_true u2 (by simp))
      have hb3 : B.onBoundaryInt (getPt3D n19r4_pts u3) :=
        (h_iff u3 h_bounds.2.2.2).mp (h_sub_true u3 (by simp))
      exact emptyBaryCore_blocks_any_empty_continuous_ballF n19r4_pts
        ((u0, u1, u2, u3), z, (a0, a1, a2, a3)) B h_single_ok h_empty ⟨hb0, hb1, hb2, hb3⟩

/-! ### 3. `P_{25,6}` 样本点与证明树中 780 颗见证球的 `|x| < 10^7` 开板条隔离认证 -/

/-- 判定缩放有理开球 `b = (D, Cx, Cy, Cz, M)` 在整个连续空间 `F³` 中严格包含于开板条 `-M_box < x < M_box`。 -/
def scaledBallConfinedX (b : ScaledBall3) (M_box : Int) : Bool :=
  let (d, cx, _, _, m) := b
  decide (0 < d ∧ 0 < m ∧ -d * M_box < cx ∧ cx < d * M_box ∧
    m ≤ (d * M_box - cx) * (d * M_box - cx) ∧
    m ≤ (d * M_box + cx) * (d * M_box + cx))

theorem scaledToContinuousBall_confinedX {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (b : ScaledBall3) (M_box : Int) (hd : 0 < b.1) (hm : 0 < b.2.2.2.2)
    (h_conf : scaledBallConfinedX b M_box = true)
    (q : F × F × F) (hq : (scaledToContinuousBall (F := F) b hd hm).contains q) :
    -zCast M_box < q.1 ∧ q.1 < zCast M_box := by
  rcases b with ⟨d, cx, cy, cz, m⟩
  rcases q with ⟨qx, qy, qz⟩
  simp only [scaledBallConfinedX, decide_eq_true_eq] at h_conf
  obtain ⟨_, _, h_cx_gt, h_cx_lt, h_m_le_r, h_m_le_l⟩ := h_conf
  dsimp only [scaledToContinuousBall, ContinuousBall3.contains] at hd hm hq ⊢
  have hdF : (0 : F) < zCast d := zCast_pos_of_pos (F := F) hd
  have hd2 : (0 : F) < zCast d * zCast d := mul_pos_F hdF hdF
  have hy_nn : (0 : F) ≤ (qy - zCast cy / zCast d) * (qy - zCast cy / zCast d) := sq_nonneg_F _
  have hz_nn : (0 : F) ≤ (qz - zCast cz / zCast d) * (qz - zCast cz / zCast d) := sq_nonneg_F _
  have hx_lt_div : (qx - zCast cx / zCast d) * (qx - zCast cx / zCast d) < zCast m / (zCast d * zCast d) := by
    grind
  have hx_mul := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hx_lt_div hd2
  have h_lhs_id :
      ((qx - zCast cx / zCast d) * (qx - zCast cx / zCast d)) * (zCast d * zCast d) =
      (zCast d * qx - zCast cx) * (zCast d * qx - zCast cx) := by
    unfold zCast at hdF ⊢; grind
  have h_rhs_id : (zCast m / (zCast d * zCast d)) * (zCast d * zCast d) = (zCast m : F) := by
    unfold zCast at hd2 ⊢; grind
  rw [h_lhs_id, h_rhs_id] at hx_mul
  constructor
  · exact Classical.byContradiction fun h_le => by
      have h_q_le : qx ≤ -zCast M_box := by grind
      have hB_pos : (0 : F) < zCast d * zCast M_box + zCast cx := by
        have := zCast_pos_of_pos (F := F) (a := d * M_box + cx) (by grind)
        have h_eq : (zCast (d * M_box + cx) : F) = zCast d * zCast M_box + zCast cx := by
          unfold zCast; grind
        rw [← h_eq]; exact this
      have h_diff_nn : (0 : F) ≤ zCast d * (-zCast M_box - qx) :=
        mul_nonneg_F (by grind) (by grind)
      let B_val : F := zCast d * zCast M_box + zCast cx
      let Y_val : F := zCast cx - zCast d * qx
      have h_prod_nn : (0 : F) ≤ (Y_val - B_val) * (Y_val + B_val) :=
        mul_nonneg_F (show (0 : F) ≤ Y_val - B_val by dsimp [Y_val, B_val]; grind)
          (show (0 : F) ≤ Y_val + B_val by dsimp [Y_val, B_val]; grind)
      have h_m_leF : (zCast m : F) ≤ B_val * B_val := by
        have := zCast_le_of_le (F := F) h_m_le_l
        have h_eq : (zCast ((d * M_box + cx) * (d * M_box + cx)) : F) = B_val * B_val := by
          dsimp [B_val]; unfold zCast; grind
        rw [← h_eq]; exact this
      dsimp [Y_val, B_val] at h_prod_nn h_m_leF
      grind
  · exact Classical.byContradiction fun h_ge => by
      have h_q_ge : zCast M_box ≤ qx := by grind
      have hA_pos : (0 : F) < zCast d * zCast M_box - zCast cx := by
        have := zCast_pos_of_pos (F := F) (a := d * M_box - cx) (by omega)
        have h_eq : (zCast (d * M_box - cx) : F) = zCast d * zCast M_box - zCast cx := by
          unfold zCast; grind
        rw [← h_eq]; exact this
      have h_diff_nn : (0 : F) ≤ zCast d * (qx - zCast M_box) :=
        mul_nonneg_F (by grind) (by grind)
      let A_val : F := zCast d * zCast M_box - zCast cx
      let X_val : F := zCast d * qx - zCast cx
      have h_prod_nn : (0 : F) ≤ (X_val - A_val) * (X_val + A_val) :=
        mul_nonneg_F (show (0 : F) ≤ X_val - A_val by dsimp [X_val, A_val]; grind)
          (show (0 : F) ≤ X_val + A_val by dsimp [X_val, A_val]; grind)
      have h_m_leF : (zCast m : F) ≤ A_val * A_val := by
        have := zCast_le_of_le (F := F) h_m_le_r
        have h_eq : (zCast ((d * M_box - cx) * (d * M_box - cx)) : F) = A_val * A_val := by
          dsimp [A_val]; unfold zCast; grind
        rw [← h_eq]; exact this
      dsimp [X_val, A_val] at h_prod_nn h_m_leF
      grind

/-- `P_{25,6}` 全部 25 个样本点与 `n25r6_traceBST` 中的 780 颗见证球的 `|x| < 10000000` 板条隔离纯内核认证。 -/
theorem n25r6_pts_and_balls_confined_10M :
    (n25r6_pts.all (fun p => decide (-10000000 < p.1 ∧ p.1 < 10000000)) &&
     n25r6_traceBST.allValid (fun tr b =>
       isValidHeavyBall n25r6_pts 6 tr b && scaledBallConfinedX b 10000000) &&
     checkHittingTree n25r6_traceBST n25r6_bnbTree [] (List.range n25r6_pts.length) 8) = true := by
  decide

/-- **`P_{25,6}` 带 `|x| < 10^7` 开板条几何隔离的连续球下界引理**：
    不仅 `n25r6_pts` 的全部 25 个点满足 `-10^7 < p_x < 10^7`，而且任何选点数 `≤ 8` 的子集 `S`
    都必漏掉一颗完全落入开板条 `|x| < 10^7` 内且含 `≥ 6` 个样本点的连续三维开球 `B : ContinuousBall3 F`！ -/
theorem n25r6_confined_lower_boundF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] :
    (∀ i < n25r6_pts.length, -10000000 < (getPt3D n25r6_pts i).1 ∧ (getPt3D n25r6_pts i).1 < 10000000) ∧
    (∀ S : Nat → Bool,
      countIn S (List.range n25r6_pts.length) ≤ 8 →
      ∃ (tr : List Nat) (B : ContinuousBall3 F),
        6 ≤ tr.length ∧ isStrictlyIncreasing tr = true ∧
        (∀ idx ∈ tr, idx < n25r6_pts.length ∧ B.containsInt (getPt3D n25r6_pts idx)) ∧
        (∀ u ∈ tr, S u = false) ∧
        (∀ q : F × F × F, B.contains q → -zCast 10000000 < q.1 ∧ q.1 < zCast 10000000)) := by
  have h_cert := n25r6_pts_and_balls_confined_10M
  simp only [Bool.and_eq_true] at h_cert
  obtain ⟨⟨h_pts_ok, h_bst_ok⟩, h_tree_ok⟩ := h_cert
  constructor
  · intro i hi
    cases h_gi : n25r6_pts[i]? with
    | none => rw [List.getElem?_eq_getElem hi] at h_gi; cases h_gi
    | some pi =>
      have h_mem : pi ∈ n25r6_pts := List.mem_of_getElem? h_gi
      have h_dec := List.all_eq_true.mp h_pts_ok pi h_mem
      have h_get3 : getPt3D n25r6_pts i = pi := by simp [getPt3D, h_gi]
      rw [h_get3]
      exact of_decide_eq_true h_dec
  · intro S hS
    obtain ⟨tr, b, h_valid, h_miss⟩ :=
      checkHittingTree_sound n25r6_traceBST
        (fun tr b => isValidHeavyBall n25r6_pts 6 tr b && scaledBallConfinedX b 10000000)
        n25r6_bnbTree [] (List.range n25r6_pts.length) 8
        S h_bst_ok h_tree_ok (fun _ hw => by cases hw) hS
    simp only [Bool.and_eq_true] at h_valid
    obtain ⟨h_heavy, h_conf⟩ := h_valid
    simp only [isValidHeavyBall, Bool.and_eq_true, decide_eq_true_eq] at h_heavy
    obtain ⟨⟨⟨hr_len, h_inc⟩, h_tr_all⟩, _⟩ := h_heavy
    cases tr with
    | nil => simp at hr_len
    | cons idx0 rest =>
      have h0_ok := List.all_eq_true.mp h_tr_all idx0 (List.mem_cons_self ..)
      cases h_get0 : n25r6_pts[idx0]? with
      | none => rw [h_get0] at h0_ok; cases h0_ok
      | some p0 =>
        rw [h_get0] at h0_ok
        have h_dm : 0 < b.1 ∧ 0 < b.2.2.2.2 := by
          rcases b with ⟨d, cx, cy, cz, m⟩
          simp only [scaledBallContainsPt, decide_eq_true_eq] at h0_ok
          exact ⟨h0_ok.1, h0_ok.2.1⟩
        let B := scaledToContinuousBall (F := F) b h_dm.1 h_dm.2
        refine ⟨idx0 :: rest, B, hr_len, h_inc, ?_, h_miss, fun q hq =>
          scaledToContinuousBall_confinedX (F := F) b 10000000 h_dm.1 h_dm.2 h_conf q hq⟩
        intro idx h_idx
        have h_i_ok := List.all_eq_true.mp h_tr_all idx h_idx
        cases h_geti : n25r6_pts[idx]? with
        | none => rw [h_geti] at h_i_ok; cases h_i_ok
        | some pi =>
          rw [h_geti] at h_i_ok
          have h_lt_len : idx < n25r6_pts.length := (List.getElem?_eq_some_iff.mp h_geti).1
          have h_get3 : getPt3D n25r6_pts idx = pi := by simp [getPt3D, h_geti]
          rw [h_get3]
          exact ⟨h_lt_len, (scaledToContinuousBall_iff (F := F) b h_dm.1 h_dm.2 pi).mpr h_i_ok⟩

end EpsNets3D
