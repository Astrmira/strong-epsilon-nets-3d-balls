/-
  本模块将六组整数证书推广到有序域上的连续开球，用平衡 Radon 分割
  证明六点排除性质，并提供三重关联不等式的算术部分。有关真实空球边界的
  几何与组合桥接见分析工程。
-/
module

public import EpsNets3D.Defs
public import EpsNets3D.VerifierSoundness

@[expose] public section

namespace EpsNets3D

attribute [local instance] Classical.propDecidable

/-! ### 1. 任意线性有序域 `F`（涵盖 ℝ 与 ℚ）的整数嵌入与序同态引理 -/

/-- 将整数 `a : Int` 嵌入任意 `Lean.Grind.Field F` -/
def zCast {F : Type} [Lean.Grind.Field F] (a : Int) : F :=
  @IntCast.intCast F Lean.Grind.Ring.intCast a

@[simp] theorem zCast_zero {F : Type} [Lean.Grind.Field F] : (zCast 0 : F) = 0 := by
  unfold zCast; grind

@[simp] theorem zCast_one {F : Type} [Lean.Grind.Field F] : (zCast 1 : F) = 1 := by
  unfold zCast; grind

theorem nat_cast_pos_F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (k : Nat) : (0 : F) < zCast ((k : Int) + 1) := by
  induction k with
  | zero =>
    unfold zCast
    grind
  | succ k ih =>
    have h_step : (zCast (((k + 1 : Nat) : Int) + 1) : F) = zCast ((k : Int) + 1) + 1 := by
      unfold zCast
      grind
    have h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind

theorem zCast_lt_of_lt {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {a b : Int} (h : a < b) : (zCast a : F) < zCast b := by
  have hk : ∃ k : Nat, b - a = (k : Int) + 1 := ⟨(b - a - 1).toNat, by omega⟩
  rcases hk with ⟨k, h_diff⟩
  have h_pos : (0 : F) < zCast ((k : Int) + 1) := nat_cast_pos_F k
  have h_eq : (zCast b : F) - zCast a = zCast ((k : Int) + 1) := by
    have : (zCast (b - a) : F) = zCast b - zCast a := by unfold zCast; grind
    rw [← h_diff, this]
  grind

theorem zCast_le_of_le {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {a b : Int} (h : a ≤ b) : (zCast a : F) ≤ zCast b := by
  by_cases h_eq : a = b
  · subst h_eq; grind
  · have h_lt : a < b := by omega
    have := zCast_lt_of_lt (F := F) h_lt
    grind

theorem zCast_pos_of_pos {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {a : Int} (h : 0 < a) : (0 : F) < zCast a := by
  have := zCast_lt_of_lt (F := F) h
  rw [zCast_zero] at this
  exact this

theorem zCast_nonneg_of_nonneg {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {a : Int} (h : 0 ≤ a) : (0 : F) ≤ zCast a := by
  have := zCast_le_of_le (F := F) h
  rw [zCast_zero] at this
  exact this

theorem mul_pos_F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {x y : F} (hx : (0 : F) < x) (hy : (0 : F) < y) : (0 : F) < x * y := by
  have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hy hx
  grind

theorem mul_nonneg_F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {x y : F} (hx : (0 : F) ≤ x) (hy : (0 : F) ≤ y) : (0 : F) ≤ x * y := by
  by_cases hx0 : x = 0
  · rw [hx0]; grind
  · by_cases hy0 : y = 0
    · rw [hy0]; grind
    · have := mul_pos_F (show (0 : F) < x by grind) (show (0 : F) < y by grind)
      grind

theorem div_pos_F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {x y : F} (hx : (0 : F) < x) (hy : (0 : F) < y) : (0 : F) < x / y := by
  have hy_ne : y ≠ 0 := by grind
  have h_cancel : (x / y) * y = x := by grind
  exact Classical.byContradiction fun h_not => by
    by_cases h0 : x / y = 0
    · rw [h0] at h_cancel; grind
    · have h_neg : x / y < 0 := by grind
      have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h_neg hy
      grind

theorem lt_of_mul_lt_mul_right_pos_F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {a b c : F} (hc : (0 : F) < c) (h : a * c < b * c) : a < b := by
  exact Classical.byContradiction fun h_not => by
    by_cases heq : a = b
    · rw [heq] at h; grind
    · have h_gt : b < a := by grind
      have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h_gt hc
      grind

theorem le_div_of_mul_le_pos_F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {a b c : F} (hc : (0 : F) < c) (h : a * c ≤ b) : a ≤ b / c := by
  have hc_ne : c ≠ 0 := by grind
  have h_cancel : (b / c) * c = b := by grind
  exact Classical.byContradiction fun h_not => by
    have h_lt : b / c < a := by grind
    have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h_lt hc
    grind

theorem sq_nonneg_F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (x : F) : (0 : F) ≤ x * x := by
  by_cases hx : (0 : F) < x
  · have := mul_pos_F hx hx; grind
  · by_cases h0 : x = 0
    · subst h0; grind
    · have h_neg : (0 : F) < -x := by grind
      have := mul_pos_F h_neg h_neg
      grind

/-! ### 2. 不可数连续实空间 F³ 中的开球与 Farkas-抛物面阻碍定理 -/

/-- 连续空间 F³ 中的有界开球（允许任意无理球心坐标与任意正实数半径平方） -/
structure ContinuousBall3 (F : Type) [Lean.Grind.Field F] [LT F] where
  cx : F
  cy : F
  cz : F
  rSq : F
  rSq_pos : (0 : F) < rSq

/-- 连续点 p ∈ F³ 位于开球内部 -/
def ContinuousBall3.contains {F : Type} [Lean.Grind.Field F] [LT F]
    (B : ContinuousBall3 F) (p : F × F × F) : Prop :=
  (p.1 - B.cx) * (p.1 - B.cx) + (p.2.1 - B.cy) * (p.2.1 - B.cy) + (p.2.2 - B.cz) * (p.2.2 - B.cz) < B.rSq

/-- 整数点 p ∈ ℤ³（嵌入 F³）位于连续开球 B 内部 -/
def ContinuousBall3.containsInt {F : Type} [Lean.Grind.Field F] [LT F]
    (B : ContinuousBall3 F) (p : IntPt3) : Prop :=
  B.contains (zCast p.1, zCast p.2.1, zCast p.2.2)

/-- 将缩放整数见证球 `(D, Cx, Cy, Cz, M)` 精确还原为 F³ 中的连续开球，且保持整数点包含关系严格等价！ -/
def scaledToContinuousBall {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (b : ScaledBall3) (hd : 0 < b.1) (hm : 0 < b.2.2.2.2) : ContinuousBall3 F :=
  let (d, cx, cy, cz, m) := b
  let dF : F := zCast d
  { cx := zCast cx / dF
    cy := zCast cy / dF
    cz := zCast cz / dF
    rSq := zCast m / (dF * dF)
    rSq_pos := by
      have hdF : (0 : F) < dF := zCast_pos_of_pos (F := F) hd
      have hmF : (0 : F) < zCast m := zCast_pos_of_pos (F := F) hm
      exact div_pos_F hmF (mul_pos_F hdF hdF) }

theorem scaledToContinuousBall_iff {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (b : ScaledBall3) (hd : 0 < b.1) (hm : 0 < b.2.2.2.2) (p : IntPt3) :
    (scaledToContinuousBall (F := F) b hd hm).containsInt p ↔ scaledBallContainsPt b p = true := by
  rcases b with ⟨d, cx, cy, cz, m⟩
  rcases p with ⟨px, py, pz⟩
  dsimp only [scaledToContinuousBall, ContinuousBall3.containsInt, ContinuousBall3.contains, scaledBallContainsPt] at hd hm ⊢
  have hdF : (0 : F) < zCast d := zCast_pos_of_pos (F := F) hd
  have hd2 : (0 : F) < zCast d * zCast d := mul_pos_F hdF hdF
  let lhsInt : Int := (d * px - cx) * (d * px - cx) + (d * py - cy) * (d * py - cy) + (d * pz - cz) * (d * pz - cz)
  have h_ident :
      ((zCast px - zCast cx / zCast d) * (zCast px - zCast cx / zCast d) +
       (zCast py - zCast cy / zCast d) * (zCast py - zCast cy / zCast d) +
       (zCast pz - zCast cz / zCast d) * (zCast pz - zCast cz / zCast d)) * (zCast d * zCast d) =
      (zCast lhsInt : F) := by
    dsimp only [lhsInt]
    unfold zCast at hdF ⊢
    grind
  have h_rhs : (zCast m / (zCast d * zCast d)) * (zCast d * zCast d) = (zCast m : F) := by
    unfold zCast at hd2 ⊢
    grind
  constructor
  · intro h_cont
    have h_mul := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h_cont hd2
    rw [h_ident, h_rhs] at h_mul
    have h_int_lt : lhsInt < m := Classical.byContradiction fun h_ge => by
      have h_leF := zCast_le_of_le (F := F) (a := m) (b := lhsInt) (by omega)
      grind
    simp only [decide_eq_true_eq]
    exact ⟨hd, hm, h_int_lt⟩
  · intro h_sc
    simp only [decide_eq_true_eq] at h_sc
    have h_ltF : (zCast lhsInt : F) < zCast m := zCast_lt_of_lt (F := F) h_sc.2.2
    rw [← h_ident, ← h_rhs] at h_ltF
    exact lt_of_mul_lt_mul_right_pos_F hd2 h_ltF

/-- 连续球势函数在 F 上的加权和及其精确线性-二阶矩分解 -/
def contBallEvalF {F : Type} [Lean.Grind.Field F] [LT F] (B : ContinuousBall3 F) (p : IntPt3) : F :=
  (zCast p.1 - B.cx) * (zCast p.1 - B.cx) +
  (zCast p.2.1 - B.cy) * (zCast p.2.1 - B.cy) +
  (zCast p.2.2 - B.cz) * (zCast p.2.2 - B.cz) - B.rSq

def weightedContBallEvalF {F : Type} [Lean.Grind.Field F] [LT F]
    (pts : List IntPt3) (B : ContinuousBall3 F) : List (Nat × Nat) → F
  | [] => 0
  | (u, w) :: rest => zCast (w : Int) * contBallEvalF B (getPt3D pts u) + weightedContBallEvalF pts B rest

theorem weightedContBallEvalF_expand {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (pts : List IntPt3) (B : ContinuousBall3 F) (ws : List (Nat × Nat)) :
    weightedContBallEvalF pts B ws =
      zCast (weightedSumCoord pts ptNormSq ws) -
      (2 * B.cx) * zCast (weightedSumCoord pts (fun p => p.1) ws) -
      (2 * B.cy) * zCast (weightedSumCoord pts (fun p => p.2.1) ws) -
      (2 * B.cz) * zCast (weightedSumCoord pts (fun p => p.2.2) ws) +
      (B.cx * B.cx + B.cy * B.cy + B.cz * B.cz - B.rSq) * zCast (sumWeights ws) := by
  induction ws with
  | nil =>
    simp [weightedContBallEvalF, weightedSumCoord, sumWeights]; grind
  | cons uw rest ih =>
    rcases uw with ⟨u, w⟩
    simp only [weightedContBallEvalF, weightedSumCoord, sumWeights, contBallEvalF, ptNormSq]
    rw [ih]
    unfold zCast
    grind

theorem weightedContBallEvalF_neg {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (pts : List IntPt3) (B : ContinuousBall3 F) (lam : List (Nat × Nat))
    (h_nonempty : lam ≠ [])
    (h_wpos : ∀ uw ∈ lam, 0 < uw.2)
    (h_in : ∀ uw ∈ lam, B.containsInt (getPt3D pts uw.1)) :
    weightedContBallEvalF pts B lam < 0 := by
  induction lam with
  | nil => exact False.elim (h_nonempty rfl)
  | cons uw rest ih =>
    rcases uw with ⟨u, w⟩
    simp only [weightedContBallEvalF]
    have hwF : (0 : F) < zCast (w : Int) := by
      have hw := h_wpos (u, w) (List.mem_cons_self ..)
      exact zCast_pos_of_pos (F := F) (by omega)
    have hev : contBallEvalF B (getPt3D pts u) < 0 := by
      have hc := h_in (u, w) (List.mem_cons_self ..)
      dsimp only [ContinuousBall3.containsInt, ContinuousBall3.contains, contBallEvalF] at hc ⊢
      grind
    have h_head_neg : zCast (w : Int) * contBallEvalF B (getPt3D pts u) < 0 := by
      have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hev hwF
      grind
    cases rest with
    | nil =>
      simp [weightedContBallEvalF]; grind
    | cons vw rs =>
      have h_tail := ih (by simp)
        (fun x hx => h_wpos x (List.mem_cons_of_mem (u, w) hx))
        (fun x hx => h_in x (List.mem_cons_of_mem (u, w) hx))
      grind

theorem weightedContBallEvalF_nonneg {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (pts : List IntPt3) (B : ContinuousBall3 F) (mu : List (Nat × Nat))
    (h_out : ∀ vw ∈ mu, ¬ B.containsInt (getPt3D pts vw.1)) :
    (0 : F) ≤ weightedContBallEvalF pts B mu := by
  induction mu with
  | nil => simp [weightedContBallEvalF]
  | cons vw rest ih =>
    rcases vw with ⟨v, w⟩
    simp only [weightedContBallEvalF]
    have h_not_in := h_out (v, w) (List.mem_cons_self ..)
    have hev : (0 : F) ≤ contBallEvalF B (getPt3D pts v) := by
      dsimp only [ContinuousBall3.containsInt, ContinuousBall3.contains, contBallEvalF] at h_not_in ⊢
      grind
    have hwF : (0 : F) ≤ zCast (w : Int) := zCast_nonneg_of_nonneg (F := F) (by omega)
    have h_term : (0 : F) ≤ zCast (w : Int) * contBallEvalF B (getPt3D pts v) :=
      mul_nonneg_F hwF hev
    have h_tail := ih (fun x hx => h_out x (List.mem_cons_of_mem (v, w) hx))
    grind

/-- **连续无理实球版 Farkas-抛物面阻碍定理**：
    只要整数阻碍核 `checkSingleRadonCore pts sNet core = true`，则对任意线性有序域 `F`（例如实数域 ℝ）中
    **任意连续球心与任意正实半径的开球 `B : ContinuousBall3 F`**，一旦 `B` 包含 `core.1` 的支撑点，就必然命中 `sNet`！ -/
theorem radonCore_blocks_any_continuous_ballF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (pts : List IntPt3) (sNet : List Nat) (core : RadonCoreCert) (B : ContinuousBall3 F)
    (h_core : checkSingleRadonCore pts sNet core = true)
    (h_in_lam : ∀ uw ∈ core.1, B.containsInt (getPt3D pts uw.1)) :
    ∃ v ∈ sNet, B.containsInt (getPt3D pts v) := by
  rcases core with ⟨lam, mu⟩
  simp only [checkSingleRadonCore, Bool.and_eq_true, decide_eq_true_eq] at h_core
  obtain ⟨⟨⟨⟨⟨⟨⟨h_wpos, h_weq⟩, h_lam_ok⟩, h_mu_ok⟩, h_x⟩, h_y⟩, h_z⟩, h_norm⟩ := h_core
  exact Classical.byContradiction fun h_none => by
    have h_nonempty : lam ≠ [] := by
      intro h_nil; rw [h_nil] at h_wpos; simp [sumWeights] at h_wpos
    have h_lam_wpos : ∀ uw ∈ lam, 0 < uw.2 := by
      intro uw huw
      have hm := List.all_eq_true.mp h_lam_ok uw huw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      exact hm.1.1
    have h_mu_out : ∀ vw ∈ mu, ¬ B.containsInt (getPt3D pts vw.1) := by
      intro vw hvw h_in
      have hm := List.all_eq_true.mp h_mu_ok vw hvw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      exact h_none ⟨vw.1, List.contains_iff_mem.mp hm.2, h_in⟩
    have h_neg := weightedContBallEvalF_neg pts B lam h_nonempty h_lam_wpos h_in_lam
    have h_nonneg := weightedContBallEvalF_nonneg pts B mu h_mu_out
    have h_exp1 := weightedContBallEvalF_expand pts B lam
    have h_exp2 := weightedContBallEvalF_expand pts B mu
    have h_normF : (zCast (weightedSumCoord pts ptNormSq mu) : F) ≤ zCast (weightedSumCoord pts ptNormSq lam) :=
      zCast_le_of_le (F := F) h_norm
    rw [h_x, h_y, h_z, h_weq] at h_exp1
    grind

/-- **不可数连续实空间 F³ 上的完整实例双向精确横截定理**：
    只要 `verifyFullInstance pts r tau bst tree sNet cores = true`（对 `n19r4`, `n28r5`, `n25r6`, `n6r3`, `n7r3`, `n8r3` 均已内核证真！），
    则在任意线性有序域 `F`（例如 ℝ）上：
    1. 任何大小 ≤ `tau - 1` 的点子集 `S` 都漏掉 `F³` 中某颗含 ≥ `r` 个互异点的连续有界开球；
    2. `sNet`（大小恰为 `tau`）命中 `F³` 中**每一颗**（含无理球心与无理半径！）至少包含 `r` 个样本点的连续有界开球！ -/
theorem continuous_real_space_exact_tau {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (pts : List IntPt3) (r tau : Nat)
    (bst : TraceBST) (tree : HittingTree)
    (sNet : List Nat) (cores : List RadonCoreCert)
    (h_full : verifyFullInstance pts r tau bst tree sNet cores = true) :
    (∀ S : Nat → Bool,
      countIn S (List.range pts.length) ≤ tau - 1 →
      ∃ (tr : List Nat) (B : ContinuousBall3 F),
        r ≤ tr.length ∧ isStrictlyIncreasing tr = true ∧
        (∀ idx ∈ tr, idx < pts.length ∧ B.containsInt (getPt3D pts idx)) ∧
        (∀ u ∈ tr, S u = false) ∧
        (∀ i < pts.length, S i = true → ¬ B.containsInt (getPt3D pts i))) ∧
    (sNet.length = tau ∧ isStrictlyIncreasing sNet = true ∧
      (∀ v ∈ sNet, v < pts.length) ∧
      ∀ (B : ContinuousBall3 F) (inBallBool : Nat → Bool),
        (∀ u < pts.length, (inBallBool u = true ↔ B.containsInt (getPt3D pts u))) →
        r ≤ countIn inBallBool (List.range pts.length) →
        ∃ v ∈ sNet, B.containsInt (getPt3D pts v)) := by
  simp only [verifyFullInstance, Bool.and_eq_true] at h_full
  obtain ⟨h_lb_ok, h_ub_ok⟩ := h_full
  constructor
  · intro S hS
    simp only [verifyExactLowerBound, Bool.and_eq_true, decide_eq_true_eq] at h_lb_ok
    obtain ⟨⟨⟨_, hr⟩, h_bst⟩, h_tree⟩ := h_lb_ok
    obtain ⟨tr, b, h_valid, h_miss⟩ :=
      checkHittingTree_sound bst (isValidHeavyBall pts r) tree [] (List.range pts.length) (tau - 1)
        S h_bst h_tree (fun _ hw => by cases hw) hS
    simp only [isValidHeavyBall, Bool.and_eq_true, decide_eq_true_eq] at h_valid
    obtain ⟨⟨⟨hr_len, h_inc⟩, h_tr_all⟩, h_only⟩ := h_valid
    have onlyMem (i : Nat) (hi : i < pts.length) (hb : scaledBallContainsPt b (getPt3D pts i) = true) : i ∈ tr := by
      have h := List.all_eq_true.mp h_only i (List.mem_range.mpr hi)
      simp [getPt3D, hi] at hb h
      simpa [hb] using h
    cases tr with
    | nil =>
      simp at hr_len; omega
    | cons idx0 rest =>
      have h0_ok := List.all_eq_true.mp h_tr_all idx0 (List.mem_cons_self ..)
      cases h_get0 : pts[idx0]? with
      | none => rw [h_get0] at h0_ok; cases h0_ok
      | some p0 =>
        rw [h_get0] at h0_ok
        have h_dm : 0 < b.1 ∧ 0 < b.2.2.2.2 := by
          rcases b with ⟨d, cx, cy, cz, m⟩
          rcases p0 with ⟨px, py, pz⟩
          simp only [scaledBallContainsPt, decide_eq_true_eq] at h0_ok
          exact ⟨h0_ok.1, h0_ok.2.1⟩
        let B := scaledToContinuousBall (F := F) b h_dm.1 h_dm.2
        refine ⟨idx0 :: rest, B, hr_len, h_inc, ?_, h_miss, ?_⟩
        case refine_2 =>
          intro i hi hs hBi
          have hm := onlyMem i hi ((scaledToContinuousBall_iff (F := F) b h_dm.1 h_dm.2 _).mp hBi)
          have := h_miss i hm
          simp_all
        intro idx h_idx
        have h_i_ok := List.all_eq_true.mp h_tr_all idx h_idx
        cases h_geti : pts[idx]? with
        | none => rw [h_geti] at h_i_ok; cases h_i_ok
        | some pi =>
          rw [h_geti] at h_i_ok
          have h_lt_len : idx < pts.length := (List.getElem?_eq_some_iff.mp h_geti).1
          have h_get3 : getPt3D pts idx = pi := by simp [getPt3D, h_geti]
          rw [h_get3]
          exact ⟨h_lt_len, (scaledToContinuousBall_iff (F := F) b h_dm.1 h_dm.2 pi).mpr h_i_ok⟩
  · simp only [verifyExactUpperBound, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h_ub_ok
    obtain ⟨⟨⟨⟨h_len, h_inc_net⟩, h_net_range⟩, h_cores_ok⟩, h_blocked⟩ := h_ub_ok
    refine ⟨h_len, h_inc_net, fun v hv => of_decide_eq_true (List.all_eq_true.mp h_net_range v hv), ?_⟩
    intro B inBallBool h_iff h_heavy
    exact Classical.byContradiction fun h_no_hit => by
      have h_miss_bool : ∀ v ∈ sNet, inBallBool v = false := by
        intro v hv
        have hv_lt : v < pts.length := of_decide_eq_true (List.all_eq_true.mp h_net_range v hv)
        cases hB : inBallBool v
        · rfl
        · exfalso
          exact h_no_hit ⟨v, hv, (h_iff v hv_lt).mp hB⟩
      let uComp := (List.range pts.length).filter (fun u => !sNet.contains u)
      have h_filter_eq : countIn inBallBool uComp = countIn inBallBool (List.range pts.length) := by
        have h_pred : ∀ (P : Nat → Bool) (l : List Nat),
            (∀ v, P v = false → inBallBool v = false) →
            countIn inBallBool (l.filter P) = countIn inBallBool l := by
          intro P l hP
          induction l with
          | nil => rfl
          | cons a as ih =>
            unfold List.filter
            cases hPa : P a
            · simp [countIn, hP a hPa, ih]
            · simp [countIn, ih]
        apply h_pred (fun u => !sNet.contains u) (List.range pts.length)
        intro v hv
        simp at hv
        exact h_miss_bool v hv
      have h_need : r ≤ countIn inBallBool uComp := by omega
      let coreSupps := cores.map (fun (lam, _) => lam.map Prod.fst)
      obtain ⟨supp, h_supp_in, h_supp_true⟩ :=
        checkAllSubsetsBlocked_sound coreSupps [] uComp r inBallBool h_blocked
          (fun _ hx => by cases hx) h_need
      obtain ⟨core, h_core_mem, h_supp_eq⟩ := List.mem_map.mp h_supp_in
      have h_single_ok : checkSingleRadonCore pts sNet core = true :=
        List.all_eq_true.mp h_cores_ok core h_core_mem
      have h_in_lam : ∀ uw ∈ core.1, B.containsInt (getPt3D pts uw.1) := by
        intro uw huw
        have hm := List.all_eq_true.mp (by
          simp only [checkSingleRadonCore, Bool.and_eq_true, decide_eq_true_eq] at h_single_ok
          exact h_single_ok.1.1.1.1.1.2) uw huw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
        have hu_in_supp : uw.1 ∈ supp := by
          rw [← h_supp_eq]
          exact List.mem_map.mpr ⟨uw, huw, rfl⟩
        exact (h_iff uw.1 hm.1.2).mp (h_supp_true uw.1 hu_in_supp)
      exact h_no_hit (radonCore_blocks_any_continuous_ballF pts sNet core B h_single_ok h_in_lam)

/-! ### 3. 通用构造性高斯消元（任意域 F 上 m < n 齐次方程组非零解定理） -/

/-- 在 `Fin n` 上对函数求和 -/
def finSum {F : Type} [Lean.Grind.Field F] : (n : Nat) → (Fin n → F) → F
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun j => f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)

theorem finSum_zero_fn {F : Type} [Lean.Grind.Field F] (n : Nat) :
    finSum n (fun _ => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]; grind

theorem finSum_add {F : Type} [Lean.Grind.Field F] (n : Nat) (f g : Fin n → F) :
    finSum n (fun j => f j + g j) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]; grind
  | succ n ih => simp only [finSum]; rw [ih]; grind

theorem finSum_sub {F : Type} [Lean.Grind.Field F] (n : Nat) (f g : Fin n → F) :
    finSum n (fun j => f j - g j) = finSum n f - finSum n g := by
  induction n with
  | zero => simp [finSum]; grind
  | succ n ih => simp only [finSum]; rw [ih]; grind

theorem finSum_mul_left {F : Type} [Lean.Grind.Field F] (n : Nat) (c : F) (f : Fin n → F) :
    finSum n (fun j => c * f j) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]; grind
  | succ n ih => simp only [finSum]; rw [ih]; grind

/-- 从 `Fin (n + 1)` 中挖掉指定主元下标 `p : Fin (n + 1)` 的保序单射嵌入 `skipFin p : Fin n → Fin (n + 1)` -/
def skipFin {n : Nat} (p : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if k.1 < p.1 then ⟨k.1, Nat.lt_trans k.2 (Nat.lt_succ_self n)⟩
  else ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩

theorem skipFin_ne {n : Nat} (p : Fin (n + 1)) (k : Fin n) : skipFin p k ≠ p := by
  unfold skipFin
  by_cases h : k.1 < p.1
  · simp [h]; intro h_eq; have := congrArg Fin.val h_eq; dsimp at this; omega
  · simp [h]; intro h_eq; have := congrArg Fin.val h_eq; dsimp at this; omega

/-- 将 `Fin (n + 1)` 上的求和拆分为主元项 `f p` 与其余 `n` 项 `finSum n (fun k => f (skipFin p k))` 之和！ -/
theorem finSum_split_at {F : Type} [Lean.Grind.Field F] :
    ∀ (n : Nat) (p : Fin (n + 1)) (f : Fin (n + 1) → F),
      finSum (n + 1) f = f p + finSum n (fun k => f (skipFin p k)) := by
  intro n
  induction n with
  | zero =>
    intro p f
    have hp0 : p = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hp0
    simp [finSum]
  | succ n ih =>
    intro p f
    by_cases hp0 : p.1 = 0
    · have hp_eq : p = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := Fin.ext hp0
      subst hp_eq
      have h_skip : ∀ k : Fin (n + 1), skipFin ⟨0, Nat.zero_lt_succ (n + 1)⟩ k = ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ := by
        intro k
        unfold skipFin
        have : ¬ (k.1 < 0) := by omega
        simp [this]
      simp only [finSum, h_skip]
    · let p' : Fin (n + 1) := ⟨p.1 - 1, by omega⟩
      have hp_val : p = ⟨p'.1 + 1, Nat.succ_lt_succ p'.2⟩ := Fin.ext (by dsimp [p']; omega)
      conv => lhs; unfold finSum
      conv => rhs; arg 2; unfold finSum
      dsimp only
      rw [ih p']
      have h_fp : f ⟨p'.1 + 1, Nat.succ_lt_succ p'.2⟩ = f p := by rw [← hp_val]
      have h_head : skipFin p ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
        unfold skipFin
        have : 0 < p.1 := by omega
        simp [this]
      have h_tail : ∀ j : Fin n,
          skipFin p ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ =
          ⟨(skipFin p' j).1 + 1, Nat.succ_lt_succ (skipFin p' j).2⟩ := by
        intro j
        unfold skipFin
        by_cases hj : j.1 + 1 < p.1
        · have hj' : j.1 < p'.1 := by dsimp [p']; omega
          simp [hj, hj']
        · have hj' : ¬ (j.1 < p'.1) := by dsimp [p']; omega
          simp [hj, hj']
      rw [h_fp, h_head]
      have h_tail_sum :
          finSum n (fun j => f ⟨(skipFin p' j).1 + 1, Nat.succ_lt_succ (skipFin p' j).2⟩) =
          finSum n (fun j => f (skipFin p ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) := by
        congr 1; funext j; rw [h_tail j]
      rw [h_tail_sum]
      grind

/-- **通用构造性齐次线性方程组非零核定理（Gaussian Elimination）**：
    在任意域 `F` 上，只要方程个数严格小于未知数个数（`m < n`），则任意 `m × n` 矩阵 `A` 必存在不全为零的解向量 `v`！ -/
theorem exists_nonzero_kernel_vec {F : Type} [Lean.Grind.Field F] :
    ∀ (m n : Nat), m < n → ∀ (A : Fin m → Fin n → F),
      ∃ v : Fin n → F, (∃ j : Fin n, v j ≠ 0) ∧ (∀ i : Fin m, finSum n (fun j => A i j * v j) = 0) := by
  intro m
  induction m with
  | zero =>
    intro n hn _
    let j0 : Fin n := ⟨0, hn⟩
    let v : Fin n → F := fun j => if j = j0 then 1 else 0
    refine ⟨v, ⟨j0, ?_⟩, fun i => Fin.elim0 i⟩
    show (if j0 = j0 then (1 : F) else 0) ≠ 0
    split
    · exact Lean.Grind.Field.zero_ne_one.symm
    · rename_i h_ne; exact False.elim (h_ne rfl)
  | succ m ih =>
    intro n hn A
    cases n with
    | zero => omega
    | succ n' =>
      have hmn' : m < n' := by omega
      by_cases h_all_zero : ∀ j : Fin (n' + 1), A ⟨0, Nat.zero_lt_succ m⟩ j = 0
      · let A_sub : Fin m → Fin n' → F := fun i k =>
          A ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ⟨k.1, Nat.lt_trans k.2 (Nat.lt_succ_self n')⟩
        obtain ⟨w, ⟨k0, hk0⟩, hw_ker⟩ := ih n' hmn' A_sub
        let p_last : Fin (n' + 1) := ⟨n', Nat.lt_succ_self n'⟩
        let v : Fin (n' + 1) → F := fun j =>
          if hlt : j.1 < n' then w ⟨j.1, hlt⟩ else 0
        refine ⟨v, ⟨⟨k0.1, Nat.lt_trans k0.2 (Nat.lt_succ_self n')⟩, ?_⟩, ?_⟩
        · dsimp [v]; simp [k0.2, hk0]
        · intro i
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi0
            subst hi_eq
            have h_fn : (fun j : Fin (n' + 1) => A ⟨0, Nat.zero_lt_succ m⟩ j * v j) = (fun _ => 0) := by
              funext j; rw [h_all_zero j]; grind
            rw [h_fn, finSum_zero_fn]
          · let i' : Fin m := ⟨i.1 - 1, by omega⟩
            have hi_eq : i = ⟨i'.1 + 1, Nat.succ_lt_succ i'.2⟩ := Fin.ext (by dsimp [i']; omega)
            rw [hi_eq, finSum_split_at n' p_last]
            have hv_last : v p_last = 0 := by dsimp [v, p_last]; simp
            have h_skip_last : ∀ k : Fin n',
                skipFin p_last k = ⟨k.1, Nat.lt_trans k.2 (Nat.lt_succ_self n')⟩ := by
              intro k; unfold skipFin; dsimp [p_last]; simp [k.2]
            have h_eq_sum :
                finSum n' (fun k => A ⟨i'.1 + 1, Nat.succ_lt_succ i'.2⟩ (skipFin p_last k) * v (skipFin p_last k)) =
                finSum n' (fun k => A_sub i' k * w k) := by
              congr 1; funext k; rw [h_skip_last k]; dsimp [v, A_sub]; simp [k.2]
            rw [hv_last, h_eq_sum, hw_ker i']
            grind
      · have h_ex : ∃ p : Fin (n' + 1), A ⟨0, Nat.zero_lt_succ m⟩ p ≠ 0 :=
          Classical.byContradiction fun h_ne => h_all_zero (fun j => Classical.byContradiction fun hj => h_ne ⟨j, hj⟩)
        obtain ⟨p, hp_nz⟩ := h_ex
        let r0 := A ⟨0, Nat.zero_lt_succ m⟩
        let A_red : Fin m → Fin n' → F := fun i k =>
          let row := A ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
          row (skipFin p k) - (row p / r0 p) * r0 (skipFin p k)
        obtain ⟨w, ⟨k0, hk0⟩, hw_ker⟩ := ih n' hmn' A_red
        let vp : F := - (finSum n' (fun k => r0 (skipFin p k) * w k)) / r0 p
        let v : Fin (n' + 1) → F := fun j =>
          if hj_eq : j = p then vp
          else if hj_lt : j.1 < p.1 then w ⟨j.1, by omega⟩
          else w ⟨j.1 - 1, by omega⟩
        have hv_p : v p = vp := by dsimp [v]; simp
        have hv_skip : ∀ k : Fin n', v (skipFin p k) = w k := by
          intro k
          dsimp [v, skipFin]
          by_cases hk_lt : k.1 < p.1
          · have hne' : (⟨k.1, Nat.lt_trans hk_lt p.2⟩ : Fin (n' + 1)) ≠ p := by
              intro he; have := congrArg Fin.val he; dsimp at this; omega
            simp [hk_lt, hne']
          · have hne' : (⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ : Fin (n' + 1)) ≠ p := by
              intro he; have := congrArg Fin.val he; dsimp at this; omega
            have h_nlt : ¬ (k.1 + 1 < p.1) := by omega
            simp [hk_lt, hne', h_nlt]
        refine ⟨v, ⟨skipFin p k0, ?_⟩, ?_⟩
        · rw [hv_skip k0]; exact hk0
        · intro i
          rw [finSum_split_at n' p]
          have h_tail_eq :
              finSum n' (fun k => A i (skipFin p k) * v (skipFin p k)) =
              finSum n' (fun k => A i (skipFin p k) * w k) := by
            congr 1; funext k; rw [hv_skip k]
          rw [hv_p, h_tail_eq]
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi0
            subst hi_eq
            dsimp [vp, r0] at hp_nz ⊢
            grind
          · let i' : Fin m := ⟨i.1 - 1, by omega⟩
            have hi_eq : i = ⟨i'.1 + 1, Nat.succ_lt_succ i'.2⟩ := Fin.ext (by dsimp [i']; omega)
            rw [hi_eq]
            have h_red := hw_ker i'
            dsimp [A_red] at h_red
            have h_sub_expand :
                finSum n' (fun k =>
                  (A ⟨i'.1 + 1, Nat.succ_lt_succ i'.2⟩ (skipFin p k) -
                   (A ⟨i'.1 + 1, Nat.succ_lt_succ i'.2⟩ p / r0 p) * r0 (skipFin p k)) * w k) =
                finSum n' (fun k => A ⟨i'.1 + 1, Nat.succ_lt_succ i'.2⟩ (skipFin p k) * w k) -
                (A ⟨i'.1 + 1, Nat.succ_lt_succ i'.2⟩ p / r0 p) * finSum n' (fun k => r0 (skipFin p k) * w k) := by
              have h1 :
                  (fun k : Fin n' =>
                    (A ⟨i'.1 + 1, Nat.succ_lt_succ i'.2⟩ (skipFin p k) -
                     (A ⟨i'.1 + 1, Nat.succ_lt_succ i'.2⟩ p / r0 p) * r0 (skipFin p k)) * w k) =
                  (fun k : Fin n' =>
                    A ⟨i'.1 + 1, Nat.succ_lt_succ i'.2⟩ (skipFin p k) * w k -
                    (A ⟨i'.1 + 1, Nat.succ_lt_succ i'.2⟩ p / r0 p) * (r0 (skipFin p k) * w k)) := by
                funext k; grind
              rw [h1, finSum_sub, finSum_mul_left]
            rw [h_sub_expand] at h_red
            dsimp [vp, r0] at hp_nz h_red ⊢
            grind

/-! ### 4. 零分支爆炸的 4/5 元素保和排序引理与无拓扑纯代数 6 点平衡 `3 + 3` Radon 定理 -/

/-- 3 元素全序重排及求和不变性（仅 2 + 3 = 5 个线性分支） -/
theorem exists_sorted3_perm {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q : Fin 3 → F) :
    ∃ (i0 i1 i2 : Fin 3),
      i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
      q i0 ≤ q i1 ∧ q i1 ≤ q i2 ∧
      (∀ g : Fin 3 → F, g i0 + g i1 + g i2 = g 0 + g 1 + g 2) := by
  by_cases h01 : q 0 ≤ q 1
  · by_cases h20 : q 2 ≤ q 0
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h20, h01, fun g => by grind⟩
    · by_cases h21 : q 2 ≤ q 1
      · exact ⟨0, 2, 1, by decide, by decide, by decide, by grind, h21, fun g => by grind⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, by grind, fun g => by grind⟩
  · by_cases h21 : q 2 ≤ q 1
    · exact ⟨2, 1, 0, by decide, by decide, by decide, h21, by grind, fun g => by grind⟩
    · by_cases h20 : q 2 ≤ q 0
      · exact ⟨1, 2, 0, by decide, by decide, by decide, by grind, h20, fun g => by grind⟩
      · exact ⟨1, 0, 2, by decide, by decide, by decide, by grind, by grind, fun g => by grind⟩

/-- 4 元素全序重排及求和不变性（通过把第 4 个元素插入 3 元素有序元组，仅 4 个分支！） -/
theorem exists_sorted4_perm {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q : Fin 4 → F) :
    ∃ (i0 i1 i2 i3 : Fin 4),
      (i0 ≠ i1 ∧ i0 ≠ i2 ∧ i0 ≠ i3 ∧ i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3) ∧
      q i0 ≤ q i1 ∧ q i1 ≤ q i2 ∧ q i2 ≤ q i3 ∧
      (∀ g : Fin 4 → F, g i0 + g i1 + g i2 + g i3 = g 0 + g 1 + g 2 + g 3) := by
  let emb (k : Fin 3) : Fin 4 := ⟨k.1, Nat.lt_trans k.2 (by decide)⟩
  have hemb_ne : ∀ a b : Fin 3, a ≠ b → emb a ≠ emb b := by
    intro a b hne heq; apply hne; apply Fin.ext
    have := congrArg Fin.val heq; dsimp [emb] at this; exact this
  have hemb_ne3 : ∀ a : Fin 3, emb a ≠ 3 := by intro a heq; have := congrArg Fin.val heq; dsimp [emb] at this; omega
  obtain ⟨a0, a1, a2, ha01, ha02, ha12, hq01, hq12, hsum3⟩ := exists_sorted3_perm (fun k => q (emb k))
  have hs : ∀ g : Fin 4 → F, g (emb a0) + g (emb a1) + g (emb a2) = g 0 + g 1 + g 2 := fun g => hsum3 (fun k => g (emb k))
  by_cases hc0 : q 3 ≤ q (emb a0)
  · refine ⟨3, emb a0, emb a1, emb a2,
      ⟨(hemb_ne3 a0).symm, (hemb_ne3 a1).symm, (hemb_ne3 a2).symm, hemb_ne _ _ ha01, hemb_ne _ _ ha02, hemb_ne _ _ ha12⟩,
      hc0, hq01, hq12, fun g => by have := hs g; grind⟩
  · by_cases hc1 : q 3 ≤ q (emb a1)
    · refine ⟨emb a0, 3, emb a1, emb a2,
        ⟨hemb_ne3 a0, hemb_ne _ _ ha01, hemb_ne _ _ ha02, (hemb_ne3 a1).symm, (hemb_ne3 a2).symm, hemb_ne _ _ ha12⟩,
        by grind, hc1, hq12, fun g => by have := hs g; grind⟩
    · by_cases hc2 : q 3 ≤ q (emb a2)
      · refine ⟨emb a0, emb a1, 3, emb a2,
          ⟨hemb_ne _ _ ha01, hemb_ne3 a0, hemb_ne _ _ ha02, hemb_ne3 a1, hemb_ne _ _ ha12, (hemb_ne3 a2).symm⟩,
          hq01, by grind, hc2, fun g => by have := hs g; grind⟩
      · refine ⟨emb a0, emb a1, emb a2, 3,
          ⟨hemb_ne _ _ ha01, hemb_ne _ _ ha02, hemb_ne3 a0, hemb_ne _ _ ha12, hemb_ne3 a1, hemb_ne3 a2⟩,
          hq01, hq12, by grind, fun g => by have := hs g; grind⟩

/-- 5 元素全序重排及求和不变性（把第 5 个元素插入 4 元素有序元组，仅 5 个分支！） -/
theorem exists_sorted5_perm {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q : Fin 5 → F) :
    ∃ (s0 s1 s2 s3 s4 : Fin 5),
      (s0 ≠ s1 ∧ s0 ≠ s2 ∧ s0 ≠ s3 ∧ s0 ≠ s4 ∧ s1 ≠ s2 ∧ s1 ≠ s3 ∧ s1 ≠ s4 ∧ s2 ≠ s3 ∧ s2 ≠ s4 ∧ s3 ≠ s4) ∧
      q s0 ≤ q s1 ∧ q s1 ≤ q s2 ∧ q s2 ≤ q s3 ∧ q s3 ≤ q s4 ∧
      (∀ g : Fin 5 → F, g s0 + g s1 + g s2 + g s3 + g s4 = g 0 + g 1 + g 2 + g 3 + g 4) := by
  let emb (k : Fin 4) : Fin 5 := ⟨k.1, Nat.lt_trans k.2 (by decide)⟩
  have hemb_ne : ∀ a b : Fin 4, a ≠ b → emb a ≠ emb b := by
    intro a b hne heq; apply hne; apply Fin.ext
    have := congrArg Fin.val heq; dsimp [emb] at this; exact this
  have hemb_ne4 : ∀ a : Fin 4, emb a ≠ 4 := by intro a heq; have := congrArg Fin.val heq; dsimp [emb] at this; omega
  obtain ⟨i0, i1, i2, i3, hd4, hq01, hq12, hq23, hsum4⟩ := exists_sorted4_perm (fun k => q (emb k))
  have hs : ∀ g : Fin 5 → F, g (emb i0) + g (emb i1) + g (emb i2) + g (emb i3) = g 0 + g 1 + g 2 + g 3 :=
    fun g => hsum4 (fun k => g (emb k))
  by_cases hc0 : q 4 ≤ q (emb i0)
  · refine ⟨4, emb i0, emb i1, emb i2, emb i3,
      ⟨(hemb_ne4 i0).symm, (hemb_ne4 i1).symm, (hemb_ne4 i2).symm, (hemb_ne4 i3).symm,
       hemb_ne _ _ hd4.1, hemb_ne _ _ hd4.2.1, hemb_ne _ _ hd4.2.2.1,
       hemb_ne _ _ hd4.2.2.2.1, hemb_ne _ _ hd4.2.2.2.2.1, hemb_ne _ _ hd4.2.2.2.2.2⟩,
      hc0, hq01, hq12, hq23, fun g => by have := hs g; grind⟩
  · by_cases hc1 : q 4 ≤ q (emb i1)
    · refine ⟨emb i0, 4, emb i1, emb i2, emb i3,
        ⟨hemb_ne4 i0, hemb_ne _ _ hd4.1, hemb_ne _ _ hd4.2.1, hemb_ne _ _ hd4.2.2.1,
         (hemb_ne4 i1).symm, (hemb_ne4 i2).symm, (hemb_ne4 i3).symm,
         hemb_ne _ _ hd4.2.2.2.1, hemb_ne _ _ hd4.2.2.2.2.1, hemb_ne _ _ hd4.2.2.2.2.2⟩,
        by grind, hc1, hq12, hq23, fun g => by have := hs g; grind⟩
    · by_cases hc2 : q 4 ≤ q (emb i2)
      · refine ⟨emb i0, emb i1, 4, emb i2, emb i3,
          ⟨hemb_ne _ _ hd4.1, hemb_ne4 i0, hemb_ne _ _ hd4.2.1, hemb_ne _ _ hd4.2.2.1,
           hemb_ne4 i1, hemb_ne _ _ hd4.2.2.2.1, hemb_ne _ _ hd4.2.2.2.2.1,
           (hemb_ne4 i2).symm, (hemb_ne4 i3).symm, hemb_ne _ _ hd4.2.2.2.2.2⟩,
          hq01, by grind, hc2, hq23, fun g => by have := hs g; grind⟩
      · by_cases hc3 : q 4 ≤ q (emb i3)
        · refine ⟨emb i0, emb i1, emb i2, 4, emb i3,
            ⟨hemb_ne _ _ hd4.1, hemb_ne _ _ hd4.2.1, hemb_ne4 i0, hemb_ne _ _ hd4.2.2.1,
             hemb_ne _ _ hd4.2.2.2.1, hemb_ne4 i1, hemb_ne _ _ hd4.2.2.2.2.1,
             hemb_ne4 i2, hemb_ne _ _ hd4.2.2.2.2.2, (hemb_ne4 i3).symm⟩,
            hq01, hq12, by grind, hc3, fun g => by have := hs g; grind⟩
        · refine ⟨emb i0, emb i1, emb i2, emb i3, 4,
            ⟨hemb_ne _ _ hd4.1, hemb_ne _ _ hd4.2.1, hemb_ne _ _ hd4.2.2.1, hemb_ne4 i0,
             hemb_ne _ _ hd4.2.2.2.1, hemb_ne _ _ hd4.2.2.2.2.1, hemb_ne4 i1,
             hemb_ne _ _ hd4.2.2.2.2.2, hemb_ne4 i2, hemb_ne4 i3⟩,
            hq01, hq12, hq23, by grind, fun g => by have := hs g; grind⟩

/-- 零 `omega` 证明项污染的干净四元组、有限下标消去引理与嵌入辅助函数 -/
def mkFin4 {α : Type} (x0 x1 x2 x3 : α) (k : Fin 4) : α :=
  if k = 0 then x0 else if k = 1 then x1 else if k = 2 then x2 else x3

theorem fin4_elim {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ k : Fin 4, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨_ + 4, h⟩ => absurd h (by omega)

theorem fin5_elim {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ k : Fin 5, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨_ + 5, h⟩ => absurd h (by omega)

/-- 4 元排序非零极值引理（指示函数法，零分支爆炸） -/
theorem sorted4_ends_neg_pos {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q : Fin 4 → F) (y0 z1 z2 y3 : Fin 4)
    (hq01 : q y0 ≤ q z1) (hq12 : q z1 ≤ q z2) (hq23 : q z2 ≤ q y3)
    (hperm : ∀ g : Fin 4 → F, g y0 + g z1 + g z2 + g y3 = g 0 + g 1 + g 2 + g 3)
    (hsum : q y0 + q z1 + q z2 + q y3 = 0)
    (k0 : Fin 4) (hk0 : q k0 ≠ 0) :
    q y0 < 0 ∧ (0 : F) < q y3 := by
  have h_not_all_zero : ¬ (q y0 = 0 ∧ q z1 = 0 ∧ q z2 = 0 ∧ q y3 = 0) := by
    rintro ⟨e0, e1, e2, e3⟩
    have hi := hperm (fun k => if k = k0 then (1 : F) else 0)
    have ne0 : y0 ≠ k0 := fun h => hk0 (by rw [← h, e0])
    have ne1 : z1 ≠ k0 := fun h => hk0 (by rw [← h, e1])
    have ne2 : z2 ≠ k0 := fun h => hk0 (by rw [← h, e2])
    have ne3 : y3 ≠ k0 := fun h => hk0 (by rw [← h, e3])
    simp only [ne0, ne1, ne2, ne3, ↓reduceIte] at hi
    clear hperm ne0 ne1 ne2 ne3 hk0
    revert hi k0
    apply fin4_elim <;> (intro hi; simp at hi; grind)
  exact ⟨by grind, by grind⟩

/-- 5 元排序非零极值引理（指示函数法，零分支爆炸） -/
theorem sorted5_ends_neg_pos {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q : Fin 5 → F) (s0 s1 s2 s3 s4 : Fin 5)
    (h01 : q s0 ≤ q s1) (h12 : q s1 ≤ q s2) (h23 : q s2 ≤ q s3) (h34 : q s3 ≤ q s4)
    (hperm : ∀ g : Fin 5 → F, g s0 + g s1 + g s2 + g s3 + g s4 = g 0 + g 1 + g 2 + g 3 + g 4)
    (hsum : q s0 + q s1 + q s2 + q s3 + q s4 = 0)
    (k0 : Fin 5) (hk0 : q k0 ≠ 0) :
    q s0 < 0 ∧ (0 : F) < q s4 := by
  have h_not_all_zero : ¬ (q s0 = 0 ∧ q s1 = 0 ∧ q s2 = 0 ∧ q s3 = 0 ∧ q s4 = 0) := by
    rintro ⟨e0, e1, e2, e3, e4⟩
    have hi := hperm (fun k => if k = k0 then (1 : F) else 0)
    have ne0 : s0 ≠ k0 := fun h => hk0 (by rw [← h, e0])
    have ne1 : s1 ≠ k0 := fun h => hk0 (by rw [← h, e1])
    have ne2 : s2 ≠ k0 := fun h => hk0 (by rw [← h, e2])
    have ne3 : s3 ≠ k0 := fun h => hk0 (by rw [← h, e3])
    have ne4 : s4 ≠ k0 := fun h => hk0 (by rw [← h, e4])
    simp only [ne0, ne1, ne2, ne3, ne4, ↓reduceIte] at hi
    clear hperm ne0 ne1 ne2 ne3 ne4 hk0
    revert hi k0
    apply fin5_elim <;> (intro hi; simp at hi; grind)
  exact ⟨by grind, by grind⟩

def fin5To6 (i : Fin 5) : Fin 6 := ⟨i.1, Nat.lt_trans i.2 (by decide)⟩

theorem fin5To6_inj : ∀ a b : Fin 5, fin5To6 a = fin5To6 b → a = b := by
  intro a b heq; apply Fin.ext
  have := congrArg Fin.val heq; dsimp [fin5To6] at this; exact this

theorem fin5To6_ne5 : ∀ a : Fin 5, fin5To6 a ≠ 5 := by
  intro a heq; have := congrArg Fin.val heq; dsimp [fin5To6] at this; omega

theorem bary4_from_sum5_last {F : Type} [Lean.Grind.Field F]
    (u0 u1 u2 u3 u4 x0 x1 x2 x3 x4 : F) (hu4 : u4 ≠ 0)
    (h : u0 * x0 + u1 * x1 + u2 * x2 + u3 * x3 + u4 * x4 = 0) :
    (-u0 / u4) * x0 + (-u1 / u4) * x1 + (-u2 / u4) * x2 + (-u3 / u4) * x3 = x4 := by
  grind

theorem bary4_from_sum5_first {F : Type} [Lean.Grind.Field F]
    (u0 u1 u2 u3 u4 x0 x1 x2 x3 x4 : F) (hu0 : u0 ≠ 0)
    (h : u0 * x0 + u1 * x1 + u2 * x2 + u3 * x3 + u4 * x4 = 0) :
    (u1 / (-u0)) * x1 + (u2 / (-u0)) * x2 + (u3 / (-u0)) * x3 + (u4 / (-u0)) * x4 = x0 := by
  grind

/-- 6 点平衡 `3 + 3` 分割的简写谓词 -/
def HasBalanced33Radon {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F]
    (P : Fin 6 → F × F × F) : Prop :=
  ∃ (u0 u1 u2 v0 v1 v2 : Fin 6) (w : Fin 6 → F),
    (u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧
     v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 ∧
     u0 ≠ v0 ∧ u0 ≠ v1 ∧ u0 ≠ v2 ∧
     u1 ≠ v0 ∧ u1 ≠ v1 ∧ u1 ≠ v2 ∧
     u2 ≠ v0 ∧ u2 ≠ v1 ∧ u2 ≠ v2) ∧
    (0 : F) ≤ w u0 ∧ (0 : F) ≤ w u1 ∧ (0 : F) ≤ w u2 ∧
    w v0 ≤ (0 : F) ∧ w v1 ≤ (0 : F) ∧ w v2 ≤ (0 : F) ∧
    (0 : F) < w u0 + w u1 + w u2 ∧
    w u0 + w u1 + w u2 + w v0 + w v1 + w v2 = 0 ∧
    w u0 * (P u0).1 + w u1 * (P u1).1 + w u2 * (P u2).1 +
      w v0 * (P v0).1 + w v1 * (P v1).1 + w v2 * (P v2).1 = 0 ∧
    w u0 * (P u0).2.1 + w u1 * (P u1).2.1 + w u2 * (P u2).2.1 +
      w v0 * (P v0).2.1 + w v1 * (P v1).2.1 + w v2 * (P v2).2.1 = 0 ∧
    w u0 * (P u0).2.2 + w u1 * (P u1).2.2 + w u2 * (P u2).2.2 +
      w v0 * (P v0).2.2 + w v1 * (P v1).2.2 + w v2 * (P v2).2.2 = 0

/-- **重心比值中位数消元核心引理（同时覆盖 1 正 4 负与 4 正 1 负失衡分支）**：
    若 6 点中存在四面体 4 顶点 `t : Fin 4 → Fin 6`、内部点 `p_cen : Fin 6` 与第 6 点 `p_new : Fin 6` 互不相同，
    且 `P p_cen = ∑_{k=0..3} a_k P(t_k)`（其中 `a_k > 0`，`∑ a_k = 1`），
    则利用 `{t_0, t_1, t_2, t_3, p_new}` 的 4×5 高斯消元向量与 `c_k / a_k` 的第 2 小比值消元，必存在平衡 `3 + 3` Radon 分割！ -/
theorem radon_6pts_from_1_in_4 {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (P : Fin 6 → F × F × F)
    (t : Fin 4 → Fin 6) (p_cen p_new : Fin 6)
    (ht_inj : ∀ k1 k2 : Fin 4, t k1 = t k2 → k1 = k2)
    (ht_ne_cen : ∀ k : Fin 4, t k ≠ p_cen)
    (ht_ne_new : ∀ k : Fin 4, t k ≠ p_new)
    (hcen_ne_new : p_cen ≠ p_new)
    (a : Fin 4 → F)
    (ha_pos : ∀ k : Fin 4, (0 : F) < a k)
    (ha_sum1 : a 0 + a 1 + a 2 + a 3 = 1)
    (ha_px : a 0 * (P (t 0)).1 + a 1 * (P (t 1)).1 + a 2 * (P (t 2)).1 + a 3 * (P (t 3)).1 = (P p_cen).1)
    (ha_py : a 0 * (P (t 0)).2.1 + a 1 * (P (t 1)).2.1 + a 2 * (P (t 2)).2.1 + a 3 * (P (t 3)).2.1 = (P p_cen).2.1)
    (ha_pz : a 0 * (P (t 0)).2.2 + a 1 * (P (t 1)).2.2 + a 2 * (P (t 2)).2.2 + a 3 * (P (t 3)).2.2 = (P p_cen).2.2) :
    HasBalanced33Radon P := by
  let B5 : Fin 4 → Fin 5 → F := fun r j =>
    let pt := if h : j.1 < 4 then P (t ⟨j.1, h⟩) else P p_new
    match r.1 with
    | 0 => 1
    | 1 => pt.1
    | 2 => pt.2.1
    | _ => pt.2.2
  obtain ⟨v5, ⟨jv_nz, hjv_nz⟩, hv5_ker⟩ := exists_nonzero_kernel_vec (F := F) 4 5 (by omega) B5
  have hv5_1 : v5 0 + v5 1 + v5 2 + v5 3 + v5 4 = 0 := by
    have h0 := hv5_ker ⟨0, by omega⟩; simp only [finSum, B5] at h0; grind
  have hv5_x : v5 0 * (P (t 0)).1 + v5 1 * (P (t 1)).1 + v5 2 * (P (t 2)).1 + v5 3 * (P (t 3)).1 + v5 4 * (P p_new).1 = 0 := by
    have h1 := hv5_ker ⟨1, by omega⟩; simp only [finSum, B5] at h1; grind
  have hv5_y : v5 0 * (P (t 0)).2.1 + v5 1 * (P (t 1)).2.1 + v5 2 * (P (t 2)).2.1 + v5 3 * (P (t 3)).2.1 + v5 4 * (P p_new).2.1 = 0 := by
    have h2 := hv5_ker ⟨2, by omega⟩; simp only [finSum, B5] at h2; grind
  have hv5_z : v5 0 * (P (t 0)).2.2 + v5 1 * (P (t 1)).2.2 + v5 2 * (P (t 2)).2.2 + v5 3 * (P (t 3)).2.2 + v5 4 * (P p_new).2.2 = 0 := by
    have h3 := hv5_ker ⟨3, by omega⟩; simp only [finSum, B5] at h3; grind
  by_cases hv4_zero : v5 4 = 0
  · -- 若 v5 4 = 0：v5 仅支撑在 4 个点 t 0..t 3 上，p_cen 与 p_new 均为 0 权重，必可排成 3+3！
    let q4 : Fin 4 → F := mkFin4 (v5 0) (v5 1) (v5 2) (v5 3)
    have hq0 : q4 0 = v5 0 := rfl
    have hq1 : q4 1 = v5 1 := rfl
    have hq2 : q4 2 = v5 2 := rfl
    have hq3 : q4 3 = v5 3 := rfl
    have hq_ex_nz : ∃ k0 : Fin 4, q4 k0 ≠ 0 := by
      revert hjv_nz jv_nz
      apply fin5_elim
      · exact fun h => ⟨0, h⟩
      · exact fun h => ⟨1, h⟩
      · exact fun h => ⟨2, h⟩
      · exact fun h => ⟨3, h⟩
      · exact fun h => False.elim (h hv4_zero)
    obtain ⟨k0_nz, hk0_nz⟩ := hq_ex_nz
    obtain ⟨y0, z1, z2, y3, hd4, hq01, hq12, hq23, hperm4⟩ := exists_sorted4_perm q4
    have hq_sum : q4 y0 + q4 z1 + q4 z2 + q4 y3 = 0 := by
      have := hperm4 q4; rw [hq0, hq1, hq2, hq3] at this; grind
    obtain ⟨hy0_neg, hy3_pos⟩ := sorted4_ends_neg_pos q4 y0 z1 z2 y3 hq01 hq12 hq23 hperm4 hq_sum k0_nz hk0_nz
    have h_ex_w4 : ∀ sgn : F, ∃ w : Fin 6 → F,
        (∀ k : Fin 4, w (t k) = sgn * q4 k) ∧ w p_cen = 0 ∧ w p_new = 0 := by
      intro sgn
      let fn : Fin 6 → F := fun idx =>
        if idx = t 0 then sgn * q4 0
        else if idx = t 1 then sgn * q4 1
        else if idx = t 2 then sgn * q4 2
        else if idx = t 3 then sgn * q4 3
        else 0
      refine ⟨fn, ?_, ?_, ?_⟩
      · apply fin4_elim
        · dsimp [fn]; simp
        · have h10 : t 1 ≠ t 0 := fun h => by have := ht_inj 1 0 h; nomatch this
          dsimp [fn]; simp [h10]
        · have h20 : t 2 ≠ t 0 := fun h => by have := ht_inj 2 0 h; nomatch this
          have h21 : t 2 ≠ t 1 := fun h => by have := ht_inj 2 1 h; nomatch this
          dsimp [fn]; simp [h20, h21]
        · have h30 : t 3 ≠ t 0 := fun h => by have := ht_inj 3 0 h; nomatch this
          have h31 : t 3 ≠ t 1 := fun h => by have := ht_inj 3 1 h; nomatch this
          have h32 : t 3 ≠ t 2 := fun h => by have := ht_inj 3 2 h; nomatch this
          dsimp [fn]; simp [h30, h31, h32]
      · dsimp [fn]; simp [(ht_ne_cen 0).symm, (ht_ne_cen 1).symm, (ht_ne_cen 2).symm, (ht_ne_cen 3).symm]
      · dsimp [fn]; simp [(ht_ne_new 0).symm, (ht_ne_new 1).symm, (ht_ne_new 2).symm, (ht_ne_new 3).symm]
    have hs_x := hperm4 (fun k => q4 k * (P (t k)).1)
    have hs_y := hperm4 (fun k => q4 k * (P (t k)).2.1)
    have hs_z := hperm4 (fun k => q4 k * (P (t k)).2.2)
    rw [hq0, hq1, hq2, hq3] at hs_x hs_y hs_z
    by_cases h_z1 : (0 : F) ≤ q4 z1
    · obtain ⟨w1, hw_t, hw_cen, hw_new⟩ := h_ex_w4 1
      refine ⟨t z1, t z2, t y3, t y0, p_cen, p_new, w1, ?_⟩
      simp only [hw_t, hw_cen, hw_new]
      have hd_goal :
          t z1 ≠ t z2 ∧ t z1 ≠ t y3 ∧ t z2 ≠ t y3 ∧
          t y0 ≠ p_cen ∧ t y0 ≠ p_new ∧ p_cen ≠ p_new ∧
          t z1 ≠ t y0 ∧ t z1 ≠ p_cen ∧ t z1 ≠ p_new ∧
          t z2 ≠ t y0 ∧ t z2 ≠ p_cen ∧ t z2 ≠ p_new ∧
          t y3 ≠ t y0 ∧ t y3 ≠ p_cen ∧ t y3 ≠ p_new :=
        ⟨fun h => hd4.2.2.2.1 (ht_inj _ _ h), fun h => hd4.2.2.2.2.1 (ht_inj _ _ h), fun h => hd4.2.2.2.2.2 (ht_inj _ _ h),
         ht_ne_cen y0, ht_ne_new y0, hcen_ne_new,
         fun h => hd4.1.symm (ht_inj _ _ h), ht_ne_cen z1, ht_ne_new z1,
         fun h => hd4.2.1.symm (ht_inj _ _ h), ht_ne_cen z2, ht_ne_new z2,
         fun h => hd4.2.2.1.symm (ht_inj _ _ h), ht_ne_cen y3, ht_ne_new y3⟩
      clear ht_inj ht_ne_cen ht_ne_new hperm4 h_ex_w4 hw_t hv5_ker
      exact ⟨hd_goal, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
    · by_cases h_z2 : (0 : F) ≤ q4 z2
      · obtain ⟨w1, hw_t, hw_cen, hw_new⟩ := h_ex_w4 1
        refine ⟨t z2, t y3, p_cen, t y0, t z1, p_new, w1, ?_⟩
        simp only [hw_t, hw_cen, hw_new]
        have hd_goal :
            t z2 ≠ t y3 ∧ t z2 ≠ p_cen ∧ t y3 ≠ p_cen ∧
            t y0 ≠ t z1 ∧ t y0 ≠ p_new ∧ t z1 ≠ p_new ∧
            t z2 ≠ t y0 ∧ t z2 ≠ t z1 ∧ t z2 ≠ p_new ∧
            t y3 ≠ t y0 ∧ t y3 ≠ t z1 ∧ t y3 ≠ p_new ∧
            p_cen ≠ t y0 ∧ p_cen ≠ t z1 ∧ p_cen ≠ p_new :=
          ⟨fun h => hd4.2.2.2.2.2 (ht_inj _ _ h), ht_ne_cen z2, ht_ne_cen y3,
           fun h => hd4.1 (ht_inj _ _ h), ht_ne_new y0, ht_ne_new z1,
           fun h => hd4.2.1.symm (ht_inj _ _ h), fun h => hd4.2.2.2.1.symm (ht_inj _ _ h), ht_ne_new z2,
           fun h => hd4.2.2.1.symm (ht_inj _ _ h), fun h => hd4.2.2.2.2.1.symm (ht_inj _ _ h), ht_ne_new y3,
           fun h => ht_ne_cen y0 h.symm, fun h => ht_ne_cen z1 h.symm, hcen_ne_new⟩
        clear ht_inj ht_ne_cen ht_ne_new hperm4 h_ex_w4 hw_t hv5_ker
        exact ⟨hd_goal, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
      · obtain ⟨wm, hw_t, hw_cen, hw_new⟩ := h_ex_w4 (-1)
        refine ⟨t y0, t z1, t z2, t y3, p_cen, p_new, wm, ?_⟩
        simp only [hw_t, hw_cen, hw_new]
        have hd_goal :
            t y0 ≠ t z1 ∧ t y0 ≠ t z2 ∧ t z1 ≠ t z2 ∧
            t y3 ≠ p_cen ∧ t y3 ≠ p_new ∧ p_cen ≠ p_new ∧
            t y0 ≠ t y3 ∧ t y0 ≠ p_cen ∧ t y0 ≠ p_new ∧
            t z1 ≠ t y3 ∧ t z1 ≠ p_cen ∧ t z1 ≠ p_new ∧
            t z2 ≠ t y3 ∧ t z2 ≠ p_cen ∧ t z2 ≠ p_new :=
          ⟨fun h => hd4.1 (ht_inj _ _ h), fun h => hd4.2.1 (ht_inj _ _ h), fun h => hd4.2.2.2.1 (ht_inj _ _ h),
           ht_ne_cen y3, ht_ne_new y3, hcen_ne_new,
           fun h => hd4.2.2.1 (ht_inj _ _ h), ht_ne_cen y0, ht_ne_new y0,
           fun h => hd4.2.2.2.2.1 (ht_inj _ _ h), ht_ne_cen z1, ht_ne_new z1,
           fun h => hd4.2.2.2.2.2 (ht_inj _ _ h), ht_ne_cen z2, ht_ne_new z2⟩
        clear ht_inj ht_ne_cen ht_ne_new hperm4 h_ex_w4 hw_t hv5_ker
        exact ⟨hd_goal, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
  · -- v5 4 ≠ 0：用存在量词隐藏 c 与 w_comb 的局部实现体，彻底消除 isDefEq 展开与 E-matching！
    have h_ex_c : ∃ c : Fin 4 → F,
        c 0 = -(v5 0) / v5 4 ∧ c 1 = -(v5 1) / v5 4 ∧ c 2 = -(v5 2) / v5 4 ∧ c 3 = -(v5 3) / v5 4 :=
      ⟨mkFin4 (-(v5 0) / v5 4) (-(v5 1) / v5 4) (-(v5 2) / v5 4) (-(v5 3) / v5 4), rfl, rfl, rfl, rfl⟩
    obtain ⟨c, hc0, hc1, hc2, hc3⟩ := h_ex_c
    have hc_sum1 : c 0 + c 1 + c 2 + c 3 = 1 := by
      clear ht_inj ht_ne_cen ht_ne_new ha_pos hv5_ker; rw [hc0, hc1, hc2, hc3]; grind
    have hc_px : c 0 * (P (t 0)).1 + c 1 * (P (t 1)).1 + c 2 * (P (t 2)).1 + c 3 * (P (t 3)).1 = (P p_new).1 := by
      clear ht_inj ht_ne_cen ht_ne_new ha_pos hv5_ker; rw [hc0, hc1, hc2, hc3]; grind
    have hc_py : c 0 * (P (t 0)).2.1 + c 1 * (P (t 1)).2.1 + c 2 * (P (t 2)).2.1 + c 3 * (P (t 3)).2.1 = (P p_new).2.1 := by
      clear ht_inj ht_ne_cen ht_ne_new ha_pos hv5_ker; rw [hc0, hc1, hc2, hc3]; grind
    have hc_pz : c 0 * (P (t 0)).2.2 + c 1 * (P (t 1)).2.2 + c 2 * (P (t 2)).2.2 + c 3 * (P (t 3)).2.2 = (P p_new).2.2 := by
      clear ht_inj ht_ne_cen ht_ne_new ha_pos hv5_ker; rw [hc0, hc1, hc2, hc3]; grind
    obtain ⟨i1, i2, i3, i4, hd4, hr12, hr23, hr34, hperm4⟩ := exists_sorted4_perm (fun k => c k / a k)
    have hr24 : c i2 / a i2 ≤ c i4 / a i4 := by
      clear ht_inj ht_ne_cen ht_ne_new ha_pos hv5_ker hperm4; grind
    have h_cross : ∀ k1 k2 : Fin 4, c k1 / a k1 ≤ c k2 / a k2 → c k1 * a k2 ≤ c k2 * a k1 := by
      intro k1 k2 hle
      have hk1 := ha_pos k1; have hk2 := ha_pos k2
      have h_prod := mul_pos_F hk1 hk2
      clear ht_inj ht_ne_cen ht_ne_new ha_pos hv5_ker hperm4
      have ha1_ne : a k1 ≠ 0 := by grind
      have ha2_ne : a k2 ≠ 0 := by grind
      have hc1_eq : (c k1 / a k1) * a k1 = c k1 := by grind
      have hc2_eq : (c k2 / a k2) * a k2 = c k2 := by grind
      by_cases heq : c k1 / a k1 = c k2 / a k2
      · have h_m : (c k1 / a k1) * (a k1 * a k2) = (c k2 / a k2) * (a k1 * a k2) := by rw [heq]
        have h_l : (c k1 / a k1) * (a k1 * a k2) = c k1 * a k2 := by
          calc (c k1 / a k1) * (a k1 * a k2) = ((c k1 / a k1) * a k1) * a k2 := by grind
               _ = c k1 * a k2 := by rw [hc1_eq]
        have h_r : (c k2 / a k2) * (a k1 * a k2) = c k2 * a k1 := by
          calc (c k2 / a k2) * (a k1 * a k2) = ((c k2 / a k2) * a k2) * a k1 := by grind
               _ = c k2 * a k1 := by rw [hc2_eq]
        rw [h_l, h_r] at h_m; grind
      · have hlt : c k1 / a k1 < c k2 / a k2 := by grind
        have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hlt h_prod
        have h_l : (c k1 / a k1) * (a k1 * a k2) = c k1 * a k2 := by
          calc (c k1 / a k1) * (a k1 * a k2) = ((c k1 / a k1) * a k1) * a k2 := by grind
               _ = c k1 * a k2 := by rw [hc1_eq]
        have h_r : (c k2 / a k2) * (a k1 * a k2) = c k2 * a k1 := by
          calc (c k2 / a k2) * (a k1 * a k2) = ((c k2 / a k2) * a k2) * a k1 := by grind
               _ = c k2 * a k1 := by rw [hc2_eq]
        rw [h_l, h_r] at hm; grind
    have h_cross12 := h_cross i1 i2 hr12
    have h_cross23 := h_cross i2 i3 hr23
    have h_cross24 := h_cross i2 i4 hr24
    have h_ex_wcomb : ∃ w : Fin 6 → F,
        w p_cen = -(c i2) ∧ w p_new = a i2 ∧ (∀ k : Fin 4, w (t k) = c i2 * a k - a i2 * c k) := by
      let fn : Fin 6 → F := fun idx =>
        if idx = p_cen then -(c i2)
        else if idx = p_new then a i2
        else if idx = t 0 then c i2 * a 0 - a i2 * c 0
        else if idx = t 1 then c i2 * a 1 - a i2 * c 1
        else if idx = t 2 then c i2 * a 2 - a i2 * c 2
        else c i2 * a 3 - a i2 * c 3
      refine ⟨fn, by dsimp [fn]; simp, by dsimp [fn]; simp [hcen_ne_new.symm], ?_⟩
      apply fin4_elim
      · dsimp [fn]; simp [ht_ne_cen 0, ht_ne_new 0]
      · have h10 : t 1 ≠ t 0 := fun h => by have := ht_inj 1 0 h; nomatch this
        dsimp [fn]; simp [ht_ne_cen 1, ht_ne_new 1, h10]
      · have h20 : t 2 ≠ t 0 := fun h => by have := ht_inj 2 0 h; nomatch this
        have h21 : t 2 ≠ t 1 := fun h => by have := ht_inj 2 1 h; nomatch this
        dsimp [fn]; simp [ht_ne_cen 2, ht_ne_new 2, h20, h21]
      · have h30 : t 3 ≠ t 0 := fun h => by have := ht_inj 3 0 h; nomatch this
        have h31 : t 3 ≠ t 1 := fun h => by have := ht_inj 3 1 h; nomatch this
        have h32 : t 3 ≠ t 2 := fun h => by have := ht_inj 3 2 h; nomatch this
        dsimp [fn]; simp [ht_ne_cen 3, ht_ne_new 3, h30, h31, h32]
    obtain ⟨w_comb, hw_cen, hw_new, hw_t⟩ := h_ex_wcomb
    have hai2 := ha_pos i2
    have hs_1 := hperm4 (fun k => c i2 * a k - a i2 * c k)
    have hs_x := hperm4 (fun k => (c i2 * a k - a i2 * c k) * (P (t k)).1)
    have hs_y := hperm4 (fun k => (c i2 * a k - a i2 * c k) * (P (t k)).2.1)
    have hs_z := hperm4 (fun k => (c i2 * a k - a i2 * c k) * (P (t k)).2.2)
    by_cases h_ci2 : (0 : F) ≤ c i2
    · refine ⟨p_new, t i1, t i2, p_cen, t i3, t i4, w_comb, ?_⟩
      simp only [hw_new, hw_cen, hw_t]
      have hd_goal :
          p_new ≠ t i1 ∧ p_new ≠ t i2 ∧ t i1 ≠ t i2 ∧
          p_cen ≠ t i3 ∧ p_cen ≠ t i4 ∧ t i3 ≠ t i4 ∧
          p_new ≠ p_cen ∧ p_new ≠ t i3 ∧ p_new ≠ t i4 ∧
          t i1 ≠ p_cen ∧ t i1 ≠ t i3 ∧ t i1 ≠ t i4 ∧
          t i2 ≠ p_cen ∧ t i2 ≠ t i3 ∧ t i2 ≠ t i4 :=
        ⟨(ht_ne_new i1).symm, (ht_ne_new i2).symm, fun h => hd4.1 (ht_inj _ _ h),
         (ht_ne_cen i3).symm, (ht_ne_cen i4).symm, fun h => hd4.2.2.2.2.2 (ht_inj _ _ h),
         hcen_ne_new.symm, (ht_ne_new i3).symm, (ht_ne_new i4).symm,
         ht_ne_cen i1, fun h => hd4.2.1 (ht_inj _ _ h), fun h => hd4.2.2.1 (ht_inj _ _ h),
         ht_ne_cen i2, fun h => hd4.2.2.2.1 (ht_inj _ _ h), fun h => hd4.2.2.2.2.1 (ht_inj _ _ h)⟩
      clear ht_inj ht_ne_cen ht_ne_new ha_pos hv5_ker hperm4 h_cross hw_t
      exact ⟨hd_goal, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
    · refine ⟨p_new, t i1, p_cen, t i2, t i3, t i4, w_comb, ?_⟩
      simp only [hw_new, hw_cen, hw_t]
      have hd_goal :
          p_new ≠ t i1 ∧ p_new ≠ p_cen ∧ t i1 ≠ p_cen ∧
          t i2 ≠ t i3 ∧ t i2 ≠ t i4 ∧ t i3 ≠ t i4 ∧
          p_new ≠ t i2 ∧ p_new ≠ t i3 ∧ p_new ≠ t i4 ∧
          t i1 ≠ t i2 ∧ t i1 ≠ t i3 ∧ t i1 ≠ t i4 ∧
          p_cen ≠ t i2 ∧ p_cen ≠ t i3 ∧ p_cen ≠ t i4 :=
        ⟨(ht_ne_new i1).symm, hcen_ne_new.symm, ht_ne_cen i1,
         fun h => hd4.2.2.2.1 (ht_inj _ _ h), fun h => hd4.2.2.2.2.1 (ht_inj _ _ h), fun h => hd4.2.2.2.2.2 (ht_inj _ _ h),
         (ht_ne_new i2).symm, (ht_ne_new i3).symm, (ht_ne_new i4).symm,
         fun h => hd4.1 (ht_inj _ _ h), fun h => hd4.2.1 (ht_inj _ _ h), fun h => hd4.2.2.1 (ht_inj _ _ h),
         (ht_ne_cen i2).symm, (ht_ne_cen i3).symm, (ht_ne_cen i4).symm⟩
      clear ht_inj ht_ne_cen ht_ne_new ha_pos hv5_ker hperm4 h_cross hw_t
      exact ⟨hd_goal, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- **纯代数无拓扑 6 点平衡 `3 + 3` 仿射 Radon 定理（对任意线性有序域 `F` 与任意含退化 6 点 `P : Fin 6 → F³` 成立！）** -/
theorem exists_balanced_3_3_radon_6pts {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (P : Fin 6 → F × F × F) :
    ∃ (u0 u1 u2 v0 v1 v2 : Fin 6) (l0 l1 l2 m0 m1 m2 : F),
      u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 ∧
      u0 ≠ v0 ∧ u0 ≠ v1 ∧ u0 ≠ v2 ∧
      u1 ≠ v0 ∧ u1 ≠ v1 ∧ u1 ≠ v2 ∧
      u2 ≠ v0 ∧ u2 ≠ v1 ∧ u2 ≠ v2 ∧
      (0 : F) ≤ l0 ∧ (0 : F) ≤ l1 ∧ (0 : F) ≤ l2 ∧
      (0 : F) ≤ m0 ∧ (0 : F) ≤ m1 ∧ (0 : F) ≤ m2 ∧
      (0 : F) < l0 + l1 + l2 ∧
      l0 + l1 + l2 = m0 + m1 + m2 ∧
      l0 * (P u0).1 + l1 * (P u1).1 + l2 * (P u2).1 = m0 * (P v0).1 + m1 * (P v1).1 + m2 * (P v2).1 ∧
      l0 * (P u0).2.1 + l1 * (P u1).2.1 + l2 * (P u2).2.1 = m0 * (P v0).2.1 + m1 * (P v1).2.1 + m2 * (P v2).2.1 ∧
      l0 * (P u0).2.2 + l1 * (P u1).2.2 + l2 * (P u2).2.2 = m0 * (P v0).2.2 + m1 * (P v1).2.2 + m2 * (P v2).2.2 := by
  suffices h_part : HasBalanced33Radon P by
    obtain ⟨u0, u1, u2, v0, v1, v2, w, hd, hu0, hu1, hu2, hv0, hv1, hv2, h_pos, hs1, hsx, hsy, hsz⟩ := h_part
    exact ⟨u0, u1, u2, v0, v1, v2, w u0, w u1, w u2, -(w v0), -(w v1), -(w v2),
      hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
      hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1,
      hd.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.1,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hu0, hu1, hu2, by grind, by grind, by grind, h_pos, by grind, by grind, by grind, by grind⟩
  let A5 : Fin 4 → Fin 5 → F := fun r j =>
    let p := P (fin5To6 j)
    match r.1 with
    | 0 => 1
    | 1 => p.1
    | 2 => p.2.1
    | _ => p.2.2
  obtain ⟨u5, ⟨j_nz, hj_nz⟩, hu5_ker⟩ := exists_nonzero_kernel_vec (F := F) 4 5 (by omega) A5
  have hu5_1 : u5 0 + u5 1 + u5 2 + u5 3 + u5 4 = 0 := by
    have h0 := hu5_ker ⟨0, by omega⟩; simp only [finSum, A5] at h0; grind
  have hu5_x : u5 0 * (P (fin5To6 0)).1 + u5 1 * (P (fin5To6 1)).1 + u5 2 * (P (fin5To6 2)).1 + u5 3 * (P (fin5To6 3)).1 + u5 4 * (P (fin5To6 4)).1 = 0 := by
    have h1 := hu5_ker ⟨1, by omega⟩; simp only [finSum, A5] at h1; grind
  have hu5_y : u5 0 * (P (fin5To6 0)).2.1 + u5 1 * (P (fin5To6 1)).2.1 + u5 2 * (P (fin5To6 2)).2.1 + u5 3 * (P (fin5To6 3)).2.1 + u5 4 * (P (fin5To6 4)).2.1 = 0 := by
    have h2 := hu5_ker ⟨2, by omega⟩; simp only [finSum, A5] at h2; grind
  have hu5_z : u5 0 * (P (fin5To6 0)).2.2 + u5 1 * (P (fin5To6 1)).2.2 + u5 2 * (P (fin5To6 2)).2.2 + u5 3 * (P (fin5To6 3)).2.2 + u5 4 * (P (fin5To6 4)).2.2 = 0 := by
    have h3 := hu5_ker ⟨3, by omega⟩; simp only [finSum, A5] at h3; grind
  obtain ⟨s0, s1, s2, s3, s4, hd5, hle01, hle12, hle23, hle34, hperm5⟩ := exists_sorted5_perm u5
  have hs_1 := hperm5 u5
  have hs_x := hperm5 (fun j => u5 j * (P (fin5To6 j)).1)
  have hs_y := hperm5 (fun j => u5 j * (P (fin5To6 j)).2.1)
  have hs_z := hperm5 (fun j => u5 j * (P (fin5To6 j)).2.2)
  have hs_sum0 : u5 s0 + u5 s1 + u5 s2 + u5 s3 + u5 s4 = 0 := by rw [hs_1]; exact hu5_1
  obtain ⟨hs0_neg, hs4_pos⟩ := sorted5_ends_neg_pos u5 s0 s1 s2 s3 s4 hle01 hle12 hle23 hle34 hperm5 hs_sum0 j_nz hj_nz
  have h_ex_wext : ∀ sgn : F, ∃ w : Fin 6 → F,
      (∀ i : Fin 5, w (fin5To6 i) = sgn * u5 i) ∧ w 5 = 0 := by
    intro sgn
    let fn : Fin 6 → F := fun i => if hlt : i.1 < 5 then sgn * u5 ⟨i.1, hlt⟩ else 0
    refine ⟨fn, fun i => by dsimp [fn, fin5To6]; simp [i.2], ?_⟩
    dsimp [fn]; split
    · rename_i hlt; exfalso; have : (5 : Fin 6).1 = 5 := rfl; omega
    · rfl
  by_cases hs1_le0 : u5 s1 ≤ 0
  · by_cases hs3_ge0 : (0 : F) ≤ u5 s3
    · by_cases hs2_ge0 : (0 : F) ≤ u5 s2
      · obtain ⟨w1, hw_ext_val, hw_ext_5⟩ := h_ex_wext 1
        refine ⟨fin5To6 s2, fin5To6 s3, fin5To6 s4, fin5To6 s0, fin5To6 s1, 5, w1, ?_⟩
        simp only [hw_ext_val, hw_ext_5]
        have hd_goal :
            fin5To6 s2 ≠ fin5To6 s3 ∧ fin5To6 s2 ≠ fin5To6 s4 ∧ fin5To6 s3 ≠ fin5To6 s4 ∧
            fin5To6 s0 ≠ fin5To6 s1 ∧ fin5To6 s0 ≠ 5 ∧ fin5To6 s1 ≠ 5 ∧
            fin5To6 s2 ≠ fin5To6 s0 ∧ fin5To6 s2 ≠ fin5To6 s1 ∧ fin5To6 s2 ≠ 5 ∧
            fin5To6 s3 ≠ fin5To6 s0 ∧ fin5To6 s3 ≠ fin5To6 s1 ∧ fin5To6 s3 ≠ 5 ∧
            fin5To6 s4 ≠ fin5To6 s0 ∧ fin5To6 s4 ≠ fin5To6 s1 ∧ fin5To6 s4 ≠ 5 :=
          ⟨fun h => hd5.2.2.2.2.2.2.2.1 (fin5To6_inj _ _ h), fun h => hd5.2.2.2.2.2.2.2.2.1 (fin5To6_inj _ _ h), fun h => hd5.2.2.2.2.2.2.2.2.2 (fin5To6_inj _ _ h),
           fun h => hd5.1 (fin5To6_inj _ _ h), fin5To6_ne5 s0, fin5To6_ne5 s1,
           fun h => hd5.2.1.symm (fin5To6_inj _ _ h), fun h => hd5.2.2.2.2.1.symm (fin5To6_inj _ _ h), fin5To6_ne5 s2,
           fun h => hd5.2.2.1.symm (fin5To6_inj _ _ h), fun h => hd5.2.2.2.2.2.1.symm (fin5To6_inj _ _ h), fin5To6_ne5 s3,
           fun h => hd5.2.2.2.1.symm (fin5To6_inj _ _ h), fun h => hd5.2.2.2.2.2.2.1.symm (fin5To6_inj _ _ h), fin5To6_ne5 s4⟩
        clear hu5_ker hperm5 h_ex_wext hw_ext_val
        exact ⟨hd_goal, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
      · obtain ⟨wm, hw_ext_val, hw_ext_5⟩ := h_ex_wext (-1)
        refine ⟨fin5To6 s0, fin5To6 s1, fin5To6 s2, fin5To6 s3, fin5To6 s4, 5, wm, ?_⟩
        simp only [hw_ext_val, hw_ext_5]
        have hd_goal :
            fin5To6 s0 ≠ fin5To6 s1 ∧ fin5To6 s0 ≠ fin5To6 s2 ∧ fin5To6 s1 ≠ fin5To6 s2 ∧
            fin5To6 s3 ≠ fin5To6 s4 ∧ fin5To6 s3 ≠ 5 ∧ fin5To6 s4 ≠ 5 ∧
            fin5To6 s0 ≠ fin5To6 s3 ∧ fin5To6 s0 ≠ fin5To6 s4 ∧ fin5To6 s0 ≠ 5 ∧
            fin5To6 s1 ≠ fin5To6 s3 ∧ fin5To6 s1 ≠ fin5To6 s4 ∧ fin5To6 s1 ≠ 5 ∧
            fin5To6 s2 ≠ fin5To6 s3 ∧ fin5To6 s2 ≠ fin5To6 s4 ∧ fin5To6 s2 ≠ 5 :=
          ⟨fun h => hd5.1 (fin5To6_inj _ _ h), fun h => hd5.2.1 (fin5To6_inj _ _ h), fun h => hd5.2.2.2.2.1 (fin5To6_inj _ _ h),
           fun h => hd5.2.2.2.2.2.2.2.2.2 (fin5To6_inj _ _ h), fin5To6_ne5 s3, fin5To6_ne5 s4,
           fun h => hd5.2.2.1 (fin5To6_inj _ _ h), fun h => hd5.2.2.2.1 (fin5To6_inj _ _ h), fin5To6_ne5 s0,
           fun h => hd5.2.2.2.2.2.1 (fin5To6_inj _ _ h), fun h => hd5.2.2.2.2.2.2.1 (fin5To6_inj _ _ h), fin5To6_ne5 s1,
           fun h => hd5.2.2.2.2.2.2.2.1 (fin5To6_inj _ _ h), fun h => hd5.2.2.2.2.2.2.2.2.1 (fin5To6_inj _ _ h), fin5To6_ne5 s2⟩
        clear hu5_ker hperm5 h_ex_wext hw_ext_val
        exact ⟨hd_goal, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
    · -- 1 正 4 负情形：用存在量词隐藏 t 与 a，配合 fin4_elim 瞬间证毕！
      obtain ⟨t, ht0, ht1, ht2, ht3⟩ : ∃ t : Fin 4 → Fin 6,
          t 0 = fin5To6 s0 ∧ t 1 = fin5To6 s1 ∧ t 2 = fin5To6 s2 ∧ t 3 = fin5To6 s3 :=
        ⟨mkFin4 (fin5To6 s0) (fin5To6 s1) (fin5To6 s2) (fin5To6 s3), rfl, rfl, rfl, rfl⟩
      obtain ⟨a, ha0, ha1, ha2, ha3⟩ : ∃ a : Fin 4 → F,
          a 0 = -(u5 s0) / u5 s4 ∧ a 1 = -(u5 s1) / u5 s4 ∧ a 2 = -(u5 s2) / u5 s4 ∧ a 3 = -(u5 s3) / u5 s4 :=
        ⟨mkFin4 (-(u5 s0) / u5 s4) (-(u5 s1) / u5 s4) (-(u5 s2) / u5 s4) (-(u5 s3) / u5 s4), rfl, rfl, rfl, rfl⟩
      clear hu5_ker hperm5 h_ex_wext
      refine radon_6pts_from_1_in_4 P t (fin5To6 s4) 5 ?_ ?_ ?_ (fin5To6_ne5 s4) a ?_ ?_ ?_ ?_ ?_
      · apply fin4_elim <;> apply fin4_elim
        all_goals (intro heq; first | rfl | (exfalso; simp only [ht0, ht1, ht2, ht3] at heq; have := fin5To6_inj _ _ heq; grind))
      · apply fin4_elim <;> (intro heq; simp only [ht0, ht1, ht2, ht3] at heq; have := fin5To6_inj _ _ heq; grind)
      · apply fin4_elim <;> (simp only [ht0, ht1, ht2, ht3]; exact fin5To6_ne5 _)
      · apply fin4_elim <;> (simp only [ha0, ha1, ha2, ha3]; exact div_pos_F (by grind) hs4_pos)
      · rw [ha0, ha1, ha2, ha3]
        have h4_ne : u5 s4 ≠ 0 := by clear hd5; grind
        have h1' : u5 s0 * 1 + u5 s1 * 1 + u5 s2 * 1 + u5 s3 * 1 + u5 s4 * 1 = 0 := by clear hd5; grind
        have := bary4_from_sum5_last (u5 s0) (u5 s1) (u5 s2) (u5 s3) (u5 s4) 1 1 1 1 1 h4_ne h1'
        clear hd5; grind
      · rw [ha0, ha1, ha2, ha3, ht0, ht1, ht2, ht3]
        exact bary4_from_sum5_last _ _ _ _ _ _ _ _ _ _ (by clear hd5; grind) (by rw [hs_x]; exact hu5_x)
      · rw [ha0, ha1, ha2, ha3, ht0, ht1, ht2, ht3]
        exact bary4_from_sum5_last _ _ _ _ _ _ _ _ _ _ (by clear hd5; grind) (by rw [hs_y]; exact hu5_y)
      · rw [ha0, ha1, ha2, ha3, ht0, ht1, ht2, ht3]
        exact bary4_from_sum5_last _ _ _ _ _ _ _ _ _ _ (by clear hd5; grind) (by rw [hs_z]; exact hu5_z)
  · -- 4 正 1 负情形：用存在量词隐藏 t 与 a，配合 fin4_elim 瞬间证毕！
    obtain ⟨t, ht0, ht1, ht2, ht3⟩ : ∃ t : Fin 4 → Fin 6,
        t 0 = fin5To6 s1 ∧ t 1 = fin5To6 s2 ∧ t 2 = fin5To6 s3 ∧ t 3 = fin5To6 s4 :=
      ⟨mkFin4 (fin5To6 s1) (fin5To6 s2) (fin5To6 s3) (fin5To6 s4), rfl, rfl, rfl, rfl⟩
    obtain ⟨a, ha0, ha1, ha2, ha3⟩ : ∃ a : Fin 4 → F,
        a 0 = u5 s1 / (-(u5 s0)) ∧ a 1 = u5 s2 / (-(u5 s0)) ∧ a 2 = u5 s3 / (-(u5 s0)) ∧ a 3 = u5 s4 / (-(u5 s0)) :=
      ⟨mkFin4 (u5 s1 / (-(u5 s0))) (u5 s2 / (-(u5 s0))) (u5 s3 / (-(u5 s0))) (u5 s4 / (-(u5 s0))), rfl, rfl, rfl, rfl⟩
    have hs0_pos : (0 : F) < -(u5 s0) := by clear hu5_ker hperm5 h_ex_wext hd5; grind
    clear hu5_ker hperm5 h_ex_wext
    refine radon_6pts_from_1_in_4 P t (fin5To6 s0) 5 ?_ ?_ ?_ (fin5To6_ne5 s0) a ?_ ?_ ?_ ?_ ?_
    · apply fin4_elim <;> apply fin4_elim
      all_goals (intro heq; first | rfl | (exfalso; simp only [ht0, ht1, ht2, ht3] at heq; have := fin5To6_inj _ _ heq; grind))
    · apply fin4_elim <;> (intro heq; simp only [ht0, ht1, ht2, ht3] at heq; have := fin5To6_inj _ _ heq; grind)
    · apply fin4_elim <;> (simp only [ht0, ht1, ht2, ht3]; exact fin5To6_ne5 _)
    · apply fin4_elim <;> (simp only [ha0, ha1, ha2, ha3]; exact div_pos_F (by clear hd5; grind) hs0_pos)
    · rw [ha0, ha1, ha2, ha3]
      have h0_ne : u5 s0 ≠ 0 := by clear hd5; grind
      have h1' : u5 s0 * 1 + u5 s1 * 1 + u5 s2 * 1 + u5 s3 * 1 + u5 s4 * 1 = 0 := by clear hd5; grind
      have := bary4_from_sum5_first (u5 s0) (u5 s1) (u5 s2) (u5 s3) (u5 s4) 1 1 1 1 1 h0_ne h1'
      clear hd5; grind
    · rw [ha0, ha1, ha2, ha3, ht0, ht1, ht2, ht3]
      exact bary4_from_sum5_first _ _ _ _ _ _ _ _ _ _ (by clear hd5; grind) (by rw [hs_x]; exact hu5_x)
    · rw [ha0, ha1, ha2, ha3, ht0, ht1, ht2, ht3]
      exact bary4_from_sum5_first _ _ _ _ _ _ _ _ _ _ (by clear hd5; grind) (by rw [hs_y]; exact hu5_y)
    · rw [ha0, ha1, ha2, ha3, ht0, ht1, ht2, ht3]
      exact bary4_from_sum5_first _ _ _ _ _ _ _ _ _ _ (by clear hd5; grind) (by rw [hs_z]; exact hu5_z)

/-- 连续球势函数差（顶层定义避免 `grind` 展开二次项递归超限） -/
def ballPotDiff {F : Type} [Lean.Grind.Field F] [LT F]
    (BU BV : ContinuousBall3 F) (p : F × F × F) : F :=
  (BU.rSq - ((p.1 - BU.cx) * (p.1 - BU.cx) + (p.2.1 - BU.cy) * (p.2.1 - BU.cy) + (p.2.2 - BU.cz) * (p.2.2 - BU.cz))) -
  (BV.rSq - ((p.1 - BV.cx) * (p.1 - BV.cx) + (p.2.1 - BV.cy) * (p.2.1 - BV.cy) + (p.2.2 - BV.cz) * (p.2.2 - BV.cz)))

theorem ballPotDiff_pos_of_in_out {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (BU BV : ContinuousBall3 F) (p : F × F × F)
    (h_in : BU.contains p) (h_out : ¬ BV.contains p) :
    (0 : F) < ballPotDiff BU BV p := by
  unfold ballPotDiff ContinuousBall3.contains at *
  grind

theorem ballPotDiff_neg_of_out_in {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (BU BV : ContinuousBall3 F) (p : F × F × F)
    (h_out : ¬ BU.contains p) (h_in : BV.contains p) :
    ballPotDiff BU BV p < (0 : F) := by
  unfold ballPotDiff ContinuousBall3.contains at *
  grind

theorem ballPotDiff_barycenter_eq {F : Type}
    [Lean.Grind.Field F] [LT F]
    (BU BV : ContinuousBall3 F)
    (p0 p1 p2 q0 q1 q2 : F × F × F)
    (l0 l1 l2 m0 m1 m2 : F)
    (h1 : l0 + l1 + l2 = m0 + m1 + m2)
    (hx : l0 * p0.1 + l1 * p1.1 + l2 * p2.1 = m0 * q0.1 + m1 * q1.1 + m2 * q2.1)
    (hy : l0 * p0.2.1 + l1 * p1.2.1 + l2 * p2.2.1 = m0 * q0.2.1 + m1 * q1.2.1 + m2 * q2.2.1)
    (hz : l0 * p0.2.2 + l1 * p1.2.2 + l2 * p2.2.2 = m0 * q0.2.2 + m1 * q1.2.2 + m2 * q2.2.2) :
    l0 * ballPotDiff BU BV p0 + l1 * ballPotDiff BU BV p1 + l2 * ballPotDiff BU BV p2 =
    m0 * ballPotDiff BU BV q0 + m1 * ballPotDiff BU BV q1 + m2 * ballPotDiff BU BV q2 := by
  unfold ballPotDiff
  grind

theorem barycenter3_sign_contradiction {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (l0 l1 l2 m0 m1 m2 a0 a1 a2 b0 b1 b2 : F)
    (hl0 : (0 : F) ≤ l0) (hl1 : (0 : F) ≤ l1) (hl2 : (0 : F) ≤ l2)
    (hm0 : (0 : F) ≤ m0) (hm1 : (0 : F) ≤ m1) (hm2 : (0 : F) ≤ m2)
    (hl_pos : (0 : F) < l0 + l1 + l2)
    (ha0 : (0 : F) < a0) (ha1 : (0 : F) < a1) (ha2 : (0 : F) < a2)
    (hb0 : b0 < (0 : F)) (hb1 : b1 < (0 : F)) (hb2 : b2 < (0 : F))
    (h_eq : l0 * a0 + l1 * a1 + l2 * a2 = m0 * b0 + m1 * b1 + m2 * b2) :
    False := by
  have tl0 := mul_nonneg_F hl0 (show (0 : F) ≤ a0 by grind)
  have tl1 := mul_nonneg_F hl1 (show (0 : F) ≤ a1 by grind)
  have tl2 := mul_nonneg_F hl2 (show (0 : F) ≤ a2 by grind)
  have h_lhs_pos : (0 : F) < l0 * a0 + l1 * a1 + l2 * a2 := by
    by_cases c0 : (0 : F) < l0
    · have := mul_pos_F c0 ha0; grind
    · by_cases c1 : (0 : F) < l1
      · have := mul_pos_F c1 ha1; grind
      · have c2 : (0 : F) < l2 := by grind
        have := mul_pos_F c2 ha2; grind
  have tr0 := mul_nonneg_F hm0 (show (0 : F) ≤ -b0 by grind)
  have tr1 := mul_nonneg_F hm1 (show (0 : F) ≤ -b1 by grind)
  have tr2 := mul_nonneg_F hm2 (show (0 : F) ≤ -b2 by grind)
  grind

def emb6ToN {N : Nat} (hN : 6 ≤ N) (i : Fin 6) : Fin N := ⟨i.1, Nat.lt_of_lt_of_le i.2 hN⟩

/-- **定理 32.3b 普适上界（`H_N ≤ N - 3` 对一切 `N ≥ 6` 与一切三维点配置 `P : Fin N → F³` 无条件成立！）**：
    对任意 `N ≥ 6` 与任意点集 `P : Fin N → F × F × F`（含退化共面/重合点），
    必然存在大小恰为 `3` 的互异三元组 `{w0, w1, w2}`（其补集 `S = Fin N \ {w0, w1, w2}` 大小恰为 `N - 3`），
    使得 **`F³` 中没有任何连续有界开球能包含 `{w0, w1, w2}` 的同时避开 `S`**（即任何含 ≥ 3 个样本点的开球必被 `S` 命中）！ -/
theorem universal_r3_tau_le_N_minus_3 {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (N : Nat) (hN : 6 ≤ N) (P : Fin N → F × F × F) :
    ∃ (w0 w1 w2 : Fin N),
      w0 ≠ w1 ∧ w0 ≠ w2 ∧ w1 ≠ w2 ∧
      ¬ (∃ B : ContinuousBall3 F,
          B.contains (P w0) ∧ B.contains (P w1) ∧ B.contains (P w2) ∧
          (∀ j : Fin N, j ≠ w0 → j ≠ w1 → j ≠ w2 → ¬ B.contains (P j))) := by
  have hemb_ne : ∀ a b : Fin 6, a ≠ b → emb6ToN hN a ≠ emb6ToN hN b := by
    intro a b hne heq; apply hne; apply Fin.ext
    have := congrArg Fin.val heq; dsimp [emb6ToN] at this; exact this
  obtain ⟨u0, u1, u2, v0, v1, v2, l0, l1, l2, m0, m1, m2,
    hu01, hu02, hu12, hv01, hv02, hv12,
    huv00, huv01, huv02, huv10, huv11, huv12, huv20, huv21, huv22,
    hl0, hl1, hl2, hm0, hm1, hm2, hl_pos, hlm_eq, hx, hy, hz⟩ :=
    exists_balanced_3_3_radon_6pts (fun i => P (emb6ToN hN i))
  by_cases hU : ∃ BU : ContinuousBall3 F,
      BU.contains (P (emb6ToN hN u0)) ∧ BU.contains (P (emb6ToN hN u1)) ∧ BU.contains (P (emb6ToN hN u2)) ∧
      (∀ j : Fin N, j ≠ emb6ToN hN u0 → j ≠ emb6ToN hN u1 → j ≠ emb6ToN hN u2 → ¬ BU.contains (P j))
  · refine ⟨emb6ToN hN v0, emb6ToN hN v1, emb6ToN hN v2, hemb_ne _ _ hv01, hemb_ne _ _ hv02, hemb_ne _ _ hv12, ?_⟩
    intro ⟨BV, hBV0, hBV1, hBV2, hBV_out⟩
    obtain ⟨BU, hBU0, hBU1, hBU2, hBU_out⟩ := hU
    have hLu0 := ballPotDiff_pos_of_in_out BU BV _ hBU0
      (hBV_out (emb6ToN hN u0) (hemb_ne _ _ huv00) (hemb_ne _ _ huv01) (hemb_ne _ _ huv02))
    have hLu1 := ballPotDiff_pos_of_in_out BU BV _ hBU1
      (hBV_out (emb6ToN hN u1) (hemb_ne _ _ huv10) (hemb_ne _ _ huv11) (hemb_ne _ _ huv12))
    have hLu2 := ballPotDiff_pos_of_in_out BU BV _ hBU2
      (hBV_out (emb6ToN hN u2) (hemb_ne _ _ huv20) (hemb_ne _ _ huv21) (hemb_ne _ _ huv22))
    have hLv0 := ballPotDiff_neg_of_out_in BU BV _
      (hBU_out (emb6ToN hN v0) (hemb_ne _ _ huv00.symm) (hemb_ne _ _ huv10.symm) (hemb_ne _ _ huv20.symm)) hBV0
    have hLv1 := ballPotDiff_neg_of_out_in BU BV _
      (hBU_out (emb6ToN hN v1) (hemb_ne _ _ huv01.symm) (hemb_ne _ _ huv11.symm) (hemb_ne _ _ huv21.symm)) hBV1
    have hLv2 := ballPotDiff_neg_of_out_in BU BV _
      (hBU_out (emb6ToN hN v2) (hemb_ne _ _ huv02.symm) (hemb_ne _ _ huv12.symm) (hemb_ne _ _ huv22.symm)) hBV2
    have hL_eq := ballPotDiff_barycenter_eq BU BV
      (P (emb6ToN hN u0)) (P (emb6ToN hN u1)) (P (emb6ToN hN u2))
      (P (emb6ToN hN v0)) (P (emb6ToN hN v1)) (P (emb6ToN hN v2))
      l0 l1 l2 m0 m1 m2 hlm_eq hx hy hz
    exact barycenter3_sign_contradiction l0 l1 l2 m0 m1 m2
      (ballPotDiff BU BV (P (emb6ToN hN u0)))
      (ballPotDiff BU BV (P (emb6ToN hN u1)))
      (ballPotDiff BU BV (P (emb6ToN hN u2)))
      (ballPotDiff BU BV (P (emb6ToN hN v0)))
      (ballPotDiff BU BV (P (emb6ToN hN v1)))
      (ballPotDiff BU BV (P (emb6ToN hN v2)))
      hl0 hl1 hl2 hm0 hm1 hm2 hl_pos hLu0 hLu1 hLu2 hLv0 hLv1 hLv2 hL_eq
  · exact ⟨emb6ToN hN u0, emb6ToN hN u1, emb6ToN hN u2, hemb_ne _ _ hu01, hemb_ne _ _ hu02, hemb_ne _ _ hu12, hU⟩

/-! ### 5. 定理 14.6：四维球内接凸多胞体 / 空三维外接球的 K_{3,3}-自由三重关联线性强 ε-net 定理 -/

/-- 三次二项函数 `f(d) = d*(d-1)*(d-2)` 在自然数度数 `d ≥ 0` 与均值 `dBar ≥ 3/2`（即 `2*dBar ≥ 3`）处的离散凸切线不等式！ -/
theorem cubic_falling_tangent_le {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (d : Nat) (dBar : F) (hdBar : (3 : F) ≤ 2 * dBar) :
    let x : F := zCast (d : Int)
    dBar * (dBar - 1) * (dBar - 2) + (3 * dBar * dBar - 6 * dBar + 2) * (x - dBar) ≤
      x * (x - 1) * (x - 2) := by
  intro x
  cases d with
  | zero =>
    have hx0 : x = 0 := by dsimp [x]; simp
    rw [hx0]
    have h_diff :
        (0 : F) * (0 - 1) * (0 - 2) - (dBar * (dBar - 1) * (dBar - 2) + (3 * dBar * dBar - 6 * dBar + 2) * (0 - dBar)) =
        (dBar * dBar) * (2 * dBar - 3) := by grind
    have h_prod := mul_nonneg_F (sq_nonneg_F dBar) (show (0 : F) ≤ 2 * dBar - 3 by grind)
    grind
  | succ d' =>
    have hx_ge1 : (1 : F) ≤ x := by
      dsimp [x]
      have := zCast_le_of_le (F := F) (a := 1) (b := ((d' + 1 : Nat) : Int)) (by omega)
      rw [zCast_one] at this
      exact this
    have h_id :
        x * (x - 1) * (x - 2) - (dBar * (dBar - 1) * (dBar - 2) + (3 * dBar * dBar - 6 * dBar + 2) * (x - dBar)) =
        ((x - dBar) * (x - dBar)) * (x + 2 * dBar - 3) := by grind
    have h_prod := mul_nonneg_F (sq_nonneg_F (x - dBar)) (show (0 : F) ≤ x + 2 * dBar - 3 by grind)
    grind

def sumDegF (F : Type) [Lean.Grind.Field F] : List Nat → F
  | [] => 0
  | d :: ds => zCast (d : Int) + sumDegF F ds

def sumCubicFallingF (F : Type) [Lean.Grind.Field F] : List Nat → F
  | [] => 0
  | d :: ds =>
    let x : F := zCast (d : Int)
    x * (x - 1) * (x - 2) + sumCubicFallingF F ds

theorem sumCubicFallingF_jensen {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (degs : List Nat) (dBar : F)
    (hdBar : (3 : F) ≤ 2 * dBar) :
    zCast (degs.length : Int) * (dBar * (dBar - 1) * (dBar - 2)) +
      (3 * dBar * dBar - 6 * dBar + 2) * (sumDegF F degs - zCast (degs.length : Int) * dBar) ≤
    sumCubicFallingF F degs := by
  induction degs with
  | nil =>
    simp [sumDegF, sumCubicFallingF]; grind
  | cons d ds ih =>
    have h_step := cubic_falling_tangent_le d dBar hdBar
    simp only [sumDegF, sumCubicFallingF, List.length_cons]
    have h_len : (zCast (((ds.length + 1 : Nat) : Int)) : F) = zCast (ds.length : Int) + 1 := by
      unfold zCast; grind
    rw [h_len]
    grind

/-- **定理 14.6（空三维外接球 / 四维凸多胞体维面的渐近 `(2 + η)/ε` 与显式 `3/ε` 线性强网主定理）**：
    - **(A) 显式 `3/ε` 界**：只要 `9 ≤ n * ε³`，必有重维面总数 `m ≤ 3 / ε`（每面取 1 点即得 `≤ 3/ε` 强网）；
    - **(B) 渐近紧致 `(2 + η)/ε` 界**：对任意 `η > 0`，只要 `2 * (2 + η)² ≤ n * ε³ * η * (1 + η)`，必有 `m ≤ (2 + η) / ε`！ -/
theorem k33_free_empty_ball_linear_strong_net {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (degs : List Nat) (m : Nat) (eps : F)
    (hn_pos : 0 < degs.length)
    (_heps_pos : (0 : F) < eps)
    (h_heavy_sum : (zCast (m : Int) : F) * eps * zCast (degs.length : Int) ≤ sumDegF F degs)
    (h_k33_free : sumCubicFallingF F degs ≤ 2 * (zCast (m : Int) : F) * (zCast (m : Int) - 1) * (zCast (m : Int) - 2)) :
    ((9 : F) ≤ (zCast (degs.length : Int) : F) * (eps * eps * eps) → (zCast (m : Int) : F) * eps ≤ 3) ∧
    (∀ eta : F, (0 : F) < eta →
      2 * ((2 + eta) * (2 + eta)) ≤ (zCast (degs.length : Int) : F) * (eps * eps * eps) * eta * (1 + eta) →
      (zCast (m : Int) : F) * eps ≤ 2 + eta) := by
  let nF : F := zCast (degs.length : Int)
  let mF : F := zCast (m : Int)
  have hnF_pos : (0 : F) < nF := zCast_pos_of_pos (F := F) (by omega)
  have h_core : ∀ C : F, (2 : F) < C → C < mF * eps →
      nF * (eps * eps * eps) * (C - 1) * (C - 2) < 2 * (C * C) := by
    intro C hC2 h_gt
    let dBar : F := sumDegF F degs / nF
    have hdBar_ge : mF * eps ≤ dBar := le_div_of_mul_le_pos_F hnF_pos h_heavy_sum
    have h_j := sumCubicFallingF_jensen degs dBar (by grind)
    have h_cancel : zCast (degs.length : Int) * dBar = sumDegF F degs := by
      have : nF ≠ 0 := by grind
      dsimp [dBar, nF] at this ⊢
      grind
    rw [h_cancel] at h_j
    have hm_ge3 : 3 ≤ m := Classical.byContradiction fun h_lt3 => by
      have h_rhs0 : 2 * mF * (mF - 1) * (mF - 2) = 0 := by
        have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases this with rfl | rfl | rfl <;> (dsimp [mF]; unfold zCast; grind)
      have hp1 := mul_pos_F hnF_pos (mul_pos_F (show (0 : F) < dBar by grind) (show (0 : F) < dBar - 1 by grind))
      have hp2 := mul_pos_F hp1 (show (0 : F) < dBar - 2 by grind)
      dsimp [nF, mF] at *
      grind
    have hmF_pos : (0 : F) < mF := zCast_pos_of_pos (F := F) (by omega)
    have h_mono :
        (mF * eps) * (mF * eps - 1) * (mF * eps - 2) ≤ dBar * (dBar - 1) * (dBar - 2) := by
      have f2 : (0 : F) < mF * eps - 1 := by grind
      have f3 : (0 : F) < mF * eps - 2 := by grind
      by_cases heq : mF * eps = dBar
      · rw [heq]; grind
      · have hlt : mF * eps < dBar := by grind
        have s1 : (mF * eps) * (mF * eps - 1) < dBar * (dBar - 1) := by
          have a1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hlt f2
          have a2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left
            (show mF * eps - 1 < dBar - 1 by grind) (show (0 : F) < dBar by grind)
          grind
        have b1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right s1 f3
        have b2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left
          (show mF * eps - 2 < dBar - 2 by grind)
          (mul_pos_F (show (0 : F) < dBar by grind) (show (0 : F) < dBar - 1 by grind))
        grind
    have h_lhs_le : nF * ((mF * eps) * (mF * eps - 1) * (mF * eps - 2)) ≤ 2 * mF * (mF - 1) * (mF - 2) := by
      have h_diff := mul_nonneg_F (show (0 : F) ≤ nF by grind)
        (show (0 : F) ≤ dBar * (dBar - 1) * (dBar - 2) - (mF * eps) * (mF * eps - 1) * (mF * eps - 2) by grind)
      dsimp [nF, mF] at *
      grind
    have hmF_ge3 : (3 : F) ≤ mF := by
      have := zCast_le_of_le (F := F) (a := 3) (b := (m : Int)) (by omega)
      have h3 : (zCast 3 : F) = 3 := by unfold zCast; grind
      rw [h3] at this
      exact this
    have h_rhs_strict : 2 * mF * (mF - 1) * (mF - 2) < 2 * (mF * mF * mF) := by
      have h_pos := mul_pos_F (show (0 : F) < 2 * mF by grind) (show (0 : F) < 3 * mF - 2 by grind)
      grind
    have h_r1 : (C - 1) * (mF * eps) < C * (mF * eps - 1) := by grind
    have h_r2 : (C - 2) * (mF * eps) < C * (mF * eps - 2) := by grind
    have h_prod12 :
        ((C - 1) * (mF * eps)) * ((C - 2) * (mF * eps)) < (C * (mF * eps - 1)) * (C * (mF * eps - 2)) := by
      have p1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h_r1
        (mul_pos_F (show (0 : F) < C - 2 by grind) (show (0 : F) < mF * eps by grind))
      have p2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left h_r2
        (mul_pos_F (show (0 : F) < C by grind) (show (0 : F) < mF * eps - 1 by grind))
      grind
    have h_nme_pos := mul_pos_F hnF_pos (show (0 : F) < mF * eps by grind)
    have h_scaled := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left h_prod12 h_nme_pos
    have h_C2_pos := mul_pos_F (show (0 : F) < C by grind) (show (0 : F) < C by grind)
    have h_ub_scaled := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left
      (show nF * ((mF * eps) * (mF * eps - 1) * (mF * eps - 2)) < 2 * (mF * mF * mF) by grind) h_C2_pos
    have hm3_pos := mul_pos_F (mul_pos_F hmF_pos hmF_pos) hmF_pos
    have h_comb : (nF * (eps * eps * eps) * (C - 1) * (C - 2)) * (mF * mF * mF) < (2 * (C * C)) * (mF * mF * mF) := by
      grind
    exact lt_of_mul_lt_mul_right_pos_F hm3_pos h_comb
  constructor
  · intro h9
    exact Classical.byContradiction fun h_not => by
      have h_lt := h_core 3 (by grind) (by grind)
      dsimp [nF, mF] at *; grind
  · intro eta heta h_cond
    exact Classical.byContradiction fun h_not => by
      have h_lt := h_core (2 + eta) (by grind) (by grind)
      dsimp [nF, mF] at *; grind

end EpsNets3D
