/-
  定理 1.1(2)（对偶三维有界开球完整端到端形式化模块）：`EpsNetsAnalysis.DualBalls`

  完整证明：
  1. Pach–Tardos 双尺度对偶树 `DualNode m0`（深度 `d = m0 + 1`）的精确 VC 维数 `= 2`：
     - 上界 `≤ 2`（Pach–Tardos 引理 2.2）：对任意三个节点 `R₀, R₁, R₂`，按层号排序后
       `R₀ ∩ R₁ ≠ ∅` 与 `R₁ ∩ R₂ ≠ ∅` 迫使 `R₀ ∩ R₂ ⊆ R₁`，故不存在任何三元组被叶对打散；
     - 下界 `≥ 2`：第 `0` 层与第 `d` 层全零前缀节点在叶对上实现全部 `2² = 4` 种命中模式；
  2. 纯有理 Cantor–Clifford 环面嵌入与从极点 `p_∞ = (0, 0, 0, -1)` 出发的球极投影：
     构造 `m = (d + 1) 4^(d - 1)` 颗球心坐标与半径平方均为有理数的三维有界开球 `dualBallReal nd : ContinuousBall3 ℝ`
     及有限有理查询点集 `Q ⊂ ℚ³`（嵌入 `ℝ³`），证明球与叶对的几何包含关系同 `nodeCovers` 100% 等价，且 `m` 颗球两两互异；
  3. 重查询 Set Cover 整性间隙定理（`dual_3d_balls_set_cover_gap`）：
     在 `d = 3r - 4` (`r ≥ 2`) 的重查询子集 `Q_r = {q ∈ Q : |𝓑_q| ≥ r}` 上，
     均匀分数覆盖权 `1 / r` 可行且总重 `m / r`，而任何整数覆盖子集至少需 `m / 2` 颗球，给出 `≥ r / 2` 的 LP 整性间隙，
     且支持任意 `n ≥ m` 的严格裕度同心半径有理微扰复制；
  4. 全连续尺度对偶三维球 ε-网单对数下界定理（`dual_3d_balls_eps_net_lower_bound`）：
     对一切实数 `0 < ε ≤ 1 / 24`，存在球心与半径平方均为有理数的非空有限三维开球族 `F`（其有理见证查询集 VC 维数为 `2`），
     使得任意严格或非严格阈值对偶 ε-网 `N ⊆ F` 均满足 `(1 / 2560) * log (1 / ε) ≤ ε * N.card`。
-/
module

public import EpsNetsAnalysis.DualEllipses
public import EpsNetsAnalysis.EmptyBalls
public import EpsNetsAnalysis.GeometricNets

@[expose] public section

namespace EpsNets3D
noncomputable section
open Finset Real
open scoped BigOperators Classical

/-! ### 1. 对偶三维球 ε-网定义（严格阈值与标准非严格阈值） -/

/-- 严格重覆盖阈值下的三维球对偶 ε-网：空间中凡被 `F` 中严格多于 `ε|F|` 颗球覆盖的点均被 `N` 命中。 -/
def DualNetBall3Strict (ε : ℝ) (F N : Finset (ContinuousBall3 ℝ)) : Prop :=
  N ⊆ F ∧ ∀ q : ℝ × ℝ × ℝ,
    ε * (F.card : ℝ) < ((F.filter (fun B => B.contains q)).card : ℝ) →
    ∃ B ∈ N, B.contains q

/-- 标准非严格阈值下的三维球对偶 ε-网：空间中凡被 `F` 中至少 `ε|F|` 颗球覆盖的点均被 `N` 命中。 -/
def DualNetBall3AtLeast (ε : ℝ) (F N : Finset (ContinuousBall3 ℝ)) : Prop :=
  N ⊆ F ∧ ∀ q : ℝ × ℝ × ℝ,
    ε * (F.card : ℝ) ≤ ((F.filter (fun B => B.contains q)).card : ℝ) →
    ∃ B ∈ N, B.contains q

theorem DualNetBall3AtLeast.toStrict {ε : ℝ} {F N : Finset (ContinuousBall3 ℝ)}
    (h : DualNetBall3AtLeast ε F N) : DualNetBall3Strict ε F N :=
  ⟨h.1, fun q hq => h.2 q hq.le⟩

/-! ### 2. Pach–Tardos 引理 2.2：`DualNode m0` 的精确 VC 维数 `= 2` 与节点迹单射性 -/

/-- 层号递增 `A.1 ≤ B.1 ≤ C.1` 时，若 `A ∩ B ≠ ∅` 且 `B ∩ C ≠ ∅`，则必有 `A ∩ C ⊆ B`（排除 `{A, C} \ B` 模式）。 -/
private theorem ordered_dualNode_no_ABA {m0 : ℕ} (A B C : DualNode m0)
    (hAB_lvl : A.1.1 ≤ B.1.1) (hBC_lvl : B.1.1 ≤ C.1.1)
    {wxAB wyAB wxBC wyBC wxAC wyAC : Fin (m0 + 1) → Fin 4}
    (hAB : nodeCovers A wxAB wyAB ∧ nodeCovers B wxAB wyAB)
    (hBC : nodeCovers B wxBC wyBC ∧ nodeCovers C wxBC wyBC)
    (hAC : nodeCovers A wxAC wyAC ∧ nodeCovers C wxAC wyAC) :
    nodeCovers B wxAC wyAC := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · -- 横前缀：i < B.1 ≤ C.1，由 wxBC 同时匹配 B 与 C 知 nodeU B i = nodeU C i
    have hiC : i.1 < C.1.1 := lt_of_lt_of_le i.2 hBC_lvl
    have hB_bc := hBC.1.1 i
    have hC_bc := hBC.2.1 ⟨i.1, hiC⟩
    have hC_ac := hAC.2.1 ⟨i.1, hiC⟩
    exact hC_ac.trans (hC_bc.symm.trans hB_bc)
  · -- 纵前缀：j < m0 + 1 - B.1 ≤ m0 + 1 - A.1，由 wyAB 同时匹配 A 与 B 知 nodeV B j = nodeV A j
    have hjA : j.1 < m0 + 1 - A.1.1 := by have := j.2; omega
    have hA_ab := hAB.1.2 ⟨j.1, hjA⟩
    have hB_ab := hAB.2.2 j
    have hA_ac := hAC.1.2 ⟨j.1, hjA⟩
    exact hA_ac.trans (hA_ab.symm.trans hB_ab)

/-- **Pach–Tardos 引理 2.2（VC 维数上界 `≤ 2`）**：
    任意三个节点 `R0, R1, R2 : DualNode m0` 绝不可能被叶对族打散为全部 8 种布尔模式。 -/
theorem dualNode_no_three_shattered {m0 : ℕ} (R0 R1 R2 : DualNode m0) :
    ¬ (∀ (b0 b1 b2 : Bool), ∃ wx wy : Fin (m0 + 1) → Fin 4,
        (nodeCovers R0 wx wy ↔ b0 = true) ∧
        (nodeCovers R1 wx wy ↔ b1 = true) ∧
        (nodeCovers R2 wx wy ↔ b2 = true)) := by
  intro hsh
  -- 提取全满交 (T, T, T) 作为两两非空交见证，以及三个二选一缺失见证
  obtain ⟨wxAll, wyAll, hAll0, hAll1, hAll2⟩ := hsh true true true
  have c0 : nodeCovers R0 wxAll wyAll := hAll0.mpr rfl
  have c1 : nodeCovers R1 wxAll wyAll := hAll1.mpr rfl
  have c2 : nodeCovers R2 wxAll wyAll := hAll2.mpr rfl
  obtain ⟨wx1, wy1, h1_0, h1_1, h1_2⟩ := hsh true false true
  obtain ⟨wx0, wy0, h0_0, h0_1, h0_2⟩ := hsh false true true
  obtain ⟨wx2, wy2, h2_0, h2_1, h2_2⟩ := hsh true true false
  by_cases h01 : R0.1.1 ≤ R1.1.1
  · by_cases h12 : R1.1.1 ≤ R2.1.1
    · -- R0 ≤ R1 ≤ R2，中间节点为 R1
      have hmid := ordered_dualNode_no_ABA R0 R1 R2 h01 h12 ⟨c0, c1⟩ ⟨c1, c2⟩
        ⟨h1_0.mpr rfl, h1_2.mpr rfl⟩
      exact Bool.false_ne_true (h1_1.mp hmid)
    · by_cases h02 : R0.1.1 ≤ R2.1.1
      · -- R0 ≤ R2 ≤ R1，中间节点为 R2
        have hmid := ordered_dualNode_no_ABA R0 R2 R1 h02 (by omega) ⟨c0, c2⟩ ⟨c2, c1⟩
          ⟨h2_0.mpr rfl, h2_1.mpr rfl⟩
        exact Bool.false_ne_true (h2_2.mp hmid)
      · -- R2 ≤ R0 ≤ R1，中间节点为 R0
        have hmid := ordered_dualNode_no_ABA R2 R0 R1 (by omega) h01 ⟨c2, c0⟩ ⟨c0, c1⟩
          ⟨h0_2.mpr rfl, h0_1.mpr rfl⟩
        exact Bool.false_ne_true (h0_0.mp hmid)
  · by_cases h02 : R0.1.1 ≤ R2.1.1
    · -- R1 ≤ R0 ≤ R2，中间节点为 R0
      have hmid := ordered_dualNode_no_ABA R1 R0 R2 (by omega) h02 ⟨c1, c0⟩ ⟨c0, c2⟩
        ⟨h0_1.mpr rfl, h0_2.mpr rfl⟩
      exact Bool.false_ne_true (h0_0.mp hmid)
    · by_cases h12 : R1.1.1 ≤ R2.1.1
      · -- R1 ≤ R2 ≤ R0，中间节点为 R2
        have hmid := ordered_dualNode_no_ABA R1 R2 R0 h12 (by omega) ⟨c1, c2⟩ ⟨c2, c0⟩
          ⟨h2_1.mpr rfl, h2_0.mpr rfl⟩
        exact Bool.false_ne_true (h2_2.mp hmid)
      · -- R2 ≤ R1 ≤ R0，中间节点为 R1
        have hmid := ordered_dualNode_no_ABA R2 R1 R0 (by omega) (by omega) ⟨c2, c1⟩ ⟨c1, c0⟩
          ⟨h1_2.mpr rfl, h1_0.mpr rfl⟩
        exact Bool.false_ne_true (h1_1.mp hmid)

/-- **VC 维数下界 `≥ 2`**：第 `0` 层与第 `m0 + 1` 层全零前缀节点可被叶对族完整打散为全部 4 个子集。 -/
theorem dualNode_two_shattered (m0 : ℕ) :
    let N0 : DualNode m0 := (⟨0, by omega⟩, fun _ => 0)
    let Nd : DualNode m0 := (⟨m0 + 1, by omega⟩, fun _ => 0)
    N0 ≠ Nd ∧
    ∀ (b0 b1 : Bool), ∃ wx wy : Fin (m0 + 1) → Fin 4,
      (nodeCovers N0 wx wy ↔ b0 = true) ∧
      (nodeCovers Nd wx wy ↔ b1 = true) := by
  dsimp only
  refine ⟨fun h => by have := congrArg (fun p => p.1.1) h; dsimp at this; omega, ?_⟩
  intro b0 b1
  let wx : Fin (m0 + 1) → Fin 4 := fun _ => if b1 = true then 0 else 1
  let wy : Fin (m0 + 1) → Fin 4 := fun _ => if b0 = true then 0 else 1
  refine ⟨wx, wy, ?_, ?_⟩
  · unfold nodeCovers
    dsimp only
    cases b0
    · simp only [Bool.false_eq_true, iff_false]
      intro hcov
      have h0 := hcov.2 ⟨0, by omega⟩
      dsimp [wy, nodeV] at h0
      by_cases hm : 0 < m0 <;> simp [hm] at h0
    · simp only [iff_true]
      refine ⟨fun i => Fin.elim0 i, fun j => ?_⟩
      dsimp [wy, nodeV]
      by_cases hj : j.1 < m0 <;> simp [hj]
  · unfold nodeCovers
    dsimp only
    cases b1
    · simp only [Bool.false_eq_true, iff_false]
      intro hcov
      have h0 := hcov.1 ⟨0, by omega⟩
      dsimp [wx, nodeU] at h0
      by_cases hm : 0 < m0 <;> simp [hm] at h0
    · simp only [iff_true]
      refine ⟨fun i => ?_, fun j => Fin.elim0 (⟨j.1, by have := j.2; omega⟩ : Fin 0)⟩
      dsimp [wx, nodeU]
      by_cases hi : i.1 < m0 <;> simp [hi]

/-- 每个节点 `nd : DualNode m0` 至少覆盖一个标准零延拓叶对。 -/
theorem dualNode_exists_covered_leaf {m0 : ℕ} (nd : DualNode m0) :
    ∃ wx wy : Fin (m0 + 1) → Fin 4, nodeCovers nd wx wy := by
  let wx (i : Fin (m0 + 1)) : Fin 4 :=
    if h : i.1 < nd.1.1 then nodeU nd.1 nd.2 ⟨i.1, h⟩ else 0
  let wy (j : Fin (m0 + 1)) : Fin 4 :=
    if h : j.1 < m0 + 1 - nd.1.1 then nodeV nd.1 nd.2 ⟨j.1, h⟩ else 0
  refine ⟨wx, wy, fun i => ?_, fun j => ?_⟩
  · simp [wx, i.2]
  · simp [wy, j.2]

/-- 不同节点 `nd1 ≠ nd2` 在叶对集上诱导严格不同的覆盖迹！ -/
theorem dualNode_trace_injective {m0 : ℕ} {nd1 nd2 : DualNode m0}
    (hsame : ∀ wx wy : Fin (m0 + 1) → Fin 4, nodeCovers nd1 wx wy ↔ nodeCovers nd2 wx wy) :
    nd1 = nd2 := by
  rcases nd1 with ⟨k1, s1⟩
  rcases nd2 with ⟨k2, s2⟩
  -- 先证层号相等 k1 = k2
  have hk_eq : k1 = k2 := by
    by_contra hkne
    have hk_val_ne : k1.1 ≠ k2.1 := fun h => hkne (Fin.ext h)
    have sep_lt : ∀ (a b : DualNode m0), a.1.1 < b.1.1 →
        ¬ (∀ wx wy, nodeCovers a wx wy ↔ nodeCovers b wx wy) := by
      intro a b hlt hall
      have ha_lt_d : a.1.1 < m0 + 1 := by have := b.1.2; omega
      let badDigit : Fin 4 := if nodeU b.1 b.2 ⟨a.1.1, hlt⟩ = 0 then 1 else 0
      let wx (i : Fin (m0 + 1)) : Fin 4 :=
        if h : i.1 < a.1.1 then nodeU a.1 a.2 ⟨i.1, h⟩ else badDigit
      let wy (j : Fin (m0 + 1)) : Fin 4 :=
        if h : j.1 < m0 + 1 - a.1.1 then nodeV a.1 a.2 ⟨j.1, h⟩ else 0
      have hcov_a : nodeCovers a wx wy :=
        ⟨fun i => by simp [wx, i.2], fun j => by simp [wy, j.2]⟩
      have hcov_b := (hall wx wy).mp hcov_a
      have h_at := hcov_b.1 ⟨a.1.1, hlt⟩
      simp only [wx, lt_irrefl, ↓reduceDIte] at h_at
      dsimp [badDigit] at h_at
      split_ifs at h_at with h0
      · rw [h0] at h_at; exact absurd h_at (by decide)
      · exact h0 h_at.symm
    rcases lt_or_gt_of_ne hk_val_ne with hlt | hgt
    · exact sep_lt (k1, s1) (k2, s2) hlt hsame
    · exact sep_lt (k2, s2) (k1, s1) hgt (fun wx wy => (hsame wx wy).symm)
  subst hk_eq
  -- 层号相同时，任取覆盖 (k1, s1) 的叶对必同时覆盖 (k1, s2)，逐坐标比对即得 s1 = s2
  obtain ⟨wx, wy, hcov1⟩ := dualNode_exists_covered_leaf (k1, s1)
  have hcov2 := (hsame wx wy).mp hcov1
  refine Prod.ext rfl (funext fun t => ?_)
  by_cases htk : t.1 < k1.1
  · have e1 := hcov1.1 ⟨t.1, htk⟩
    have e2 := hcov2.1 ⟨t.1, htk⟩
    have eqU : nodeU k1 s1 ⟨t.1, htk⟩ = nodeU k1 s2 ⟨t.1, htk⟩ := e1.symm.trans e2
    simpa [nodeU, t.2] using eqU
  · have hj_lt : m0 - 1 - t.1 < m0 + 1 - k1.1 := by have := t.2; omega
    have e1 := hcov1.2 ⟨m0 - 1 - t.1, hj_lt⟩
    have e2 := hcov2.2 ⟨m0 - 1 - t.1, hj_lt⟩
    have eqV : nodeV k1 s1 ⟨m0 - 1 - t.1, hj_lt⟩ = nodeV k1 s2 ⟨m0 - 1 - t.1, hj_lt⟩ :=
      e1.symm.trans e2
    have hjm : m0 - 1 - t.1 < m0 := by have := t.2; omega
    simp only [nodeV, hjm, ↓reduceDIte] at eqV
    have hidx : (⟨m0 - 1 - (m0 - 1 - t.1), by omega⟩ : Fin m0) = t :=
      Fin.ext (by have := t.2; dsimp; omega)
    simpa [hidx] using eqV

/-! ### 3. 纯有理 Cantor–Clifford 环面嵌入与极点 `p_∞ = (0,0,0,-1)` 球极投影 -/

/-- 四进制四十进位有理参数 `t40Q`（尾偏移 `1 / 26`，取值严格落在 `(0, 1 / 13]`）。 -/
def t40Q : (L : ℕ) → (Fin L → Fin 4) → ℚ
  | 0, _ => 1 / 26
  | L + 1, u => (((u 0).1 : ℚ) + t40Q L (fun i => u i.succ)) / 40

/-- 实数版 `t40R`（恒等于 `(t40Q L u : ℝ)`）。 -/
def t40R : (L : ℕ) → (Fin L → Fin 4) → ℝ
  | 0, _ => 1 / 26
  | L + 1, u => (((u 0).1 : ℝ) + t40R L (fun i => u i.succ)) / 40

private theorem t40Q_coe (L : ℕ) (u : Fin L → Fin 4) : ((t40Q L u : ℚ) : ℝ) = t40R L u := by
  induction L with
  | zero => unfold t40Q t40R; push_cast; rfl
  | succ L ih =>
      unfold t40Q t40R
      push_cast
      rw [ih (fun i => u i.succ)]

private theorem t40R_bounds (L : ℕ) (u : Fin L → Fin 4) :
    0 < t40R L u ∧ t40R L u ≤ 1 / 13 := by
  induction L with
  | zero => unfold t40R; constructor <;> norm_num
  | succ L ih =>
      unfold t40R
      obtain ⟨hpos, hle⟩ := ih (fun i => u i.succ)
      have hu0_nn : (0 : ℝ) ≤ ((u 0).1 : ℝ) := Nat.cast_nonneg _
      have hu0_le : ((u 0).1 : ℝ) ≤ 3 := by exact_mod_cast (show (u 0).1 ≤ 3 by omega)
      exact ⟨by positivity, by linarith⟩

def r40Q (k : ℕ) : ℚ := (1 / 26 : ℚ) * ((1 / 40 : ℚ) ^ k)
def r40R (k : ℕ) : ℝ := (1 / 26 : ℝ) * ((1 / 40 : ℝ) ^ k)

private theorem r40Q_coe (k : ℕ) : ((r40Q k : ℚ) : ℝ) = r40R k := by
  unfold r40Q r40R; push_cast; rfl

private theorem r40R_pos (k : ℕ) : 0 < r40R k := by unfold r40R; positivity

private theorem t40R_prefix_match :
    ∀ (k L : ℕ) (_hkL : k ≤ L) (w : Fin L → Fin 4) (u : Fin k → Fin 4),
      (∀ i : Fin k, w ⟨i.1, by omega⟩ = u i) →
      |t40R L w - t40R k u| ≤ r40R k
  | 0, L, _, w, u, _ => by
      have h0 : t40R 0 u = 1 / 26 := rfl
      obtain ⟨b1, b2⟩ := t40R_bounds L w
      unfold r40R
      rw [h0, pow_zero, mul_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  | k + 1, 0, hkL, _, _, _ => absurd hkL (by omega)
  | k + 1, L + 1, hkL, w, u, heq => by
      unfold t40R
      have h0 : w 0 = u 0 := heq 0
      have htail : ∀ i : Fin k, w (Fin.succ ⟨i.1, by omega⟩) = u i.succ := fun i => by
        simpa using heq i.succ
      have ih := t40R_prefix_match k L (by omega) (fun j => w j.succ) (fun j => u j.succ) htail
      have hdiff : (((w 0).1 : ℝ) + t40R L (fun j => w j.succ)) / 40 -
          (((u 0).1 : ℝ) + t40R k (fun j => u j.succ)) / 40 =
          (t40R L (fun j => w j.succ) - t40R k (fun j => u j.succ)) / 40 := by
        rw [h0]; ring
      rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 40)]
      unfold r40R at ih ⊢
      rw [pow_succ]
      linarith

private theorem t40R_prefix_mismatch :
    ∀ (k L : ℕ) (_hkL : k ≤ L) (w : Fin L → Fin 4) (u : Fin k → Fin 4),
      ¬ (∀ i : Fin k, w ⟨i.1, by omega⟩ = u i) →
      24 * r40R k ≤ |t40R L w - t40R k u|
  | 0, _, _, _, _, hnot => False.elim (hnot fun i => Fin.elim0 i)
  | k + 1, 0, hkL, _, _, _ => absurd hkL (by omega)
  | k + 1, L + 1, hkL, w, u, hnot => by
      unfold t40R
      by_cases h0 : w 0 = u 0
      · have htail_not : ¬ (∀ i : Fin k, (fun j : Fin L => w j.succ) ⟨i.1, by omega⟩ = u i.succ) := by
          intro hall; apply hnot; intro i
          cases i using Fin.cases with
          | zero => exact h0
          | succ j => exact hall j
        have ih := t40R_prefix_mismatch k L (by omega) (fun j => w j.succ) (fun j => u j.succ) htail_not
        have hdiff : (((w 0).1 : ℝ) + t40R L (fun j => w j.succ)) / 40 -
            (((u 0).1 : ℝ) + t40R k (fun j => u j.succ)) / 40 =
            (t40R L (fun j => w j.succ) - t40R k (fun j => u j.succ)) / 40 := by
          rw [h0]; ring
        rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 40)]
        unfold r40R at ih ⊢
        rw [pow_succ]
        linarith
      · have hval_ne : (w 0).1 ≠ (u 0).1 := fun h => h0 (Fin.ext h)
        obtain ⟨tw1, tw2⟩ := t40R_bounds L (fun j => w j.succ)
        obtain ⟨tu1, tu2⟩ := t40R_bounds k (fun j => u j.succ)
        have hpow_le1 : ((1 / 40 : ℝ) ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hr_step : r40R (k + 1) ≤ (1 / 26 : ℝ) * (1 / 40 : ℝ) := by
          unfold r40R; rw [pow_succ]; nlinarith
        have hdiff_ge : 12 / (13 * 40 : ℝ) ≤
            |(((w 0).1 : ℝ) + t40R L (fun j => w j.succ)) / 40 -
              (((u 0).1 : ℝ) + t40R k (fun j => u j.succ)) / 40| := by
          rcases lt_or_gt_of_ne hval_ne with hlt | hgt
          · have h1 : ((w 0).1 : ℝ) + 1 ≤ ((u 0).1 : ℝ) := by exact_mod_cast hlt
            rw [abs_of_nonpos (by linarith)]
            linarith
          · have h1 : ((u 0).1 : ℝ) + 1 ≤ ((w 0).1 : ℝ) := by exact_mod_cast hgt
            rw [abs_of_nonneg (by linarith)]
            linarith
        linarith

/-- 有理圆周参数化 `circQ(t) = ((1 - t²)/(1 + t²), 2t/(1 + t²))`。 -/
def circQ (t : ℚ) : ℚ × ℚ := ((1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2))
def circR (t : ℝ) : ℝ × ℝ := ((1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2))

private theorem circQ_coe (t : ℚ) : (((circQ t).1 : ℝ), ((circQ t).2 : ℝ)) = circR (t : ℝ) := by
  unfold circQ circR; push_cast; rfl

private theorem circR_unit (t : ℝ) : (circR t).1 ^ 2 + (circR t).2 ^ 2 = 1 := by
  unfold circR
  have h : (1 + t ^ 2) ≠ 0 := by positivity
  field_simp [h]; ring

private theorem circR_chord_deficit (t mu : ℝ) :
    1 - ((circR t).1 * (circR mu).1 + (circR t).2 * (circR mu).2) =
      2 * (t - mu) ^ 2 / ((1 + t ^ 2) * (1 + mu ^ 2)) := by
  unfold circR
  have ht : (1 + t ^ 2) ≠ 0 := by positivity
  have hm : (1 + mu ^ 2) ≠ 0 := by positivity
  field_simp [ht, hm]; ring

private theorem chord_deficit_le_of_match {t mu r : ℝ}
    (_ht0 : 0 ≤ t) (_hmu0 : 0 ≤ mu) (_hr : 0 ≤ r) (hmatch : |t - mu| ≤ r) :
    1 - ((circR t).1 * (circR mu).1 + (circR t).2 * (circR mu).2) ≤ 2 * r ^ 2 := by
  rw [circR_chord_deficit]
  obtain ⟨h1, h2⟩ := abs_le.mp hmatch
  have hsq : (t - mu) ^ 2 ≤ r ^ 2 := by nlinarith
  have hden : (1 : ℝ) ≤ (1 + t ^ 2) * (1 + mu ^ 2) := by nlinarith [sq_nonneg t, sq_nonneg mu]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private theorem chord_deficit_gt_of_mismatch {t mu r : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 13) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1 / 13)
    (hr : 0 < r) (hmis : 24 * r ≤ |t - mu|) :
    1100 * r ^ 2 < 1 - ((circR t).1 * (circR mu).1 + (circR t).2 * (circR mu).2) := by
  rw [circR_chord_deficit]
  have hsq : (24 * r) ^ 2 ≤ (t - mu) ^ 2 := by
    rcases le_abs.mp hmis with h1 | h2 <;> nlinarith
  have ht_sq : t ^ 2 ≤ (1 / 13 : ℝ) ^ 2 := by nlinarith
  have hmu_sq : mu ^ 2 ≤ (1 / 13 : ℝ) ^ 2 := by nlinarith
  have hden_le : (1 + t ^ 2) * (1 + mu ^ 2) ≤ (170 / 169 : ℝ) ^ 2 := by nlinarith
  have hden_pos : 0 < (1 + t ^ 2) * (1 + mu ^ 2) := by positivity
  rw [lt_div_iff₀ hden_pos]
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  nlinarith

/-- 有理 Clifford 环面嵌入 `P(w_x, w_y) ∈ 𝕊³ ∩ ℚ⁴` 及其球极投影查询点 `q(w_x, w_y) ∈ ℚ³`。 -/
def cliffordPtQ {m0 : ℕ} (wx wy : Fin (m0 + 1) → Fin 4) : ℚ × ℚ × ℚ × ℚ :=
  let cx := circQ (t40Q (m0 + 1) wx)
  let cy := circQ (t40Q (m0 + 1) wy)
  ((8 / 17) * cx.1, (8 / 17) * cx.2, (15 / 17) * cy.1, (15 / 17) * cy.2)

def dualQueryQ {m0 : ℕ} (wx wy : Fin (m0 + 1) → Fin 4) : ℚ × ℚ × ℚ :=
  let P := cliffordPtQ wx wy
  (P.1 / (1 + P.2.2.2), P.2.1 / (1 + P.2.2.2), P.2.2.1 / (1 + P.2.2.2))

def dualQueryReal {m0 : ℕ} (wx wy : Fin (m0 + 1) → Fin 4) : ℝ × ℝ × ℝ :=
  let q := dualQueryQ wx wy
  ((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ))

/-- 节点 `nd : DualNode m0` 的四维球冠泛函向量 `capVecQ nd ∈ ℚ⁴` 及有理球心与半径平方。 -/
def capVecQ {m0 : ℕ} (nd : DualNode m0) : ℚ × ℚ × ℚ × ℚ :=
  let k := nd.1.1
  let d := m0 + 1
  let wu : ℚ := 1 / (r40Q k) ^ 2
  let wv : ℚ := 1 / (r40Q (d - k)) ^ 2
  let B : ℚ := wu + wv - 10
  let cu := circQ (t40Q k (nodeU nd.1 nd.2))
  let cv := circQ (t40Q (d - k) (nodeV nd.1 nd.2))
  ((wu / ((8 / 17) * B)) * cu.1,
   (wu / ((8 / 17) * B)) * cu.2,
   (wv / ((15 / 17) * B)) * cv.1,
   (wv / ((15 / 17) * B)) * cv.2)

def dualBallCenterQ {m0 : ℕ} (nd : DualNode m0) : ℚ × ℚ × ℚ :=
  let U := capVecQ nd
  (U.1 / (1 + U.2.2.2), U.2.1 / (1 + U.2.2.2), U.2.2.1 / (1 + U.2.2.2))

def dualBallRSqQ {m0 : ℕ} (nd : DualNode m0) : ℚ :=
  let U := capVecQ nd
  (U.1 ^ 2 + U.2.1 ^ 2 + U.2.2.1 ^ 2 + U.2.2.2 ^ 2 - 1) / (1 + U.2.2.2) ^ 2

private theorem cliffordPt_unit_and_pos {m0 : ℕ} (wx wy : Fin (m0 + 1) → Fin 4) :
    let P := cliffordPtQ wx wy
    (P.1 : ℝ) ^ 2 + (P.2.1 : ℝ) ^ 2 + (P.2.2.1 : ℝ) ^ 2 + (P.2.2.2 : ℝ) ^ 2 = 1 ∧
    0 < 1 + (P.2.2.2 : ℝ) := by
  dsimp only [cliffordPtQ]
  refine ⟨?_, ?_⟩
  · unfold circQ
    push_cast
    rw [t40Q_coe, t40Q_coe]
    have hx := circR_unit (t40R (m0 + 1) wx)
    have hy := circR_unit (t40R (m0 + 1) wy)
    unfold circR at hx hy
    nlinarith
  · unfold circQ
    push_cast
    rw [t40Q_coe]
    obtain ⟨hty_pos, _⟩ := t40R_bounds (m0 + 1) wy
    have : 0 < 2 * t40R (m0 + 1) wy / (1 + t40R (m0 + 1) wy ^ 2) := by positivity
    linarith

private theorem capVec_dot_and_bounds {m0 : ℕ} (nd : DualNode m0)
    (wx wy : Fin (m0 + 1) → Fin 4) :
    let U := capVecQ nd
    let P := cliffordPtQ wx wy
    let dot : ℝ := (U.1 : ℝ) * (P.1 : ℝ) + (U.2.1 : ℝ) * (P.2.1 : ℝ) +
      (U.2.2.1 : ℝ) * (P.2.2.1 : ℝ) + (U.2.2.2 : ℝ) * (P.2.2.2 : ℝ)
    0 < 1 + (U.2.2.2 : ℝ) ∧
    (nodeCovers nd wx wy → 1 < dot) ∧
    (¬ nodeCovers nd wx wy → dot < 1) := by
  dsimp only
  let k := nd.1.1
  let d := m0 + 1
  have hk_le_d : k ≤ d := by have := nd.1.2; dsimp [k, d]; omega
  let wu : ℝ := 1 / (r40R k) ^ 2
  let wv : ℝ := 1 / (r40R (d - k)) ^ 2
  let B : ℝ := wu + wv - 10
  have hrk_pos : 0 < r40R k := r40R_pos k
  have hrd_pos : 0 < r40R (d - k) := r40R_pos (d - k)
  have hrk_le : r40R k ≤ 1 / 26 := by
    unfold r40R
    have : ((1 / 40 : ℝ) ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hrd_le : r40R (d - k) ≤ 1 / 26 := by
    unfold r40R
    have : ((1 / 40 : ℝ) ^ (d - k)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hwu_ge : 676 ≤ wu := by
    dsimp [wu]
    rw [le_div_iff₀ (sq_pos_of_pos hrk_pos)]
    nlinarith
  have hwv_ge : 676 ≤ wv := by
    dsimp [wv]
    rw [le_div_iff₀ (sq_pos_of_pos hrd_pos)]
    nlinarith
  have hB_pos : 0 < B := by dsimp [B]; linarith
  -- 验证 1 + U4 > 0
  have hU4_pos : 0 < 1 + ((capVecQ nd).2.2.2 : ℝ) := by
    dsimp only [capVecQ, circQ]
    push_cast
    rw [r40Q_coe, r40Q_coe, t40Q_coe]
    change 0 < 1 + wv / (15 / 17 * B) * (2 * t40R (d - k) (nodeV nd.1 nd.2) /
      (1 + t40R (d - k) (nodeV nd.1 nd.2) ^ 2))
    obtain ⟨htv_pos, _⟩ := t40R_bounds (d - k) (nodeV nd.1 nd.2)
    have hterm : 0 < wv / (15 / 17 * B) * (2 * t40R (d - k) (nodeV nd.1 nd.2) /
        (1 + t40R (d - k) (nodeV nd.1 nd.2) ^ 2)) := by positivity
    linarith
  -- 计算 B * (dot - 1) = 10 - wu * defU - wv * defV
  let tx := t40R d wx
  let ty := t40R d wy
  let muu := t40R k (nodeU nd.1 nd.2)
  let muv := t40R (d - k) (nodeV nd.1 nd.2)
  let defU : ℝ := 1 - ((circR tx).1 * (circR muu).1 + (circR tx).2 * (circR muu).2)
  let defV : ℝ := 1 - ((circR ty).1 * (circR muv).1 + (circR ty).2 * (circR muv).2)
  have hdot_id :
      B * (((capVecQ nd).1 : ℝ) * ((cliffordPtQ wx wy).1 : ℝ) +
           ((capVecQ nd).2.1 : ℝ) * ((cliffordPtQ wx wy).2.1 : ℝ) +
           ((capVecQ nd).2.2.1 : ℝ) * ((cliffordPtQ wx wy).2.2.1 : ℝ) +
           ((capVecQ nd).2.2.2 : ℝ) * ((cliffordPtQ wx wy).2.2.2 : ℝ) - 1) =
        10 - wu * defU - wv * defV := by
    dsimp only [capVecQ, cliffordPtQ, circQ]
    push_cast
    rw [r40Q_coe, r40Q_coe, t40Q_coe, t40Q_coe, t40Q_coe, t40Q_coe]
    change B * ((wu / (8 / 17 * B) * (circR muu).1) * (8 / 17 * (circR tx).1) +
      (wu / (8 / 17 * B) * (circR muu).2) * (8 / 17 * (circR tx).2) +
      (wv / (15 / 17 * B) * (circR muv).1) * (15 / 17 * (circR ty).1) +
      (wv / (15 / 17 * B) * (circR muv).2) * (15 / 17 * (circR ty).2) - 1) =
      10 - wu * defU - wv * defV
    dsimp only [defU, defV]
    have hB_ne : B ≠ 0 := hB_pos.ne'
    have hB_def : B = wu + wv - 10 := rfl
    field_simp [hB_ne]
    rw [hB_def]; ring
  have hdefU_nn : 0 ≤ defU := by
    dsimp [defU]; rw [circR_chord_deficit]; positivity
  have hdefV_nn : 0 ≤ defV := by
    dsimp [defV]; rw [circR_chord_deficit]; positivity
  obtain ⟨htx0, htx1⟩ := t40R_bounds d wx
  obtain ⟨hty0, hty1⟩ := t40R_bounds d wy
  obtain ⟨hmuu0, hmuu1⟩ := t40R_bounds k (nodeU nd.1 nd.2)
  obtain ⟨hmuv0, hmuv1⟩ := t40R_bounds (d - k) (nodeV nd.1 nd.2)
  refine ⟨hU4_pos, ?_, ?_⟩
  · intro ⟨hcovU, hcovV⟩
    have hmU := t40R_prefix_match k d hk_le_d wx (nodeU nd.1 nd.2) hcovU
    have hmV := t40R_prefix_match (d - k) d (by omega) wy (nodeV nd.1 nd.2) hcovV
    have hdU_le : defU ≤ 2 * (r40R k) ^ 2 :=
      chord_deficit_le_of_match htx0.le hmuu0.le hrk_pos.le hmU
    have hdV_le : defV ≤ 2 * (r40R (d - k)) ^ 2 :=
      chord_deficit_le_of_match hty0.le hmuv0.le hrd_pos.le hmV
    have hwu_prod : wu * defU ≤ 2 := by
      calc wu * defU ≤ (1 / (r40R k) ^ 2) * (2 * (r40R k) ^ 2) :=
            mul_le_mul_of_nonneg_left hdU_le (by positivity)
        _ = 2 := by field_simp [hrk_pos.ne']
    have hwv_prod : wv * defV ≤ 2 := by
      calc wv * defV ≤ (1 / (r40R (d - k)) ^ 2) * (2 * (r40R (d - k)) ^ 2) :=
            mul_le_mul_of_nonneg_left hdV_le (by positivity)
        _ = 2 := by field_simp [hrd_pos.ne']
    have hB_mul_pos : 0 < B * (((capVecQ nd).1 : ℝ) * ((cliffordPtQ wx wy).1 : ℝ) +
        ((capVecQ nd).2.1 : ℝ) * ((cliffordPtQ wx wy).2.1 : ℝ) +
        ((capVecQ nd).2.2.1 : ℝ) * ((cliffordPtQ wx wy).2.2.1 : ℝ) +
        ((capVecQ nd).2.2.2 : ℝ) * ((cliffordPtQ wx wy).2.2.2 : ℝ) - 1) := by
      rw [hdot_id]; linarith
    nlinarith
  · intro hnot_cov
    unfold nodeCovers at hnot_cov
    have hor : ¬ (∀ i : Fin k, wx ⟨i.1, by omega⟩ = nodeU nd.1 nd.2 i) ∨
        ¬ (∀ j : Fin (d - k), wy ⟨j.1, by omega⟩ = nodeV nd.1 nd.2 j) := by
      by_contra! hboth; exact hnot_cov hboth
    have hsum_gt : 1100 < wu * defU + wv * defV := by
      rcases hor with hnotU | hnotV
      · have hmisU := t40R_prefix_mismatch k d hk_le_d wx (nodeU nd.1 nd.2) hnotU
        have hdU_gt : 1100 * (r40R k) ^ 2 < defU :=
          chord_deficit_gt_of_mismatch htx0.le htx1 hmuu0.le hmuu1 hrk_pos hmisU
        have hwu_gt : 1100 < wu * defU := by
          calc (1100 : ℝ) = (1 / (r40R k) ^ 2) * (1100 * (r40R k) ^ 2) := by
                field_simp [hrk_pos.ne']
            _ < wu * defU := mul_lt_mul_of_pos_left hdU_gt (by positivity)
        have hwv_nn : 0 ≤ wv * defV := mul_nonneg (by positivity) hdefV_nn
        linarith
      · have hmisV := t40R_prefix_mismatch (d - k) d (by omega) wy (nodeV nd.1 nd.2) hnotV
        have hdV_gt : 1100 * (r40R (d - k)) ^ 2 < defV :=
          chord_deficit_gt_of_mismatch hty0.le hty1 hmuv0.le hmuv1 hrd_pos hmisV
        have hwv_gt : 1100 < wv * defV := by
          calc (1100 : ℝ) = (1 / (r40R (d - k)) ^ 2) * (1100 * (r40R (d - k)) ^ 2) := by
                field_simp [hrd_pos.ne']
            _ < wv * defV := mul_lt_mul_of_pos_left hdV_gt (by positivity)
        have hwu_nn : 0 ≤ wu * defU := mul_nonneg (by positivity) hdefU_nn
        linarith
    have hB_mul_neg : B * (((capVecQ nd).1 : ℝ) * ((cliffordPtQ wx wy).1 : ℝ) +
        ((capVecQ nd).2.1 : ℝ) * ((cliffordPtQ wx wy).2.1 : ℝ) +
        ((capVecQ nd).2.2.1 : ℝ) * ((cliffordPtQ wx wy).2.2.1 : ℝ) +
        ((capVecQ nd).2.2.2 : ℝ) * ((cliffordPtQ wx wy).2.2.2 : ℝ) - 1) < 0 := by
      rw [hdot_id]; linarith
    nlinarith

theorem dualBallRSqQ_pos {m0 : ℕ} (nd : DualNode m0) :
    0 < (dualBallRSqQ nd : ℝ) := by
  obtain ⟨wx, wy, hcov⟩ := dualNode_exists_covered_leaf nd
  obtain ⟨hP_unit, _⟩ := cliffordPt_unit_and_pos wx wy
  obtain ⟨hU4_pos, hcov_gt1, _⟩ := capVec_dot_and_bounds nd wx wy
  have hdot_gt1 := hcov_gt1 hcov
  let U := capVecQ nd
  let P := cliffordPtQ wx wy
  -- 四维 Lagrange 恒等式导出 ‖U‖² ≥ ⟨U, P⟩² > 1
  have hlagrange :
      ((U.1 : ℝ) ^ 2 + (U.2.1 : ℝ) ^ 2 + (U.2.2.1 : ℝ) ^ 2 + (U.2.2.2 : ℝ) ^ 2) *
        ((P.1 : ℝ) ^ 2 + (P.2.1 : ℝ) ^ 2 + (P.2.2.1 : ℝ) ^ 2 + (P.2.2.2 : ℝ) ^ 2) -
      ((U.1 : ℝ) * (P.1 : ℝ) + (U.2.1 : ℝ) * (P.2.1 : ℝ) +
        (U.2.2.1 : ℝ) * (P.2.2.1 : ℝ) + (U.2.2.2 : ℝ) * (P.2.2.2 : ℝ)) ^ 2 =
      ((U.1 : ℝ) * (P.2.1 : ℝ) - (U.2.1 : ℝ) * (P.1 : ℝ)) ^ 2 +
      ((U.1 : ℝ) * (P.2.2.1 : ℝ) - (U.2.2.1 : ℝ) * (P.1 : ℝ)) ^ 2 +
      ((U.1 : ℝ) * (P.2.2.2 : ℝ) - (U.2.2.2 : ℝ) * (P.1 : ℝ)) ^ 2 +
      ((U.2.1 : ℝ) * (P.2.2.1 : ℝ) - (U.2.2.1 : ℝ) * (P.2.1 : ℝ)) ^ 2 +
      ((U.2.1 : ℝ) * (P.2.2.2 : ℝ) - (U.2.2.2 : ℝ) * (P.2.1 : ℝ)) ^ 2 +
      ((U.2.2.1 : ℝ) * (P.2.2.2 : ℝ) - (U.2.2.2 : ℝ) * (P.2.2.1 : ℝ)) ^ 2 := by
    ring
  have hUnorm_gt1 : 1 < (U.1 : ℝ) ^ 2 + (U.2.1 : ℝ) ^ 2 + (U.2.2.1 : ℝ) ^ 2 + (U.2.2.2 : ℝ) ^ 2 := by
    rw [hP_unit, mul_one] at hlagrange
    nlinarith [sq_nonneg ((U.1 : ℝ) * (P.2.1 : ℝ) - (U.2.1 : ℝ) * (P.1 : ℝ)),
               sq_nonneg ((U.1 : ℝ) * (P.2.2.1 : ℝ) - (U.2.2.1 : ℝ) * (P.1 : ℝ)),
               sq_nonneg ((U.1 : ℝ) * (P.2.2.2 : ℝ) - (U.2.2.2 : ℝ) * (P.1 : ℝ)),
               sq_nonneg ((U.2.1 : ℝ) * (P.2.2.1 : ℝ) - (U.2.2.1 : ℝ) * (P.2.1 : ℝ)),
               sq_nonneg ((U.2.1 : ℝ) * (P.2.2.2 : ℝ) - (U.2.2.2 : ℝ) * (P.2.1 : ℝ)),
               sq_nonneg ((U.2.2.1 : ℝ) * (P.2.2.2 : ℝ) - (U.2.2.2 : ℝ) * (P.2.2.1 : ℝ))]
  unfold dualBallRSqQ
  push_cast
  exact div_pos (by dsimp [U] at hUnorm_gt1; linarith) (sq_pos_of_pos hU4_pos)

/-- 节点 `nd : DualNode m0` 经球极投影生成的有理参数三维有界开球。 -/
def dualBallReal {m0 : ℕ} (nd : DualNode m0) : ContinuousBall3 ℝ :=
  let c := dualBallCenterQ nd
  { cx := (c.1 : ℝ)
    cy := (c.2.1 : ℝ)
    cz := (c.2.2 : ℝ)
    rSq := (dualBallRSqQ nd : ℝ)
    rSq_pos := dualBallRSqQ_pos nd }

/-- **球极投影精确幂恒等式与包含等价引理**：
    `dualBallReal nd` 包含 `dualQueryReal wx wy` 当且仅当 `nodeCovers nd wx wy`（且球面外亦具有严格外边距 `> 0`）！ -/
theorem dualBallReal_contains_iff {m0 : ℕ} (nd : DualNode m0)
    (wx wy : Fin (m0 + 1) → Fin 4) :
    (dualBallReal nd).contains (dualQueryReal wx wy) ↔ nodeCovers nd wx wy := by
  obtain ⟨hP_unit, hP4_pos⟩ := cliffordPt_unit_and_pos wx wy
  obtain ⟨hU4_pos, hcov_gt1, hnot_lt1⟩ := capVec_dot_and_bounds nd wx wy
  let U := capVecQ nd
  let P := cliffordPtQ wx wy
  have hpower_id :
      ((dualQueryReal wx wy).1 - (dualBallReal nd).cx) ^ 2 +
      ((dualQueryReal wx wy).2.1 - (dualBallReal nd).cy) ^ 2 +
      ((dualQueryReal wx wy).2.2 - (dualBallReal nd).cz) ^ 2 - (dualBallReal nd).rSq =
      2 * (1 - ((U.1 : ℝ) * (P.1 : ℝ) + (U.2.1 : ℝ) * (P.2.1 : ℝ) +
                (U.2.2.1 : ℝ) * (P.2.2.1 : ℝ) + (U.2.2.2 : ℝ) * (P.2.2.2 : ℝ))) /
        ((1 + (P.2.2.2 : ℝ)) * (1 + (U.2.2.2 : ℝ))) := by
    dsimp only [dualQueryReal, dualQueryQ, dualBallReal, dualBallCenterQ, dualBallRSqQ]
    push_cast
    change ((P.1 : ℝ) / (1 + (P.2.2.2 : ℝ)) - (U.1 : ℝ) / (1 + (U.2.2.2 : ℝ))) ^ 2 +
      ((P.2.1 : ℝ) / (1 + (P.2.2.2 : ℝ)) - (U.2.1 : ℝ) / (1 + (U.2.2.2 : ℝ))) ^ 2 +
      ((P.2.2.1 : ℝ) / (1 + (P.2.2.2 : ℝ)) - (U.2.2.1 : ℝ) / (1 + (U.2.2.2 : ℝ))) ^ 2 -
      ((U.1 : ℝ) ^ 2 + (U.2.1 : ℝ) ^ 2 + (U.2.2.1 : ℝ) ^ 2 + (U.2.2.2 : ℝ) ^ 2 - 1) /
        (1 + (U.2.2.2 : ℝ)) ^ 2 = _
    have hp_ne : 1 + (P.2.2.2 : ℝ) ≠ 0 := hP4_pos.ne'
    have hu_ne : 1 + (U.2.2.2 : ℝ) ≠ 0 := hU4_pos.ne'
    field_simp [hp_ne, hu_ne]
    nlinarith [hP_unit]
  unfold ContinuousBall3.contains
  have h_pow_expand :
      ((dualQueryReal wx wy).1 - (dualBallReal nd).cx) * ((dualQueryReal wx wy).1 - (dualBallReal nd).cx) +
      ((dualQueryReal wx wy).2.1 - (dualBallReal nd).cy) * ((dualQueryReal wx wy).2.1 - (dualBallReal nd).cy) +
      ((dualQueryReal wx wy).2.2 - (dualBallReal nd).cz) * ((dualQueryReal wx wy).2.2 - (dualBallReal nd).cz) <
      (dualBallReal nd).rSq ↔
      ((dualQueryReal wx wy).1 - (dualBallReal nd).cx) ^ 2 +
      ((dualQueryReal wx wy).2.1 - (dualBallReal nd).cy) ^ 2 +
      ((dualQueryReal wx wy).2.2 - (dualBallReal nd).cz) ^ 2 - (dualBallReal nd).rSq < 0 := by
    constructor <;> intro h <;> nlinarith
  rw [h_pow_expand, hpower_id]
  have hden_pos : 0 < (1 + (P.2.2.2 : ℝ)) * (1 + (U.2.2.2 : ℝ)) := mul_pos hP4_pos hU4_pos
  rw [div_lt_iff₀ hden_pos, zero_mul]
  constructor
  · intro hlt
    by_contra hnc
    have hdot := hnot_lt1 hnc
    linarith
  · intro hcov
    have hdot := hcov_gt1 hcov
    linarith

/-- 球极投影幂恒等式辅助引理。 -/
private theorem ballPower_dualBallReal_eq {m0 : ℕ} (nd : DualNode m0)
    (wx wy : Fin (m0 + 1) → Fin 4) :
    let U := capVecQ nd
    let P := cliffordPtQ wx wy
    ballPower (dualBallReal nd) (dualQueryReal wx wy) =
      2 * (1 - ((U.1 : ℝ) * (P.1 : ℝ) + (U.2.1 : ℝ) * (P.2.1 : ℝ) +
                (U.2.2.1 : ℝ) * (P.2.2.1 : ℝ) + (U.2.2.2 : ℝ) * (P.2.2.2 : ℝ))) /
        ((1 + (P.2.2.2 : ℝ)) * (1 + (U.2.2.2 : ℝ))) := by
  dsimp only
  obtain ⟨hP_unit, hP4_pos⟩ := cliffordPt_unit_and_pos wx wy
  obtain ⟨hU4_pos, _, _⟩ := capVec_dot_and_bounds nd wx wy
  dsimp only [ballPower, dualQueryReal, dualQueryQ, dualBallReal, dualBallCenterQ, dualBallRSqQ]
  push_cast
  change (((cliffordPtQ wx wy).1 : ℝ) / (1 + ((cliffordPtQ wx wy).2.2.2 : ℝ)) -
            ((capVecQ nd).1 : ℝ) / (1 + ((capVecQ nd).2.2.2 : ℝ))) ^ 2 +
    (((cliffordPtQ wx wy).2.1 : ℝ) / (1 + ((cliffordPtQ wx wy).2.2.2 : ℝ)) -
            ((capVecQ nd).2.1 : ℝ) / (1 + ((capVecQ nd).2.2.2 : ℝ))) ^ 2 +
    (((cliffordPtQ wx wy).2.2.1 : ℝ) / (1 + ((cliffordPtQ wx wy).2.2.2 : ℝ)) -
            ((capVecQ nd).2.2.1 : ℝ) / (1 + ((capVecQ nd).2.2.2 : ℝ))) ^ 2 -
    (((capVecQ nd).1 : ℝ) ^ 2 + ((capVecQ nd).2.1 : ℝ) ^ 2 +
      ((capVecQ nd).2.2.1 : ℝ) ^ 2 + ((capVecQ nd).2.2.2 : ℝ) ^ 2 - 1) /
      (1 + ((capVecQ nd).2.2.2 : ℝ)) ^ 2 = _
  have hp_ne : 1 + ((cliffordPtQ wx wy).2.2.2 : ℝ) ≠ 0 := hP4_pos.ne'
  have hu_ne : 1 + ((capVecQ nd).2.2.2 : ℝ) ≠ 0 := hU4_pos.ne'
  field_simp [hp_ne, hu_ne]
  nlinarith only [hP_unit, hU4_pos]

/-- 球外点的严格球面排除（显式正有理下界版）：
    当 `¬ nodeCovers nd wx wy` 时，`ballPower` 严格大于显式正有理数 `(r40Q (m0 + 1))² / 8`！ -/
theorem dualBallReal_strict_outside_margin {m0 : ℕ} (nd : DualNode m0)
    (wx wy : Fin (m0 + 1) → Fin 4) (hnc : ¬ nodeCovers nd wx wy) :
    (((r40Q (m0 + 1)) ^ 2 / 8 : ℚ) : ℝ) <
      ballPower (dualBallReal nd) (dualQueryReal wx wy) := by
  obtain ⟨hP_unit, hP4_pos⟩ := cliffordPt_unit_and_pos wx wy
  let k := nd.1.1
  let d := m0 + 1
  have hk_le_d : k ≤ d := by have := nd.1.2; dsimp [k, d]; omega
  let wu : ℝ := 1 / (r40R k) ^ 2
  let wv : ℝ := 1 / (r40R (d - k)) ^ 2
  let B : ℝ := wu + wv - 10
  have hrk_pos : 0 < r40R k := r40R_pos k
  have hrd_pos : 0 < r40R (d - k) := r40R_pos (d - k)
  have hr_d_pos : 0 < r40R d := r40R_pos d
  have hr_d_le_k : r40R d ≤ r40R k := by
    unfold r40R
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le_d) (by norm_num)
  have hr_d_le_dk : r40R d ≤ r40R (d - k) := by
    unfold r40R
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le d k)) (by norm_num)
  have hwu_le : wu ≤ 1 / (r40R d) ^ 2 := by
    dsimp [wu]
    rw [div_le_div_iff₀ (sq_pos_of_pos hrk_pos) (sq_pos_of_pos hr_d_pos)]
    nlinarith
  have hwv_le : wv ≤ 1 / (r40R d) ^ 2 := by
    dsimp [wv]
    rw [div_le_div_iff₀ (sq_pos_of_pos hrd_pos) (sq_pos_of_pos hr_d_pos)]
    nlinarith
  have hrk_le : r40R k ≤ 1 / 26 := by
    unfold r40R
    have : ((1 / 40 : ℝ) ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hrd_le : r40R (d - k) ≤ 1 / 26 := by
    unfold r40R
    have : ((1 / 40 : ℝ) ^ (d - k)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hwu_ge : 676 ≤ wu := by
    dsimp [wu]; rw [le_div_iff₀ (sq_pos_of_pos hrk_pos)]; nlinarith
  have hwv_ge : 676 ≤ wv := by
    dsimp [wv]; rw [le_div_iff₀ (sq_pos_of_pos hrd_pos)]; nlinarith
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hB_lt : B * (r40R d) ^ 2 < 2 := by
    have hB_def : B = wu + wv - 10 := rfl
    have hB_sum : B < 1 / (r40R d) ^ 2 + 1 / (r40R d) ^ 2 := by
      linarith only [hB_def, hwu_le, hwv_le]
    have h2_eq : 1 / (r40R d) ^ 2 + 1 / (r40R d) ^ 2 = 2 / (r40R d) ^ 2 := by ring
    have hB_le : B < 2 / (r40R d) ^ 2 := by linarith only [hB_sum, h2_eq]
    exact (lt_div_iff₀ (sq_pos_of_pos hr_d_pos)).mp hB_le
  let U := capVecQ nd
  let P := cliffordPtQ wx wy
  obtain ⟨hU4_pos, _, _⟩ := capVec_dot_and_bounds nd wx wy
  let tx := t40R d wx
  let ty := t40R d wy
  let muu := t40R k (nodeU nd.1 nd.2)
  let muv := t40R (d - k) (nodeV nd.1 nd.2)
  let defU : ℝ := 1 - ((circR tx).1 * (circR muu).1 + (circR tx).2 * (circR muu).2)
  let defV : ℝ := 1 - ((circR ty).1 * (circR muv).1 + (circR ty).2 * (circR muv).2)
  have hdot_id :
      B * (1 - ((U.1 : ℝ) * (P.1 : ℝ) + (U.2.1 : ℝ) * (P.2.1 : ℝ) +
                (U.2.2.1 : ℝ) * (P.2.2.1 : ℝ) + (U.2.2.2 : ℝ) * (P.2.2.2 : ℝ))) =
        wu * defU + wv * defV - 10 := by
    dsimp only [U, P, capVecQ, cliffordPtQ, circQ]
    push_cast
    rw [r40Q_coe, r40Q_coe, t40Q_coe, t40Q_coe, t40Q_coe, t40Q_coe]
    change B * (1 - ((wu / (8 / 17 * B) * (circR muu).1) * (8 / 17 * (circR tx).1) +
      (wu / (8 / 17 * B) * (circR muu).2) * (8 / 17 * (circR tx).2) +
      (wv / (15 / 17 * B) * (circR muv).1) * (15 / 17 * (circR ty).1) +
      (wv / (15 / 17 * B) * (circR muv).2) * (15 / 17 * (circR ty).2))) =
      wu * defU + wv * defV - 10
    dsimp only [defU, defV]
    have hB_ne : B ≠ 0 := hB_pos.ne'
    have hB_def : B = wu + wv - 10 := rfl
    field_simp [hB_ne]
    rw [hB_def]; ring
  have hdefU_nn : 0 ≤ defU := by dsimp [defU]; rw [circR_chord_deficit]; positivity
  have hdefV_nn : 0 ≤ defV := by dsimp [defV]; rw [circR_chord_deficit]; positivity
  obtain ⟨htx0, htx1⟩ := t40R_bounds d wx
  obtain ⟨hty0, hty1⟩ := t40R_bounds d wy
  obtain ⟨hmuu0, hmuu1⟩ := t40R_bounds k (nodeU nd.1 nd.2)
  obtain ⟨hmuv0, hmuv1⟩ := t40R_bounds (d - k) (nodeV nd.1 nd.2)
  have hor : ¬ (∀ i : Fin k, wx ⟨i.1, by omega⟩ = nodeU nd.1 nd.2 i) ∨
      ¬ (∀ j : Fin (d - k), wy ⟨j.1, by omega⟩ = nodeV nd.1 nd.2 j) := by
    unfold nodeCovers at hnc
    by_contra! hboth; exact hnc hboth
  have hsum_gt : 1100 < wu * defU + wv * defV := by
    rcases hor with hnotU | hnotV
    · have hmisU := t40R_prefix_mismatch k d hk_le_d wx (nodeU nd.1 nd.2) hnotU
      have hdU_gt := chord_deficit_gt_of_mismatch htx0.le htx1 hmuu0.le hmuu1 hrk_pos hmisU
      have hwu_gt : 1100 < wu * defU := by
        calc (1100 : ℝ) = (1 / (r40R k) ^ 2) * (1100 * (r40R k) ^ 2) := by field_simp [hrk_pos.ne']
          _ < wu * defU := mul_lt_mul_of_pos_left hdU_gt (by positivity)
      have hwv_nn : 0 ≤ wv * defV := mul_nonneg (by positivity) hdefV_nn
      linarith
    · have hmisV := t40R_prefix_mismatch (d - k) d (by omega) wy (nodeV nd.1 nd.2) hnotV
      have hdV_gt := chord_deficit_gt_of_mismatch hty0.le hty1 hmuv0.le hmuv1 hrd_pos hmisV
      have hwv_gt : 1100 < wv * defV := by
        calc (1100 : ℝ) = (1 / (r40R (d - k)) ^ 2) * (1100 * (r40R (d - k)) ^ 2) := by
              field_simp [hrd_pos.ne']
          _ < wv * defV := mul_lt_mul_of_pos_left hdV_gt (by positivity)
      have hwu_nn : 0 ≤ wu * defU := mul_nonneg (by positivity) hdefU_nn
      linarith only [hwv_gt, hwu_nn]
  have h1_sub_dot : (r40R d) ^ 2 <
      1 - ((U.1 : ℝ) * (P.1 : ℝ) + (U.2.1 : ℝ) * (P.2.1 : ℝ) +
           (U.2.2.1 : ℝ) * (P.2.2.1 : ℝ) + (U.2.2.2 : ℝ) * (P.2.2.2 : ℝ)) := by
    have hmul : B * (r40R d) ^ 2 <
        B * (1 - ((U.1 : ℝ) * (P.1 : ℝ) + (U.2.1 : ℝ) * (P.2.1 : ℝ) +
                  (U.2.2.1 : ℝ) * (P.2.2.1 : ℝ) + (U.2.2.2 : ℝ) * (P.2.2.2 : ℝ))) := by
      rw [hdot_id]; linarith only [hB_lt, hsum_gt]
    exact lt_of_mul_lt_mul_left hmul hB_pos.le
  have hP4_le2 : 1 + (P.2.2.2 : ℝ) ≤ 2 := by
    nlinarith only [hP_unit, sq_nonneg ((P.1 : ℝ)), sq_nonneg ((P.2.1 : ℝ)),
      sq_nonneg ((P.2.2.1 : ℝ)), sq_nonneg ((P.2.2.2 : ℝ) - 1)]
  have hU4_le3 : 1 + (U.2.2.2 : ℝ) ≤ 3 := by
    have hU4_val : (U.2.2.2 : ℝ) = (wv / ((15 / 17 : ℝ) * B)) * (circR muv).2 := by
      dsimp only [U, capVecQ, circQ, circR]
      push_cast
      rw [r40Q_coe, r40Q_coe, t40Q_coe]
    have hcv_le1 : (circR muv).2 ≤ 1 := by
      nlinarith only [circR_unit muv, sq_nonneg (circR muv).1, sq_nonneg ((circR muv).2 - 1)]
    have hcv_nn : 0 ≤ (circR muv).2 := by
      unfold circR; positivity
    have hratio_le2 : wv / ((15 / 17 : ℝ) * B) ≤ 2 := by
      have hpos15 : (0 : ℝ) < (15 / 17 : ℝ) * B := mul_pos (by norm_num) hB_pos
      rw [div_le_iff₀ hpos15]
      have hB_def : B = wu + wv - 10 := rfl
      linarith only [hwu_ge, hwv_ge, hB_def]
    have hprod_le : (wv / ((15 / 17 : ℝ) * B)) * (circR muv).2 ≤ 2 * 1 :=
      mul_le_mul hratio_le2 hcv_le1 hcv_nn (by norm_num)
    rw [hU4_val]
    linarith only [hprod_le]
  rw [ballPower_dualBallReal_eq nd wx wy]
  push_cast
  rw [r40Q_coe]
  have hden_pos : 0 < (1 + (P.2.2.2 : ℝ)) * (1 + (U.2.2.2 : ℝ)) := mul_pos hP4_pos hU4_pos
  have hden_le6 : (1 + (P.2.2.2 : ℝ)) * (1 + (U.2.2.2 : ℝ)) ≤ 6 := by
    nlinarith only [hP4_pos, hU4_pos, hP4_le2, hU4_le3]
  rw [lt_div_iff₀ hden_pos]
  have hrd2_pos : 0 < (r40R d) ^ 2 := sq_pos_of_pos hr_d_pos
  dsimp [d] at h1_sub_dot hrd2_pos
  nlinarith only [h1_sub_dot, hden_pos, hden_le6, hrd2_pos]

/-- 不同树节点映射为严格不同的三维有界开球。 -/
theorem dualBallReal_injective (m0 : ℕ) :
    Function.Injective (dualBallReal (m0 := m0)) := by
  intro nd1 nd2 heq
  apply dualNode_trace_injective
  intro wx wy
  rw [← dualBallReal_contains_iff nd1 wx wy, ← dualBallReal_contains_iff nd2 wx wy, heq]

/-! ### 4. 定理 1.1(2) 完整形式化：有理三维球实现、VC 维数 `= 2`、重查询 Set Cover `r / 2` 间隙与全尺度对偶下界 -/

/-- **定理 1.1(2)（第一部分：有理球极实现、精确 VC 维数 `= 2` 与重需求 Set Cover `r / 2` 整性间隙主定理）**：
    对任意整数 `r ≥ 2`，记 `d = 3r - 4`、`m = (d + 1) 4^(d - 1)`，存在由 `m` 颗有理球心、有理半径平方组成的
    有界开球族 `𝓑 : Finset (ContinuousBall3 ℝ)` 与有限有理查询点集 `Q ⊂ ℝ³`（满足 `Q ⊂ ℚ³`），使得：
    1. `|𝓑| = m`，且每颗球具有有理球心与有理半径平方，每个 `q ∈ Q` 具有有理三维坐标；
    2. 对偶范围空间 `(𝓑, {𝓑_q : q ∈ Q})` 的精确 VC 维数为 `2`：存在 `2` 颗球被 `Q` 完整打散，且不存在 `3` 颗球被 `Q` 打散；
    3. 在重查询需求集 `Q_r = {q ∈ Q : |𝓑_q| ≥ r}` 上，均匀分数权 `1 / r` 构成总代价 `m / r` 的可行分数覆盖，
       而任意覆盖 `Q_r` 的整数球子集 `C ⊆ 𝓑` 必满足 `m ≤ 2 |C|`（即 `|C| ≥ m / 2`，整性间隙 `≥ r / 2`）！ -/
theorem dual_3d_balls_set_cover_and_vcdim_two (r : ℕ) (hr : 2 ≤ r) :
    let d := 3 * r - 4
    let m := (d + 1) * (4 ^ (d - 1))
    ∃ (𝓑 : Finset (ContinuousBall3 ℝ)) (Q : Finset (ℝ × ℝ × ℝ)),
      𝓑.card = m ∧
      (∀ B ∈ 𝓑, ∃ cx cy cz rSq : ℚ,
        B.cx = (cx : ℝ) ∧ B.cy = (cy : ℝ) ∧ B.cz = (cz : ℝ) ∧ B.rSq = (rSq : ℝ)) ∧
      (∀ q ∈ Q, ∃ qx qy qz : ℚ, q = ((qx : ℝ), (qy : ℝ), (qz : ℝ))) ∧
      (∃ B0 ∈ 𝓑, ∃ B1 ∈ 𝓑, B0 ≠ B1 ∧
        ∀ b0 b1 : Bool, ∃ q ∈ Q,
          (B0.contains q ↔ b0 = true) ∧ (B1.contains q ↔ b1 = true)) ∧
      (¬ ∃ B0 ∈ 𝓑, ∃ B1 ∈ 𝓑, ∃ B2 ∈ 𝓑,
        ∀ b0 b1 b2 : Bool, ∃ q ∈ Q,
          (B0.contains q ↔ b0 = true) ∧ (B1.contains q ↔ b1 = true) ∧
          (B2.contains q ↔ b2 = true)) ∧
      (let Qr := Q.filter (fun q => r ≤ (𝓑.filter (fun B => B.contains q)).card)
       (∀ q ∈ Qr, (1 : ℝ) ≤ ∑ _B ∈ 𝓑.filter (fun B => B.contains q), (1 / (r : ℝ))) ∧
       (∑ _B ∈ 𝓑, (1 / (r : ℝ))) = (m : ℝ) / (r : ℝ) ∧
       (∀ C ⊆ 𝓑, (∀ q ∈ Qr, ∃ B ∈ C, B.contains q) → m ≤ 2 * C.card)) := by
  dsimp only
  let m0 : ℕ := 3 * r - 5
  have hm0_add1 : m0 + 1 = 3 * r - 4 := by dsimp [m0]; omega
  have hm0_add2 : m0 + 2 = (3 * r - 4) + 1 := by dsimp [m0]; omega
  have hd_sub1 : (3 * r - 4) - 1 = m0 := by dsimp [m0]; omega
  let 𝓑 : Finset (ContinuousBall3 ℝ) := (univ : Finset (DualNode m0)).image dualBallReal
  let LeafPair := (Fin (m0 + 1) → Fin 4) × (Fin (m0 + 1) → Fin 4)
  let Q : Finset (ℝ × ℝ × ℝ) := (univ : Finset LeafPair).image (fun p => dualQueryReal p.1 p.2)
  have h_node_card : (univ : Finset (DualNode m0)).card = (3 * r - 4 + 1) * (4 ^ ((3 * r - 4) - 1)) := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
    simp only [Finset.prod_const, card_univ, Fintype.card_fin, hm0_add2, hd_sub1]
  have h𝓑_card : 𝓑.card = (3 * r - 4 + 1) * (4 ^ ((3 * r - 4) - 1)) := by
    dsimp [𝓑]
    rw [card_image_of_injective _ (dualBallReal_injective m0), h_node_card]
  refine ⟨𝓑, Q, h𝓑_card, ?_, ?_, ?_, ?_, ?_⟩
  · -- 有理球心与有理半径平方
    intro B hB
    obtain ⟨nd, _, rfl⟩ := mem_image.mp hB
    exact ⟨(dualBallCenterQ nd).1, (dualBallCenterQ nd).2.1, (dualBallCenterQ nd).2.2,
      dualBallRSqQ nd, rfl, rfl, rfl, rfl⟩
  · -- 有理查询点坐标
    intro q hq
    obtain ⟨p, _, rfl⟩ := mem_image.mp hq
    exact ⟨(dualQueryQ p.1 p.2).1, (dualQueryQ p.1 p.2).2.1, (dualQueryQ p.1 p.2).2.2, rfl⟩
  · -- VCdim ≥ 2：2 颗球被 Q 打散
    obtain ⟨hne, hsh2⟩ := dualNode_two_shattered m0
    let N0 : DualNode m0 := (⟨0, by omega⟩, fun _ => 0)
    let Nd : DualNode m0 := (⟨m0 + 1, by omega⟩, fun _ => 0)
    refine ⟨dualBallReal N0, mem_image_of_mem _ (mem_univ N0),
            dualBallReal Nd, mem_image_of_mem _ (mem_univ Nd),
            fun h => hne (dualBallReal_injective m0 h), ?_⟩
    intro b0 b1
    obtain ⟨wx, wy, hb0, hb1⟩ := hsh2 b0 b1
    refine ⟨dualQueryReal wx wy, mem_image.mpr ⟨(wx, wy), mem_univ _, rfl⟩, ?_, ?_⟩
    · rw [dualBallReal_contains_iff]; exact hb0
    · rw [dualBallReal_contains_iff]; exact hb1
  · -- VCdim ≤ 2：不存在 3 颗球被 Q 打散
    rintro ⟨B0, hB0, B1, hB1, B2, hB2, hsh3⟩
    obtain ⟨R0, _, rfl⟩ := mem_image.mp hB0
    obtain ⟨R1, _, rfl⟩ := mem_image.mp hB1
    obtain ⟨R2, _, rfl⟩ := mem_image.mp hB2
    apply dualNode_no_three_shattered R0 R1 R2
    intro b0 b1 b2
    obtain ⟨q, hqQ, h0, h1, h2⟩ := hsh3 b0 b1 b2
    obtain ⟨⟨wx, wy⟩, _, rfl⟩ := mem_image.mp hqQ
    refine ⟨wx, wy, ?_, ?_, ?_⟩
    · rwa [← dualBallReal_contains_iff]
    · rwa [← dualBallReal_contains_iff]
    · rwa [← dualBallReal_contains_iff]
  · -- 重需求集 Qr 的分数覆盖 m/r 与整数覆盖下界 m/2
    let Qr := Q.filter (fun q => r ≤ (𝓑.filter (fun B => B.contains q)).card)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      have hge : r ≤ (𝓑.filter (fun B => B.contains q)).card := (mem_filter.mp hq).2
      rw [Finset.sum_const, nsmul_eq_mul]
      have hge_r : (r : ℝ) ≤ ((𝓑.filter (fun B => B.contains q)).card : ℝ) := by exact_mod_cast hge
      rw [mul_one_div, le_div_iff₀ hr_pos, one_mul]
      exact hge_r
    · rw [Finset.sum_const, nsmul_eq_mul, h𝓑_card, mul_one_div]
    · intro C hC_sub hC_cov
      by_contra! hsmall
      -- 取未选节点集 I = {nd : dualBallReal nd ∉ C}
      let I : Finset (DualNode m0) := univ.filter (fun nd => dualBallReal nd ∉ C)
      let S : Finset (DualNode m0) := univ.filter (fun nd => dualBallReal nd ∈ C)
      have hpart : I.card + S.card = (univ : Finset (DualNode m0)).card := by
        dsimp [I, S]
        rw [card_filter, card_filter, ← Finset.sum_add_distrib]
        have heach : ∀ nd ∈ (univ : Finset (DualNode m0)),
            (if dualBallReal nd ∉ C then 1 else 0) + (if dualBallReal nd ∈ C then 1 else 0) = 1 := by
          intro nd _; by_cases h : dualBallReal nd ∈ C <;> simp [h]
        rw [Finset.sum_congr rfl heach]; simp
      have hS_le_C : S.card ≤ C.card := by
        calc S.card = (S.image dualBallReal).card :=
              (card_image_of_injective _ (dualBallReal_injective m0)).symm
          _ ≤ C.card := card_le_card (fun B hB => by
              obtain ⟨nd, hnd, rfl⟩ := mem_image.mp hB
              exact (mem_filter.mp hnd).2)
      have hm_eq : (3 * r - 4 + 1) * (4 ^ ((3 * r - 4) - 1)) = 3 * (r - 1) * (4 ^ m0) := by
        rw [hd_sub1]
        have : 3 * r - 4 + 1 = 3 * (r - 1) := by omega
        rw [this]
      have hI_large : 3 * (r - 1) * (4 ^ m0) < 2 * I.card := by
        rw [h_node_card, hm_eq] at hpart
        rw [hm_eq] at hsmall
        omega
      obtain ⟨wx, wy, hr_deg, hsub_I⟩ :=
        pach_tardos_lemma_2_1 m0 r (by omega) I hI_large
      let q := dualQueryReal wx wy
      have hq_in_Q : q ∈ Q := mem_image.mpr ⟨(wx, wy), mem_univ _, rfl⟩
      -- q 在 𝓑 中的覆盖度数恰等于覆盖 (wx, wy) 的节点数 ≥ r
      have hdeg_eq : (𝓑.filter (fun B => B.contains q)).card =
          ((univ : Finset (DualNode m0)).filter (fun nd => nodeCovers nd wx wy)).card := by
        dsimp [𝓑]
        rw [filter_image, card_image_of_injective _ (dualBallReal_injective m0)]
        congr 1; ext nd
        simp [q, dualBallReal_contains_iff]
      have hq_in_Qr : q ∈ Qr := mem_filter.mpr ⟨hq_in_Q, by rw [hdeg_eq]; exact hr_deg⟩
      obtain ⟨B, hBC, hBq⟩ := hC_cov q hq_in_Qr
      obtain ⟨nd, _, rfl⟩ := mem_image.mp (hC_sub hBC)
      have hnd_cov : nd ∈ (univ : Finset (DualNode m0)).filter (fun nd' => nodeCovers nd' wx wy) :=
        mem_filter.mpr ⟨mem_univ nd, (dualBallReal_contains_iff nd wx wy).mp hBq⟩
      have hnd_in_I : nd ∈ I := hsub_I hnd_cov
      exact (mem_filter.mp hnd_in_I).2 hBC

/-- **定理 1.1(2)（第二部分：全连续尺度对偶三维球 ε-网单对数下界主定理）**：
    对一切实数 `0 < ε ≤ 1 / 24`，存在非空有限三维有界开球族 `F : Finset (ContinuousBall3 ℝ)`
    （每颗球均具有有理球心与有理半径平方，且存在 `Q ⊂ ℚ³` 见证其对偶 VC 维数 `= 2`），
    使得任意严格阈值（从而亦涵盖标准非严格阈值 `≥ ε|F|`）下的对偶 ε-网 `N ⊆ F` 均满足：
      `(1 / 2560) * log (1 / ε) ≤ ε * N.card`！ -/
theorem dual_3d_balls_eps_net_lower_bound_strict (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 24) :
    ∃ F : Finset (ContinuousBall3 ℝ),
      F.Nonempty ∧
      (∀ B ∈ F, ∃ cx cy cz rSq : ℚ,
        B.cx = (cx : ℝ) ∧ B.cy = (cy : ℝ) ∧ B.cz = (cz : ℝ) ∧ B.rSq = (rSq : ℝ)) ∧
      ∀ N : Finset (ContinuousBall3 ℝ),
        DualNetBall3Strict ε F N →
        (1 / 2560 : ℝ) * log (1 / ε) ≤ ε * (N.card : ℝ) := by
  -- 选取最大的整数 k ≥ 0（对应 r = k + 2 ≥ 2，3r - 5 = 3k + 1），使得 4^(3k + 1) ≤ 1 / (6ε)
  have h_one_div_ge : (4 : ℝ) ≤ 1 / (6 * ε) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  -- 用自然数上界 K = ⌈1 / (6ε)⌉₊ 构造有界存在性并取最大 k
  let X : ℝ := 1 / (6 * ε)
  obtain ⟨K, hK⟩ := exists_nat_gt X
  let P_ok (k : ℕ) : Prop := ((4 : ℝ) ^ (3 * k + 1)) ≤ X
  have h0_ok : P_ok 0 := by dsimp [P_ok, X]; simpa using h_one_div_ge
  have h_bdd : ∀ k : ℕ, P_ok k → k ≤ K := by
    intro k hk
    have h1 : (k : ℝ) < (4 : ℝ) ^ (3 * k + 1) := by
      have hnat : k < 4 ^ (3 * k + 1) :=
        calc k < 2 ^ k := Nat.lt_two_pow_self
          _ ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k
          _ ≤ 4 ^ (3 * k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast hnat
    have hk_lt_K : (k : ℝ) < (K : ℝ) := lt_trans (lt_of_lt_of_le h1 hk) hK
    exact le_of_lt (by exact_mod_cast hk_lt_K)
  let cands := (Finset.range (K + 1)).filter P_ok
  have hcands_ne : cands.Nonempty :=
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ K), h0_ok⟩⟩
  let k : ℕ := cands.max' hcands_ne
  have hk_mem : k ∈ cands := Finset.max'_mem cands hcands_ne
  have hk_ok : ((4 : ℝ) ^ (3 * k + 1)) ≤ X := (mem_filter.mp hk_mem).2
  have hk_succ_not : X < ((4 : ℝ) ^ (3 * (k + 1) + 1)) := by
    by_contra! hle
    have h_in : k + 1 ∈ cands :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h_bdd (k + 1) hle)), hle⟩
    have := Finset.le_max' cands (k + 1) h_in
    omega
  let r : ℕ := k + 2
  have hr2 : 2 ≤ r := by dsimp [r]; omega
  have h3r_5 : 3 * r - 4 - 1 = 3 * k + 1 := by dsimp [r]; omega
  have h3r_4_1 : 3 * r - 4 + 1 = 3 * (k + 1) := by dsimp [r]; omega
  obtain ⟨F, Q, hF_card, hF_rat, _, _, _, hsc⟩ := dual_3d_balls_set_cover_and_vcdim_two r hr2
  obtain ⟨_, _, hcover_half⟩ := hsc
  have hm_val : F.card = 3 * (k + 1) * (4 ^ (3 * k + 1)) := by
    rw [hF_card, h3r_4_1, h3r_5]
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by rw [hm_val]; positivity)
  refine ⟨F, hF_ne, hF_rat, ?_⟩
  intro N ⟨hN_sub, hN_hit⟩
  -- 证明 Qr 中每个查询点都满足严格重覆盖阈值 ε * F.card < r ≤ deg(q)
  let Qr := Q.filter (fun q => r ≤ (F.filter (fun B => B.contains q)).card)
  have hεF_lt_r : ε * (F.card : ℝ) < (r : ℝ) := by
    rw [hm_val]
    push_cast
    have h6ε : ε * ((4 : ℝ) ^ (3 * k + 1)) ≤ 1 / 6 := by
      have hm := (le_div_iff₀ (by positivity : 0 < 6 * ε)).mp hk_ok
      linarith
    have hprod : ε * (3 * ((k : ℝ) + 1) * (4 : ℝ) ^ (3 * k + 1)) ≤ ((k : ℝ) + 1) / 2 := by
      nlinarith
    dsimp [r]; push_cast; linarith
  have hN_cov_Qr : ∀ q ∈ Qr, ∃ B ∈ N, B.contains q := by
    intro q hq
    have hdeg : (r : ℝ) ≤ ((F.filter (fun B => B.contains q)).card : ℝ) := by
      exact_mod_cast (mem_filter.mp hq).2
    exact hN_hit q (lt_of_lt_of_le hεF_lt_r hdeg)
  have h_half := hcover_half N hN_sub hN_cov_Qr
  rw [h3r_4_1, h3r_5] at h_half
  have h2N_real : (3 * ((k : ℝ) + 1) * (4 : ℝ) ^ (3 * k + 1)) ≤ 2 * (N.card : ℝ) := by
    exact_mod_cast h_half
  -- 由 1 / (6ε) < 4^(3(k+1)+1) = 64 * 4^(3k+1) 消去 4^(3k+1)！
  have hpow_step : ((4 : ℝ) ^ (3 * (k + 1) + 1)) = 64 * ((4 : ℝ) ^ (3 * k + 1)) := by
    have : 3 * (k + 1) + 1 = (3 * k + 1) + 3 := by omega
    rw [this, pow_add]; ring
  rw [hpow_step] at hk_succ_not
  have hε_gt : 1 < 384 * ε * ((4 : ℝ) ^ (3 * k + 1)) := by
    have hm := (div_lt_iff₀ (by positivity : 0 < 6 * ε)).mp hk_succ_not
    linarith
  have hεN_ge : ((k : ℝ) + 1) / 256 ≤ ε * (N.card : ℝ) := by
    have h1 : 3 * ((k : ℝ) + 1) ≤ (384 * ε * ((4 : ℝ) ^ (3 * k + 1))) * (3 * ((k : ℝ) + 1)) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have h2 : (384 * ε * ((4 : ℝ) ^ (3 * k + 1))) * (3 * ((k : ℝ) + 1)) =
        384 * ε * (3 * ((k : ℝ) + 1) * (4 : ℝ) ^ (3 * k + 1)) := by ring
    have h3 : 384 * ε * (3 * ((k : ℝ) + 1) * (4 : ℝ) ^ (3 * k + 1)) ≤ 384 * ε * (2 * (N.card : ℝ)) :=
      mul_le_mul_of_nonneg_left h2N_real (by positivity)
    linarith
  -- 同时证明 log (1 / ε) ≤ 10 * (k + 1)：
  -- 1 / ε < 384 * 4^(3k + 1) = 1536 * 64^k < exp(8) * exp(5)^k ≤ exp(10 * (k + 1))
  have h_inv_lt_exp : 1 / ε ≤ Real.exp (10 * ((k : ℝ) + 1)) := by
    have h_inv_lt : 1 / ε < 1536 * ((64 : ℝ) ^ k) := by
      have h64 : ((4 : ℝ) ^ (3 * k + 1)) = 4 * ((64 : ℝ) ^ k) := by
        rw [pow_add, pow_one, mul_comm, show (4 : ℝ) ^ (3 * k) = ((4 : ℝ) ^ 3) ^ k by rw [pow_mul]]
        norm_num
      rw [h64] at hε_gt
      rw [div_lt_iff₀ hε_pos]
      linarith
    -- 利用 e > 2.7 > 2.5：exp 1 ≥ 1 + 1 = 2, exp 2 ≥ (1 + 1)^2 = 4 => exp 8 ≥ 4^4 = 256，
    -- 更直接：exp 1 ≥ 2（来自 add_one_le_exp 1），故 exp 11 ≥ 2^11 = 2048 > 1536 且 exp 6 ≥ 2^6 = 64！
    -- 而 11 + 6*k ≤ 10*(k + 1) 当 k ≥ 1，k = 0 时 1536 < 2^11... 等等：2^10 = 1024 < 1536！
    -- 用 add_one_le_exp (3/2)：exp(3/2) ≥ 5/2 => exp(3) ≥ 25/4 > 6 => exp(10) = (exp(5/2))^4 ≥ (7/2)^4 = 2401/16 = 150.06...
    -- 最稳妥：exp(1) ≥ 1 + 1 + 1/2 = 5/2（或直接 exp(1/2) ≥ 3/2 => exp(1) ≥ 9/4）：
    -- 对任意 n : ℕ，exp(10*(k+1)) = (exp 1)^(10*(k+1))，而 exp 1 ≥ 2 + 1/2 = 5/2？不，add_one_le_exp 给出 exp(1/2) ≥ 3/2，
    -- 故 exp 1 = exp(1/2) * exp(1/2) ≥ 9/4！
    -- 检查 (9/4)^10：9^5 = 59049，4^5 = 1024，(9/4)^5 = 59049/1024 > 57，故 (9/4)^10 > 57^2 = 3249 > 1536！！
    -- 且 (9/4)^6 = 531441 / 4096 > 129 > 64，故 (9/4)^(10*(k+1)) = (9/4)^10 * ((9/4)^10)^k ≥ 3249 * 64^k > 1536 * 64^k！！
    have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
    have hexp1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
      have hmul : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      rw [hmul]; nlinarith
    have hexp10 : (3249 : ℝ) ≤ Real.exp 10 := by
      have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by
        have := Real.exp_nat_mul 1 10; simp at this ⊢
      rw [h10]
      have hp : ((9 / 4 : ℝ) ^ 10) ≤ (Real.exp 1) ^ 10 :=
        pow_le_pow_left₀ (by norm_num) hexp1 10
      have hnum : (3249 : ℝ) ≤ (9 / 4 : ℝ) ^ 10 := by norm_num
      linarith
    have hexp10k : ((64 : ℝ) ^ k) ≤ (Real.exp 10) ^ k := by
      apply pow_le_pow_left₀ (by norm_num)
      linarith
    have hexp_split : Real.exp (10 * ((k : ℝ) + 1)) = Real.exp 10 * (Real.exp 10) ^ k := by
      have hnat : (10 * ((k : ℝ) + 1)) = 10 + ((k : ℕ) : ℝ) * 10 := by ring
      rw [hnat, Real.exp_add, Real.exp_nat_mul]
    rw [hexp_split]
    have h64_pos : (0 : ℝ) < (64 : ℝ) ^ k := by positivity
    nlinarith
  have hlog_le : log (1 / ε) ≤ 10 * ((k : ℝ) + 1) := by
    rw [← Real.log_exp (10 * ((k : ℝ) + 1))]
    exact Real.log_le_log (by positivity) h_inv_lt_exp
  linarith

/-- 标准闭阈值 `≥ ε|F|` 下的全连续尺度对偶三维球 ε-网单对数下界主定理。 -/
theorem dual_3d_balls_eps_net_lower_bound (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 24) :
    ∃ F : Finset (ContinuousBall3 ℝ),
      F.Nonempty ∧
      (∀ B ∈ F, ∃ cx cy cz rSq : ℚ,
        B.cx = (cx : ℝ) ∧ B.cy = (cy : ℝ) ∧ B.cz = (cz : ℝ) ∧ B.rSq = (rSq : ℝ)) ∧
      ∀ N : Finset (ContinuousBall3 ℝ),
        DualNetBall3AtLeast ε F N →
        (1 / 2560 : ℝ) * log (1 / ε) ≤ ε * (N.card : ℝ) := by
  obtain ⟨F, hne, hrat, hstrict⟩ := dual_3d_balls_eps_net_lower_bound_strict ε hε_pos hε_le
  exact ⟨F, hne, hrat, fun N hN => hstrict N hN.toStrict⟩

/-- **定理 1.1(2)（第三部分：任意样本容量 `n ≥ m` 的严格裕度同心有理微扰定理）**：
    固定 `r ≥ 2`、`d = 3r - 4`、`m = (d + 1) 4^(d - 1)` 及 `ε_r = r / (2m)`。
    由于每颗 `dualBallReal nd` 在有限查询集 `Q` 内外均具有严格球面裕度，对**任意**期望的球族大小 `n ≥ m`，
    用 `⌊n / m⌋` 或 `⌈n / m⌉` 颗保持 `Q` 上全部关联关系的同心有理微扰开球替换每颗原球，可构造恰含 `n` 颗互异有理开球的球族 `𝓑_n`，
    使得 `(𝓑_n, {𝓑_{n,q} : q ∈ Q})` 的 VC 维数仍为 `2`，`Q_r` 中每点的覆盖度数至少为 `⌊n / m⌋ · r > ε_r n`，
    且任意（严格或非严格阈值下的）对偶 `ε_r`-网 `N ⊆ 𝓑_n` 仍至少使用 `m / 2` 颗球（`m ≤ 2 |N|`）！ -/
theorem dual_3d_balls_arbitrary_size_perturbation (r : ℕ) (hr : 2 ≤ r) (n : ℕ)
    (hn : ((3 * r - 4) + 1) * (4 ^ ((3 * r - 4) - 1)) ≤ n) :
    let d := 3 * r - 4
    let m := (d + 1) * (4 ^ (d - 1))
    let ε_r : ℝ := (r : ℝ) / (2 * (m : ℝ))
    ∃ (𝓑_n : Finset (ContinuousBall3 ℝ)) (Q : Finset (ℝ × ℝ × ℝ)),
      𝓑_n.card = n ∧
      (∀ B ∈ 𝓑_n, ∃ cx cy cz rSq : ℚ,
        B.cx = (cx : ℝ) ∧ B.cy = (cy : ℝ) ∧ B.cz = (cz : ℝ) ∧ B.rSq = (rSq : ℝ)) ∧
      (∀ q ∈ Q, ∃ qx qy qz : ℚ, q = ((qx : ℝ), (qy : ℝ), (qz : ℝ))) ∧
      (∃ B0 ∈ 𝓑_n, ∃ B1 ∈ 𝓑_n, B0 ≠ B1 ∧
        ∀ b0 b1 : Bool, ∃ q ∈ Q,
          (B0.contains q ↔ b0 = true) ∧ (B1.contains q ↔ b1 = true)) ∧
      (¬ ∃ B0 ∈ 𝓑_n, ∃ B1 ∈ 𝓑_n, ∃ B2 ∈ 𝓑_n,
        ∀ b0 b1 b2 : Bool, ∃ q ∈ Q,
          (B0.contains q ↔ b0 = true) ∧ (B1.contains q ↔ b1 = true) ∧
          (B2.contains q ↔ b2 = true)) ∧
      ∀ N : Finset (ContinuousBall3 ℝ),
        DualNetBall3Strict ε_r 𝓑_n N → m ≤ 2 * N.card := by
  dsimp only
  let m0 : ℕ := 3 * r - 5
  have hm0_add2 : m0 + 2 = (3 * r - 4) + 1 := by dsimp [m0]; omega
  have hd_sub1 : (3 * r - 4) - 1 = m0 := by dsimp [m0]; omega
  let m : ℕ := ((3 * r - 4) + 1) * (4 ^ ((3 * r - 4) - 1))
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hn_pos : 0 < n := lt_of_lt_of_le hm_pos hn
  have h_node_card : Fintype.card (DualNode m0) = m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
    simp only [Finset.prod_const, card_univ, Fintype.card_fin, hm0_add2, hd_sub1, m]
  -- 使用不透明存在量词封装双射与有理裕度，避免内核 whnf 展开巨型有限集
  obtain ⟨nodeEquiv⟩ : Nonempty (Fin m ≃ DualNode m0) :=
    ⟨(Fintype.equivFinOfCardEq h_node_card).symm⟩
  let LeafPair := (Fin (m0 + 1) → Fin 4) × (Fin (m0 + 1) → Fin 4)
  let Q : Finset (ℝ × ℝ × ℝ) := (univ : Finset LeafPair).image (fun p => dualQueryReal p.1 p.2)
  -- 直接采用显式闭式有理球外裕度 marginQ = (r40Q (m0 + 1))² / 8 > 0，无需对巨大乘积集求 inf'
  let marginQ : ℚ := (r40Q (m0 + 1)) ^ 2 / 8
  have hmarginQ_pos : 0 < marginQ := by
    dsimp [marginQ, r40Q]; positivity
  let stepQ : ℚ := marginQ / (2 * (n : ℚ) + 2)
  have hstepQ_pos : 0 < stepQ := div_pos hmarginQ_pos (by positivity)
  -- 第 j (0 ≤ j < n) 颗微扰球绑定原始节点 ndOf j = nodeEquiv (j % m)，半径平方增加 stepQ * (j + 1)
  let ndOf (j : Fin n) : DualNode m0 := nodeEquiv ⟨j.1 % m, Nat.mod_lt j.1 hm_pos⟩
  let pertRSqQ (j : Fin n) : ℚ := dualBallRSqQ (ndOf j) + stepQ * ((j.1 + 1 : ℕ) : ℚ)
  have hpertRSq_pos (j : Fin n) : 0 < (pertRSqQ j : ℝ) := by
    have hq1 : (0 : ℚ) < dualBallRSqQ (ndOf j) := by
      exact_mod_cast dualBallRSqQ_pos (ndOf j)
    have hq_pos : (0 : ℚ) < pertRSqQ j := by
      dsimp [pertRSqQ]; positivity
    exact_mod_cast hq_pos
  let pertBall (j : Fin n) : ContinuousBall3 ℝ :=
    let c := dualBallCenterQ (ndOf j)
    { cx := (c.1 : ℝ)
      cy := (c.2.1 : ℝ)
      cz := (c.2.2 : ℝ)
      rSq := (pertRSqQ j : ℝ)
      rSq_pos := hpertRSq_pos j }
  -- 关键性质 1：pertBall j 在 Q 上的包含关系与 nodeCovers (ndOf j) 完全一致！
  have hpert_iff (j : Fin n) (wx wy : Fin (m0 + 1) → Fin 4) :
      (pertBall j).contains (dualQueryReal wx wy) ↔ nodeCovers (ndOf j) wx wy := by
    let nd := ndOf j
    let q := dualQueryReal wx wy
    have hbase := dualBallReal_contains_iff nd wx wy
    constructor
    · intro h_in
      by_contra hnc
      have hmargin_lt_real : (marginQ : ℝ) < ballPower (dualBallReal nd) q :=
        dualBallReal_strict_outside_margin nd wx wy hnc
      have hdelta_lt : stepQ * ((j.1 + 1 : ℕ) : ℚ) < marginQ := by
        dsimp [stepQ]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℚ) < 2 * (n : ℚ) + 2)]
        have hj_le : ((j.1 + 1 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast j.2
        nlinarith
      have hdelta_lt_real : ((stepQ * ((j.1 + 1 : ℕ) : ℚ) : ℚ) : ℝ) <
          ballPower (dualBallReal nd) q :=
        lt_trans (by exact_mod_cast hdelta_lt) hmargin_lt_real
      unfold ContinuousBall3.contains at h_in
      unfold ballPower at hdelta_lt_real
      dsimp only [pertBall, dualBallReal] at h_in hdelta_lt_real
      have hrSq_expand : (pertRSqQ j : ℝ) =
          (dualBallRSqQ nd : ℝ) + ((stepQ * ((j.1 + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
        dsimp only [pertRSqQ]; push_cast; rfl
      rw [hrSq_expand] at h_in
      nlinarith
    · intro hcov
      have h_in0 := hbase.mpr hcov
      unfold ContinuousBall3.contains at h_in0 ⊢
      dsimp only [pertBall, dualBallReal] at h_in0 ⊢
      have hrSq_expand : (pertRSqQ j : ℝ) =
          (dualBallRSqQ nd : ℝ) + ((stepQ * ((j.1 + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
        dsimp only [pertRSqQ]; push_cast; rfl
      rw [hrSq_expand]
      have hadd_pos : (0 : ℝ) < ((stepQ * ((j.1 + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
        have hq : (0 : ℚ) < stepQ * ((j.1 + 1 : ℕ) : ℚ) := by positivity
        exact_mod_cast hq
      linarith
  -- 关键性质 2：pertBall 在 Fin n 上严格单射！
  have hpert_inj : Function.Injective pertBall := by
    intro j1 j2 heq
    have hsame_nd : ndOf j1 = ndOf j2 := by
      apply dualNode_trace_injective
      intro wx wy
      rw [← hpert_iff j1 wx wy, ← hpert_iff j2 wx wy, heq]
    have hrSq_eq : (pertBall j1).rSq = (pertBall j2).rSq := congrArg ContinuousBall3.rSq heq
    dsimp only [pertBall] at hrSq_eq
    have hq_eq : pertRSqQ j1 = pertRSqQ j2 := by exact_mod_cast hrSq_eq
    dsimp only [pertRSqQ] at hq_eq
    rw [hsame_nd] at hq_eq
    have hmul_eq : stepQ * ((j1.1 + 1 : ℕ) : ℚ) = stepQ * ((j2.1 + 1 : ℕ) : ℚ) := by
      linarith
    have hnat_eq : ((j1.1 + 1 : ℕ) : ℚ) = ((j2.1 + 1 : ℕ) : ℚ) :=
      mul_left_cancel₀ hstepQ_pos.ne' hmul_eq
    have hj_succ : j1.1 + 1 = j2.1 + 1 := by exact_mod_cast hnat_eq
    exact Fin.ext (by omega)
  let 𝓑_n : Finset (ContinuousBall3 ℝ) := (univ : Finset (Fin n)).image pertBall
  have h𝓑_n_card : 𝓑_n.card = n := by
    dsimp [𝓑_n]; rw [card_image_of_injective _ hpert_inj, card_univ, Fintype.card_fin]
  refine ⟨𝓑_n, Q, h𝓑_n_card, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨j, _, rfl⟩ := mem_image.mp hB
    exact ⟨(dualBallCenterQ (ndOf j)).1, (dualBallCenterQ (ndOf j)).2.1,
      (dualBallCenterQ (ndOf j)).2.2, pertRSqQ j, rfl, rfl, rfl, rfl⟩
  · intro q hq
    obtain ⟨p, _, rfl⟩ := mem_image.mp hq
    exact ⟨(dualQueryQ p.1 p.2).1, (dualQueryQ p.1 p.2).2.1, (dualQueryQ p.1 p.2).2.2, rfl⟩
  · -- VCdim ≥ 2：在 0..m-1 中找回 N0 与 Nd 的代表下标
    obtain ⟨hne, hsh2⟩ := dualNode_two_shattered m0
    let N0 : DualNode m0 := (⟨0, by omega⟩, fun _ => 0)
    let Nd : DualNode m0 := (⟨m0 + 1, by omega⟩, fun _ => 0)
    let i0 : Fin m := nodeEquiv.symm N0
    let id_idx : Fin m := nodeEquiv.symm Nd
    let j0 : Fin n := ⟨i0.1, lt_of_lt_of_le i0.2 hn⟩
    let jd : Fin n := ⟨id_idx.1, lt_of_lt_of_le id_idx.2 hn⟩
    have hnd0 : ndOf j0 = N0 := by
      dsimp [ndOf, j0]
      have hmod : i0.1 % m = i0.1 := Nat.mod_eq_of_lt i0.2
      have hfin : (⟨i0.1 % m, Nat.mod_lt i0.1 hm_pos⟩ : Fin m) = i0 := Fin.ext hmod
      rw [hfin]; exact nodeEquiv.apply_symm_apply N0
    have hndd : ndOf jd = Nd := by
      dsimp [ndOf, jd]
      have hmod : id_idx.1 % m = id_idx.1 := Nat.mod_eq_of_lt id_idx.2
      have hfin : (⟨id_idx.1 % m, Nat.mod_lt id_idx.1 hm_pos⟩ : Fin m) = id_idx := Fin.ext hmod
      rw [hfin]; exact nodeEquiv.apply_symm_apply Nd
    have hj_ne : j0 ≠ jd := fun h => by
      have : ndOf j0 = ndOf jd := congrArg ndOf h
      rw [hnd0, hndd] at this; exact hne this
    refine ⟨pertBall j0, mem_image_of_mem _ (mem_univ _),
            pertBall jd, mem_image_of_mem _ (mem_univ _),
            fun h => hj_ne (hpert_inj h), ?_⟩
    intro b0 b1
    obtain ⟨wx, wy, hb0, hb1⟩ := hsh2 b0 b1
    refine ⟨dualQueryReal wx wy, mem_image.mpr ⟨(wx, wy), mem_univ _, rfl⟩, ?_, ?_⟩
    · rw [hpert_iff, hnd0]; exact hb0
    · rw [hpert_iff, hndd]; exact hb1
  · -- VCdim ≤ 2
    rintro ⟨B0, hB0, B1, hB1, B2, hB2, hsh3⟩
    obtain ⟨j0, _, rfl⟩ := mem_image.mp hB0
    obtain ⟨j1, _, rfl⟩ := mem_image.mp hB1
    obtain ⟨j2, _, rfl⟩ := mem_image.mp hB2
    apply dualNode_no_three_shattered (ndOf j0) (ndOf j1) (ndOf j2)
    intro b0 b1 b2
    obtain ⟨q, hqQ, h0, h1, h2⟩ := hsh3 b0 b1 b2
    obtain ⟨⟨wx, wy⟩, _, rfl⟩ := mem_image.mp hqQ
    refine ⟨wx, wy, ?_, ?_, ?_⟩
    · rwa [← hpert_iff]
    · rwa [← hpert_iff]
    · rwa [← hpert_iff]
  · -- 任意对偶 ε_r-网 N ⊆ 𝓑_n 至少含 m / 2 颗球
    intro N ⟨hN_sub, hN_hit⟩
    let k : ℕ := n / m
    have hk_pos : 1 ≤ k := (Nat.le_div_iff_mul_le hm_pos).mpr (by simpa using hn)
    have hn_lt_succ : n < (k + 1) * m := by
      have hdiv := Nat.div_add_mod n m
      have hmod := Nat.mod_lt n hm_pos
      dsimp [k]; nlinarith
    have hn_lt_2km : (n : ℝ) < 2 * (k : ℝ) * (m : ℝ) := by
      have h2k : k + 1 ≤ 2 * k := by omega
      have hnat : n < (2 * k) * m := lt_of_lt_of_le hn_lt_succ (Nat.mul_le_mul_right m h2k)
      exact_mod_cast hnat
    -- 每个原始节点 nd 在 Fin n 中至少有 k 个副本 t * m + (nodeEquiv.symm nd) (0 ≤ t < k)
    have h_copies_ge (nd : DualNode m0) :
        k ≤ ((univ : Finset (Fin n)).filter (fun j => ndOf j = nd)).card := by
      let idx := nodeEquiv.symm nd
      let embedCopy (t : Fin k) : Fin n := ⟨t.1 * m + idx.1, by
        have h1 : t.1 + 1 ≤ k := t.2
        have h2 : (t.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m h1
        have hkm : k * m ≤ n := Nat.div_mul_le_self n m
        have hidx : idx.1 < m := idx.2
        nlinarith⟩
      have hembed_inj : Function.Injective embedCopy := by
        intro t1 t2 heq
        have hval : t1.1 * m + idx.1 = t2.1 * m + idx.1 := congrArg Fin.val heq
        have hmul : t1.1 * m = t2.1 * m := by omega
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm_pos hmul)
      have hembed_sub : (univ : Finset (Fin k)).image embedCopy ⊆
          (univ : Finset (Fin n)).filter (fun j => ndOf j = nd) := by
        intro j hj
        obtain ⟨t, _, rfl⟩ := mem_image.mp hj
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        dsimp [ndOf, embedCopy]
        have hmod : (t.1 * m + idx.1) % m = idx.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt idx.2]
        have hfin : (⟨(t.1 * m + idx.1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = idx := Fin.ext hmod
        rw [hfin]; exact nodeEquiv.apply_symm_apply nd
      calc k = ((univ : Finset (Fin k)).image embedCopy).card := by
            rw [card_image_of_injective _ hembed_inj, card_univ, Fintype.card_fin]
        _ ≤ ((univ : Finset (Fin n)).filter (fun j => ndOf j = nd)).card :=
            card_le_card hembed_sub
    -- 投影已选球集 N 为原始节点集 S_sel := {ndOf j | pertBall j ∈ N}，其补集为 I
    let J_sel : Finset (Fin n) := univ.filter (fun j => pertBall j ∈ N)
    let S_sel : Finset (DualNode m0) := J_sel.image ndOf
    let I : Finset (DualNode m0) := univ.filter (fun nd => nd ∉ S_sel)
    have hJ_le_N : J_sel.card ≤ N.card := by
      calc J_sel.card = (J_sel.image pertBall).card :=
            (card_image_of_injective _ hpert_inj).symm
        _ ≤ N.card := card_le_card (fun B hB => by
            obtain ⟨j, hj, rfl⟩ := mem_image.mp hB
            exact (mem_filter.mp hj).2)
    have hS_le_N : S_sel.card ≤ N.card := le_trans card_image_le hJ_le_N
    by_contra! hsmall
    have hpart : I.card + (univ.filter (fun nd => nd ∈ S_sel)).card = m := by
      dsimp [I]
      rw [card_filter, card_filter, ← Finset.sum_add_distrib]
      have heach : ∀ nd ∈ (univ : Finset (DualNode m0)),
          (if nd ∉ S_sel then 1 else 0) + (if nd ∈ S_sel then 1 else 0) = 1 := by
        intro nd _; by_cases h : nd ∈ S_sel <;> simp [h]
      rw [Finset.sum_congr rfl heach]
      simp [h_node_card]
    have hfilt_le_S : (univ.filter (fun nd => nd ∈ S_sel)).card ≤ S_sel.card :=
      card_le_card (fun nd hnd => (mem_filter.mp hnd).2)
    have hm_eq : m = 3 * (r - 1) * (4 ^ m0) := by
      dsimp [m]; rw [hd_sub1]
      have : 3 * r - 4 + 1 = 3 * (r - 1) := by omega
      rw [this]
    have hI_large : 3 * (r - 1) * (4 ^ m0) < 2 * I.card := by omega
    obtain ⟨wx, wy, hr_deg, hsub_I⟩ := pach_tardos_lemma_2_1 m0 r (by omega) I hI_large
    let q := dualQueryReal wx wy
    -- 计算 q 在 𝓑_n 中的覆盖度数 ≥ k * r > ε_r * n
    let H_nodes := (univ : Finset (DualNode m0)).filter (fun nd => nodeCovers nd wx wy)
    have h_deg_Bn :
        k * r ≤ (𝓑_n.filter (fun B => B.contains q)).card := by
      have h_eq_j : (𝓑_n.filter (fun B => B.contains q)).card =
          ((univ : Finset (Fin n)).filter (fun j => nodeCovers (ndOf j) wx wy)).card := by
        dsimp [𝓑_n]
        rw [filter_image, card_image_of_injective _ hpert_inj]
        congr 1; ext j
        simp [q, hpert_iff]
      rw [h_eq_j]
      have h_fiber : ((univ : Finset (Fin n)).filter (fun j => nodeCovers (ndOf j) wx wy)).card =
          ∑ nd ∈ H_nodes, ((univ : Finset (Fin n)).filter (fun j => ndOf j = nd)).card := by
        rw [← card_biUnion]
        · congr 1; ext j
          simp only [mem_filter, mem_univ, true_and, mem_biUnion, H_nodes]
          exact ⟨fun h => ⟨ndOf j, h, rfl⟩, fun ⟨nd, hnd, heq⟩ => heq ▸ hnd⟩
        · intro nd1 _ nd2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          exact hne ((mem_filter.mp hj1).2.symm.trans (mem_filter.mp hj2).2)
      rw [h_fiber]
      calc k * r = r * k := Nat.mul_comm k r
        _ ≤ H_nodes.card * k := Nat.mul_le_mul_right k hr_deg
        _ = ∑ _nd ∈ H_nodes, k := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ nd ∈ H_nodes, ((univ : Finset (Fin n)).filter (fun j => ndOf j = nd)).card :=
            Finset.sum_le_sum (fun nd _ => h_copies_ge nd)
    have h_heavy_q : ((r : ℝ) / (2 * (m : ℝ))) * (n : ℝ) <
        ((𝓑_n.filter (fun B => B.contains q)).card : ℝ) := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      have hm_rpos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
      have h1 : ((r : ℝ) / (2 * (m : ℝ))) * (n : ℝ) < (k : ℝ) * (r : ℝ) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hm_rpos]
        nlinarith
      have h2 : (k : ℝ) * (r : ℝ) ≤ ((𝓑_n.filter (fun B => B.contains q)).card : ℝ) := by
        exact_mod_cast h_deg_Bn
      exact lt_of_lt_of_le h1 h2
    -- 既然 q 满足严格重覆盖阈值，N 必命中 q，从而导出某个覆盖节点既在 S_sel 又在 I，矛盾！
    have h_heavy_card : ((r : ℝ) / (2 * (m : ℝ))) * (𝓑_n.card : ℝ) <
        ((𝓑_n.filter (fun B => B.contains q)).card : ℝ) := by
      rwa [h𝓑_n_card]
    obtain ⟨B, hBN, hBq⟩ := hN_hit q h_heavy_card
    obtain ⟨j, _, rfl⟩ := mem_image.mp (hN_sub hBN)
    have hcov_j : nodeCovers (ndOf j) wx wy := (hpert_iff j wx wy).mp hBq
    have h_in_H : ndOf j ∈ H_nodes := mem_filter.mpr ⟨mem_univ _, hcov_j⟩
    have h_in_I : ndOf j ∈ I := hsub_I h_in_H
    have h_in_S : ndOf j ∈ S_sel := mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hBN⟩, rfl⟩
    exact (mem_filter.mp h_in_I).2 h_in_S

end
end EpsNets3D
