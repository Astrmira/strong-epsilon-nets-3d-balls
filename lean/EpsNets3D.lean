/-
  三维球强网的基础库入口。这里导出连续球的七组有限横截数，
  以及任意六点的排除性质。实数全尺度下界、连续弱网与关联计数见分析层。
-/
module

public import EpsNets3D.Defs
public import EpsNets3D.SaddleAndCantor
public import EpsNets3D.VerifierSoundness
public import EpsNets3D.CertData
public import EpsNets3D.MainTheorems
public import EpsNets3D.RealSpaceAndR3Universal
public import EpsNets3D.GaussianAndSeparations
public import EpsNets3D.FatEllipseWeakNet
public import EpsNets3D.ProbabilisticLimInf
public import EpsNets3D.ExtraCertSoundness
public import EpsNets3D.BallInventory

@[expose] public section

namespace EpsNets3D

/-- 整数嵌入点集 `pts ⊂ F³` 在全体不可数连续三维有界开球族 `ContinuousBall3 F` 上以 `sNet` 达到精确双向最优横截数 `tau` -/
def HasExactContinuousBallTau (F : Type)
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (pts : List IntPt3) (r tau : Nat) (sNet : List Nat) : Prop :=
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
      ∃ v ∈ sNet, B.containsInt (getPt3D pts v))

/-- **顶层综合定理 A（定理 32.3b 完整普适闭环：`H_N ≤ N - 3` 与连续空间 `F³` 上的精确极值 `H_6 = 3, H_7 = 4, H_8 = 5`）**：
    对包含实数域 `ℝ` 在内的任意线性有序域 `F`：
    1. **普适上界**：对一切 `N ≥ 6` 与**任意**点集 `P : Fin N → F³`（无需任何一般位置假设），必存在大小 `N - 3` 的子集命中全部含 `≥ 3` 点的连续三维有界开球；
    2. **精确极值匹配**：显式整数点集 `n6r3_pts` (`N = 6`)、`n7r3_pts` (`N = 7`)、`n8r3_pts` (`N = 8`) 在全体连续开球族 `ContinuousBall3 F` 上的精确最小横截数分别恰为 `3`、`4` (`< 14/3`)、`5` (`< 16/3`)！ -/
theorem exact_continuous_H6_H7_H8_theoremF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] :
    (∀ (N : Nat) (_hN : 6 ≤ N) (P : Fin N → F × F × F),
      ∃ (w0 w1 w2 : Fin N),
        w0 ≠ w1 ∧ w0 ≠ w2 ∧ w1 ≠ w2 ∧
        ¬ (∃ B : ContinuousBall3 F,
            B.contains (P w0) ∧ B.contains (P w1) ∧ B.contains (P w2) ∧
            (∀ j : Fin N, j ≠ w0 → j ≠ w1 → j ≠ w2 → ¬ B.contains (P j)))) ∧
    HasExactContinuousBallTau F n6r3_pts 3 3 n6r3_optNet ∧
    HasExactContinuousBallTau F n7r3_pts 3 4 n7r3_optNet ∧
    HasExactContinuousBallTau F n8r3_pts 3 5 n8r3_optNet :=
  ⟨fun N hN P => universal_r3_tau_le_N_minus_3 N hN P,
   continuous_real_space_exact_tau (F := F) n6r3_pts 3 3 n6r3_traceBST n6r3_bnbTree n6r3_optNet n6r3_radonCores h6_r3_exact_3,
   continuous_real_space_exact_tau (F := F) n7r3_pts 3 4 n7r3_traceBST n7r3_bnbTree n7r3_optNet n7r3_radonCores h7_r3_exact_4,
   continuous_real_space_exact_tau (F := F) n8r3_pts 3 5 n8r3_traceBST n8r3_bnbTree n8r3_optNet n8r3_radonCores h8_r3_exact_5⟩

/-- **9 点三维开球精确夹逼定理（`5 ≤ H_9 ≤ 6`）**：
    对包含实数域 `ℝ` 在内的任意线性有序域 `F`：
    1. **下界见证 (`H_9 ≥ 5`)**：显式 9 点整数集 `n9r3_pts` 在全体连续三维开球族 `ContinuousBall3 F` 上的精确最小横截数恰为 `5`；
    2. **普适上界 (`H_9 ≤ 6`)**：对任意 9 点集 `P : Fin 9 → F³`（允许任意退化），平衡 `3+3` Radon 分割必排除至少一个三元组，从而存在大小 `9 - 3 = 6` 的子集命中全部含 `≥ 3` 点的连续三维开球！ -/
theorem exact_continuous_H9_boundsF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] :
    (n9r3_pts.length = 9 ∧ HasExactContinuousBallTau F n9r3_pts 3 5 n9r3_optNet) ∧
    (∀ P : Fin 9 → F × F × F,
      ∃ (w0 w1 w2 : Fin 9),
        w0 ≠ w1 ∧ w0 ≠ w2 ∧ w1 ≠ w2 ∧
        ¬ (∃ B : ContinuousBall3 F,
            B.contains (P w0) ∧ B.contains (P w1) ∧ B.contains (P w2) ∧
            (∀ j : Fin 9, j ≠ w0 → j ≠ w1 → j ≠ w2 → ¬ B.contains (P j)))) :=
  ⟨⟨by decide,
    continuous_real_space_exact_tau (F := F) n9r3_pts 3 5
      n9r3_traceBST n9r3_bnbTree n9r3_optNet n9r3_radonCores h9_r3_exact_5⟩,
   fun P => universal_r3_tau_le_N_minus_3 9 (by decide) P⟩

/-- 三组有限点集的连续开球精确横截数为 10、12、9，对应的归一化值严格递增。
    分数匹配的有限证书另见 `MainTheorems`。 -/
theorem holy_grail_continuous_3d_balls_ladderF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] :
    HasExactContinuousBallTau F n19r4_pts 4 10 n19r4_optNet ∧
    HasExactContinuousBallTau F n28r5_pts 5 12 n28r5_optNet ∧
    HasExactContinuousBallTau F n25r6_pts 6 9 n25r6_optNet ∧
    (2 * 19 < 4 * 10) ∧ (28 * (4 * 10) < 19 * (5 * 12)) ∧ (25 * (5 * 12) < 28 * (6 * 9)) :=
  ⟨continuous_real_space_exact_tau (F := F) n19r4_pts 4 10 n19r4_traceBST n19r4_bnbTree n19r4_optNet n19r4_radonCores holy_grail_n19_r4_certified.1,
   continuous_real_space_exact_tau (F := F) n28r5_pts 5 12 n28r5_traceBST n28r5_bnbTree n28r5_optNet n28r5_radonCores holy_grail_n28_r5_certified.1,
   continuous_real_space_exact_tau (F := F) n25r6_pts 6 9 n25r6_traceBST n25r6_bnbTree n25r6_optNet n25r6_radonCores holy_grail_n25_r6_certified.1,
   holy_grail_n19_r4_certified.2.2,
   holy_grail_n28_r5_certified.2.2,
   holy_grail_n25_r6_certified.2.2⟩

end EpsNets3D
