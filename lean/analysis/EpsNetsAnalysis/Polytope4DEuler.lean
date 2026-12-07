/-
  四维凸多胞体面格 Euler–Poincaré 公式、脊面双计数（Diamond 性质）与富维面上界的无条件形式化模块：
  `EpsNetsAnalysis.Polytope4DEuler`

  核心思想（无需外部多胞体库或代数拓扑同调理论，纯内积空间与有限超平面排布归纳）：
  1. 对 `Space4 = EuclideanSpace ℝ (Fin 4)` 中任意子空间 `W` 及其相对开非空凸子集 `U ⊆ W`，
     任意有限法向列表 `ells : List Space4` 切分出的非空胞腔交错维数和恒等于 `(-1)^(finrank W)`
     （单步超平面切割满足 `(-1)^(k - 1) + (-1)^k + (-1)^k = (-1)^k`）；
  2. 将该排布恒等式同时作用于全空间 `(univ, ⊤)` 与法扇（Normal Fan）的各暴露面相对内部锥 `(coneOn, orthDiffSubspace)`，
     无条件导出任意满维四维点集的四维 Euler 公式 `f₀ - f₁ + f₂ - f₃ = 0`，以及每个三维维面上的三维 Euler 公式
     `k_F - e_F + r_F = 2`；
  3. 在二维脊面 `R` 对应的二维正交差子空间 `L(R)`（`finrank = 2`）中，取内点法向 `e₁` 与正交补方向 `e₂`，
     由边界斜率极值 `s₊* = max (-b_k / a_k)` 与 `s₋* = max (b_k / a_k)` 证明每个二维脊面恰好包含于两个三维维面
     （`∑_F r_F = 2 f₂`）；
  4. 结合词典序微扰提取极点集 `polytopeVertices S`，从任意满维有限点集 `S ⊂ ℝ⁴`（允许含凸包内部冗余点）
     无条件推出 `∑_F k_F(k_F - 3) ≤ 2n(n - 3)` 与 `#{F : k_F ≥ r} ≤ 2n(n - 3)/(s(s - 3)) ≤ 8n(n - 3)/r²`。
-/
module

public import EpsNetsAnalysis.ExposedFaces
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace EpsNets3D
noncomputable section
open Finset Submodule
open scoped RealInnerProductSpace BigOperators Classical

/-- 四维欧氏内积空间 `ℝ⁴`。 -/
abbrev Space4 := EuclideanSpace ℝ (Fin 4)

/-- 将 `Fin 4 → ℝ` 坐标向量嵌入 `Space4`。 -/
def toSpace4 (p : Fin 4 → ℝ) : Space4 :=
  WithLp.toLp 2 p

/-- 将四维线性泛函 `c` 与常数项 `t` 组装为五维齐次仿射泛函。 -/
def affineLift4 (c : Space4) (t : ℝ) : LiftSpace :=
  WithLp.toLp 2 ![c 0, c 1, c 2, c 3, t]

/-- 提取五维齐次向量的前四维线性部分。 -/
def linearPart4 (w : LiftSpace) : Space4 :=
  WithLp.toLp 2 ![w 0, w 1, w 2, w 3]

theorem homogeneous4_inner_affineLift4 (p : Fin 4 → ℝ) (c : Space4) (t : ℝ) :
    ⟪homogeneous4 p, affineLift4 c t⟫ = ⟪toSpace4 p, c⟫ + t := by
  simp [homogeneous4, affineLift4, toSpace4, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

theorem homogeneous4_inner_eq_linearPart4 (p : Fin 4 → ℝ) (w : LiftSpace) :
    ⟪homogeneous4 p, w⟫ = ⟪toSpace4 p, linearPart4 w⟫ + w 4 := by
  simp [homogeneous4, linearPart4, toSpace4, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

/-! ### 1. 有限超平面排布的相对开凸集交错维数和恒等式 -/

/-- 子空间 `W` 中子集 `U` 的相对度量开性谓词。 -/
def IsRelOpen4 (W : Submodule ℝ Space4) (U : Set Space4) : Prop :=
  ∀ x ∈ U, ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ W, ‖y - x‖ < δ → y ∈ U

/-- 有限超平面列表对 `(U, W)` 递归切分后的非空胞腔交错维数和。 -/
def arrSum (U : Set Space4) (W : Submodule ℝ Space4) : List Space4 → ℤ
  | [] => if U.Nonempty then (-1 : ℤ) ^ (Module.finrank ℝ W) else 0
  | v :: rest =>
      arrSum {c ∈ U | ⟪c, v⟫ = 0} (W ⊓ (Submodule.span ℝ {v})ᗮ) rest +
      arrSum {c ∈ U | 0 < ⟪c, v⟫} W rest +
      arrSum {c ∈ U | ⟪c, v⟫ < 0} W rest

private theorem arrSum_of_empty {U : Set Space4} (W : Submodule ℝ Space4)
    (ells : List Space4) (hU : ¬ U.Nonempty) :
    arrSum U W ells = 0 := by
  induction ells generalizing U W with
  | nil => simp [arrSum, hU]
  | cons v rest ih =>
      have h0 : ¬ ({c ∈ U | ⟪c, v⟫ = 0} : Set Space4).Nonempty := fun ⟨x, hx⟩ => hU ⟨x, hx.1⟩
      have hp : ¬ ({c ∈ U | 0 < ⟪c, v⟫} : Set Space4).Nonempty := fun ⟨x, hx⟩ => hU ⟨x, hx.1⟩
      have hn : ¬ ({c ∈ U | ⟪c, v⟫ < 0} : Set Space4).Nonempty := fun ⟨x, hx⟩ => hU ⟨x, hx.1⟩
      simp [arrSum, ih _ h0, ih _ hp, ih _ hn]

private theorem isRelOpen4_zero (W : Submodule ℝ Space4) (U : Set Space4) (v : Space4)
    (hopen : IsRelOpen4 W U) :
    IsRelOpen4 (W ⊓ (Submodule.span ℝ {v})ᗮ) {c ∈ U | ⟪c, v⟫ = 0} := by
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := hopen x hx.1
  refine ⟨δ, hδ, fun y hy hnorm => ⟨hball y hy.1 hnorm, ?_⟩⟩
  have hmem : v ∈ Submodule.span ℝ ({v} : Set Space4) := Submodule.subset_span (Set.mem_singleton v)
  have horth := (Submodule.mem_orthogonal (Submodule.span ℝ ({v} : Set Space4)) y).mp hy.2 v hmem
  simpa [real_inner_comm] using horth

private theorem isRelOpen4_pos (W : Submodule ℝ Space4) (U : Set Space4) (v : Space4)
    (hopen : IsRelOpen4 W U) :
    IsRelOpen4 W {c ∈ U | 0 < ⟪c, v⟫} := by
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := hopen x hx.1
  have hxv : 0 < ⟪x, v⟫ := hx.2
  let δ' : ℝ := min δ (⟪x, v⟫ / (‖v‖ + 1))
  have hδ' : 0 < δ' := lt_min hδ (div_pos hxv (by positivity))
  refine ⟨δ', hδ', fun y hy hnorm => ⟨hball y hy (lt_of_lt_of_le hnorm (min_le_left _ _)), ?_⟩⟩
  have hlt : ‖y - x‖ < ⟪x, v⟫ / (‖v‖ + 1) := lt_of_lt_of_le hnorm (min_le_right _ _)
  have hcs : |⟪y - x, v⟫| ≤ ‖y - x‖ * ‖v‖ := abs_real_inner_le_norm (y - x) v
  have hmul : ‖y - x‖ * ‖v‖ < ⟪x, v⟫ := by
    have h1 : ‖y - x‖ * (‖v‖ + 1) < ⟪x, v⟫ := (lt_div_iff₀ (by positivity)).mp hlt
    nlinarith [norm_nonneg (y - x), norm_nonneg v]
  have hdiff : -⟪x, v⟫ < ⟪y - x, v⟫ := (abs_lt.mp (lt_of_le_of_lt hcs hmul)).1
  have heq : ⟪y, v⟫ = ⟪x, v⟫ + ⟪y - x, v⟫ := by rw [inner_sub_left]; ring
  linarith

private theorem isRelOpen4_neg (W : Submodule ℝ Space4) (U : Set Space4) (v : Space4)
    (hopen : IsRelOpen4 W U) :
    IsRelOpen4 W {c ∈ U | ⟪c, v⟫ < 0} := by
  have h := isRelOpen4_pos W U (-v) hopen
  convert h using 1
  ext c; simp [inner_neg_right]

private theorem finrank_inf_orth_add_one (W : Submodule ℝ Space4) (v w : Space4)
    (hw : w ∈ W) (hwv : ⟪w, v⟫ ≠ 0) :
    Module.finrank ℝ (W ⊓ (Submodule.span ℝ {v})ᗮ : Submodule ℝ Space4) + 1 =
      Module.finrank ℝ W := by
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

/-- **有限超平面排布相对开凸集交错维数不变性定理**：
    任意相对开非空凸集 `U ⊆ W` 在任意有限超平面切割下的非空胞腔交错维数和恒等于 `(-1)^(finrank W)`。 -/
theorem arrSum_open_convex (ells : List Space4) (U : Set Space4) (W : Submodule ℝ Space4)
    (hUW : U ⊆ (W : Set Space4)) (hne : U.Nonempty) (hconv : Convex ℝ U) (hopen : IsRelOpen4 W U) :
    arrSum U W ells = (-1 : ℤ) ^ (Module.finrank ℝ W) := by
  induction ells generalizing U W with
  | nil => simp [arrSum, hne]
  | cons v rest ih =>
      simp only [arrSum]
      let U0 : Set Space4 := {c ∈ U | ⟪c, v⟫ = 0}
      let Up : Set Space4 := {c ∈ U | 0 < ⟪c, v⟫}
      let Un : Set Space4 := {c ∈ U | ⟪c, v⟫ < 0}
      let W0 : Submodule ℝ Space4 := W ⊓ (Submodule.span ℝ {v})ᗮ
      change arrSum U0 W0 rest + arrSum Up W rest + arrSum Un W rest = _
      by_cases hall0 : ∀ y ∈ W, ⟪y, v⟫ = 0
      · have hW0 : W0 = W := inf_eq_left.mpr (fun y hy =>
          (Submodule.mem_orthogonal _ _).mpr fun u hu => by
            rw [Submodule.mem_span_singleton] at hu
            obtain ⟨a, rfl⟩ := hu
            rw [real_inner_smul_left, real_inner_comm, hall0 y hy, mul_zero])
        have hU0 : U0 = U := Set.sep_eq_self_iff_mem_true.mpr (fun c hc => hall0 c (hUW hc))
        have hUp : ¬ Up.Nonempty := fun ⟨c, hc⟩ => by linarith [hall0 c (hUW hc.1), hc.2]
        have hUn : ¬ Un.Nonempty := fun ⟨c, hc⟩ => by linarith [hall0 c (hUW hc.1), hc.2]
        rw [hU0, hW0, ih U W hUW hne hconv hopen, arrSum_of_empty W rest hUp,
          arrSum_of_empty W rest hUn]
        ring
      · push Not at hall0
        obtain ⟨w, hwW, hwv⟩ := hall0
        have hrank := finrank_inf_orth_add_one W v w hwW hwv
        have hconv0 : Convex ℝ U0 := by
          intro a ha b hb t s ht hs hts
          refine ⟨hconv ha.1 hb.1 ht hs hts, ?_⟩
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ha.2, hb.2]; ring
        have hconvP : Convex ℝ Up := by
          intro a ha b hb t s ht hs hts
          refine ⟨hconv ha.1 hb.1 ht hs hts, ?_⟩
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
          rcases lt_or_eq_of_le ht with ht' | rfl
          · nlinarith [mul_pos ht' ha.2, mul_nonneg hs hb.2.le]
          · have hs1 : s = 1 := by linarith
            rw [hs1]; linarith [hb.2]
        have hconvN : Convex ℝ Un := by
          intro a ha b hb t s ht hs hts
          refine ⟨hconv ha.1 hb.1 ht hs hts, ?_⟩
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
          rcases lt_or_eq_of_le ht with ht' | rfl
          · nlinarith [mul_neg_of_pos_of_neg ht' ha.2, mul_nonpos_of_nonneg_of_nonpos hs hb.2.le]
          · have hs1 : s = 1 := by linarith
            rw [hs1]; linarith [hb.2]
        have hUW0 : U0 ⊆ (W0 : Set Space4) := by
          intro c hc
          refine ⟨hUW hc.1, (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_⟩
          rw [Submodule.mem_span_singleton] at hu
          obtain ⟨a, rfl⟩ := hu
          rw [real_inner_smul_left, real_inner_comm, hc.2, mul_zero]
        by_cases h0ne : U0.Nonempty
        · obtain ⟨x0, hx0⟩ := h0ne
          obtain ⟨δ, hδ, hball⟩ := hopen x0 hx0.1
          let wPos : Space4 := if 0 < ⟪w, v⟫ then w else -w
          have hwPosW : wPos ∈ W := by
            dsimp [wPos]
            split_ifs
            · exact hwW
            · exact W.neg_mem hwW
          have hwPos_gt : 0 < ⟪wPos, v⟫ := by
            dsimp [wPos]; split_ifs with h
            · exact h
            · rw [inner_neg_left]
              rcases lt_or_gt_of_ne hwv with hlt | hgt
              · linarith
              · exact absurd hgt h
          let ε : ℝ := δ / (2 * (‖wPos‖ + 1))
          have hε : 0 < ε := div_pos hδ (by positivity)
          have hnorm_lt : ‖ε • wPos‖ < δ := by
            rw [norm_smul, Real.norm_of_nonneg hε.le]
            have h1 : ε * (2 * (‖wPos‖ + 1)) = δ := div_mul_cancel₀ δ (by positivity)
            nlinarith [norm_nonneg wPos]
          have hp_ne : Up.Nonempty := by
            refine ⟨x0 + ε • wPos, hball _ (W.add_mem (hUW hx0.1) (W.smul_mem ε hwPosW)) (by simpa), ?_⟩
            rw [inner_add_left, real_inner_smul_left, hx0.2, zero_add]
            exact mul_pos hε hwPos_gt
          have hn_ne : Un.Nonempty := by
            refine ⟨x0 - ε • wPos, hball _ (W.sub_mem (hUW hx0.1) (W.smul_mem ε hwPosW))
              (by simpa [sub_eq_add_neg, norm_neg]), ?_⟩
            rw [inner_sub_left, real_inner_smul_left, hx0.2, zero_sub, neg_lt_zero]
            exact mul_pos hε hwPos_gt
          rw [ih U0 W0 hUW0 ⟨x0, hx0⟩ hconv0 (isRelOpen4_zero W U v hopen),
              ih Up W (fun c hc => hUW hc.1) hp_ne hconvP (isRelOpen4_pos W U v hopen),
              ih Un W (fun c hc => hUW hc.1) hn_ne hconvN (isRelOpen4_neg W U v hopen),
              ← hrank, pow_succ]
          ring
        · rw [arrSum_of_empty W0 rest h0ne]
          -- 当 U0 为空时，由凸性 Up 与 Un 不能同时非空，但由 U 非空必恰有一者非空
          have h_not_both : ¬ (Up.Nonempty ∧ Un.Nonempty) := by
            rintro ⟨⟨xp, hxpU, hxp⟩, ⟨xn, hxnU, hxn⟩⟩
            let a : ℝ := ⟪xp, v⟫
            let b : ℝ := -⟪xn, v⟫
            have ha : 0 < a := hxp
            have hb : 0 < b := neg_pos.mpr hxn
            have hab : 0 < a + b := add_pos ha hb
            let z : Space4 := (b / (a + b)) • xp + (a / (a + b)) • xn
            have hzU : z ∈ U := hconv hxpU hxnU (div_nonneg hb.le hab.le) (div_nonneg ha.le hab.le)
              (by field_simp [hab.ne']; ring)
            have hzv : ⟪z, v⟫ = 0 := by
              dsimp [z, a, b]
              rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
              field_simp [hab.ne']; ring
            exact h0ne ⟨z, hzU, hzv⟩
          obtain ⟨x, hxU⟩ := hne
          rcases lt_trichotomy ⟪x, v⟫ 0 with hlt | heq | hgt
          · have hn_ne : Un.Nonempty := ⟨x, hxU, hlt⟩
            have hp_empty : ¬ Up.Nonempty := fun hp => h_not_both ⟨hp, hn_ne⟩
            rw [arrSum_of_empty W rest hp_empty,
                ih Un W (fun c hc => hUW hc.1) hn_ne hconvN (isRelOpen4_neg W U v hopen)]
            ring
          · exact absurd ⟨x, hxU, heq⟩ h0ne
          · have hp_ne : Up.Nonempty := ⟨x, hxU, hgt⟩
            have hn_empty : ¬ Un.Nonempty := fun hn => h_not_both ⟨hp_ne, hn⟩
            rw [ih Up W (fun c hc => hUW hc.1) hp_ne hconvP (isRelOpen4_pos W U v hopen),
                arrSum_of_empty W rest hn_empty]
            ring

/-! ### 2. 排布叶子胞腔展开与法扇（Normal Fan）的普遍四维交错和恒等式 -/

/-- 自顶向下展开超平面排布叶子胞腔列表 `(C, L)`。 -/
def arrCellsAux (C : Set Space4) (L : Submodule ℝ Space4) :
    List Space4 → List (Set Space4 × Submodule ℝ Space4)
  | [] => [(C, L)]
  | v :: rest =>
      arrCellsAux {c ∈ C | ⟪c, v⟫ = 0} (L ⊓ (Submodule.span ℝ {v})ᗮ) rest ++
      arrCellsAux {c ∈ C | 0 < ⟪c, v⟫} L rest ++
      arrCellsAux {c ∈ C | ⟪c, v⟫ < 0} L rest

private theorem arrCellsAux_mono (C : Set Space4) (L : Submodule ℝ Space4) (ells : List Space4) :
    ∀ p ∈ arrCellsAux C L ells, p.1 ⊆ C ∧ p.2 ≤ L := by
  induction ells generalizing C L with
  | nil =>
      intro p hp
      simp only [arrCellsAux, List.mem_singleton] at hp
      subst hp
      exact ⟨Set.Subset.rfl, le_rfl⟩
  | cons v rest ih =>
      intro p hp
      simp only [arrCellsAux, List.mem_append] at hp
      rcases hp with (h0 | hp') | hn
      · obtain ⟨hs, hl⟩ := ih _ _ p h0
        exact ⟨hs.trans (fun _ hx => hx.1), hl.trans inf_le_left⟩
      · obtain ⟨hs, hl⟩ := ih _ _ p hp'
        exact ⟨hs.trans (fun _ hx => hx.1), hl⟩
      · obtain ⟨hs, hl⟩ := ih _ _ p hn
        exact ⟨hs.trans (fun _ hx => hx.1), hl⟩

private theorem arrCellsAux_sign_uniform (C : Set Space4) (L : Submodule ℝ Space4)
    (ells : List Space4) :
    ∀ p ∈ arrCellsAux C L ells, ∀ w ∈ ells,
      ((∀ c ∈ p.1, ⟪c, w⟫ = 0) ∧ p.2 ≤ (Submodule.span ℝ {w})ᗮ) ∨
      (∀ c ∈ p.1, 0 < ⟪c, w⟫) ∨
      (∀ c ∈ p.1, ⟪c, w⟫ < 0) := by
  induction ells generalizing C L with
  | nil => intro _ _ _ hw; cases hw
  | cons v rest ih =>
      intro p hp w hw
      simp only [arrCellsAux, List.mem_append] at hp
      rcases List.mem_cons.mp hw with rfl | hw_rest
      · rcases hp with (h0 | hp') | hn
        · obtain ⟨hs, hl⟩ := arrCellsAux_mono _ _ rest p h0
          exact Or.inl ⟨fun c hc => (hs hc).2, hl.trans inf_le_right⟩
        · obtain ⟨hs, _⟩ := arrCellsAux_mono _ _ rest p hp'
          exact Or.inr (Or.inl fun c hc => (hs hc).2)
        · obtain ⟨hs, _⟩ := arrCellsAux_mono _ _ rest p hn
          exact Or.inr (Or.inr fun c hc => (hs hc).2)
      · rcases hp with (h0 | hp') | hn
        · exact ih _ _ p h0 w hw_rest
        · exact ih _ _ p hp' w hw_rest
        · exact ih _ _ p hn w hw_rest

private theorem arrSum_eq_cellsAux_sum (ells : List Space4) (U C : Set Space4)
    (W L : Submodule ℝ Space4) :
    arrSum (U ∩ C) (W ⊓ L) ells =
      ((arrCellsAux C L ells).map fun p =>
        if (U ∩ p.1).Nonempty then (-1 : ℤ) ^ (Module.finrank ℝ (W ⊓ p.2 : Submodule ℝ Space4)) else 0).sum := by
  induction ells generalizing C L with
  | nil => simp [arrSum, arrCellsAux]
  | cons v rest ih =>
      have hset0 : {c ∈ U ∩ C | ⟪c, v⟫ = 0} = U ∩ {c ∈ C | ⟪c, v⟫ = 0} := by
        ext c; constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      have hsetP : {c ∈ U ∩ C | 0 < ⟪c, v⟫} = U ∩ {c ∈ C | 0 < ⟪c, v⟫} := by
        ext c; constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      have hsetN : {c ∈ U ∩ C | ⟪c, v⟫ < 0} = U ∩ {c ∈ C | ⟪c, v⟫ < 0} := by
        ext c; constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      have hsub0 : (W ⊓ L) ⊓ (Submodule.span ℝ {v})ᗮ = W ⊓ (L ⊓ (Submodule.span ℝ {v})ᗮ) :=
        inf_assoc _ _ _
      simp only [arrSum, arrCellsAux, hset0, hsetP, hsetN, hsub0, ih, List.map_append,
        List.sum_append]

private theorem finset_sum_list_sum_comm {α β : Type*} (F : Finset α) (xs : List β) (g : α → β → ℤ) :
    (∑ a ∈ F, (xs.map (g a)).sum) = (xs.map fun x => ∑ a ∈ F, g a x).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [Finset.sum_add_distrib, ih]

/-- 点集 `P` 在非空索引子集 `S` 上沿泛函 `c` 的极小点下标集。 -/
def argminOn {n : ℕ} (P : Fin n → Fin 4 → ℝ) (S : Finset (Fin n)) (c : Space4) : Finset (Fin n) :=
  S.filter fun i => ∀ j ∈ S, ⟪toSpace4 (P i), c⟫ ≤ ⟪toSpace4 (P j), c⟫

/-- `P` 限制在 `S` 上的全体暴露面（极小点下标集）族。 -/
def exposedFacesOn {n : ℕ} (P : Fin n → Fin 4 → ℝ) (S : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  S.powerset.filter fun F => ∃ c : Space4, argminOn P S c = F

/-- 暴露面 `F` 在法扇中的相对内部开锥 `{c | argminOn P S c = F}`。 -/
def coneOn {n : ℕ} (P : Fin n → Fin 4 → ℝ) (S F : Finset (Fin n)) : Set Space4 :=
  {c : Space4 | argminOn P S c = F}

/-- 顶点子集 `F` 的正交差子空间 `{c ∈ ℝ⁴ | ∀ i, j ∈ F, ⟪c, P i - P j⟫ = 0}`。 -/
def orthDiffSubspace {n : ℕ} (P : Fin n → Fin 4 → ℝ) (F : Finset (Fin n)) :
    Submodule ℝ Space4 :=
  ⨅ i ∈ F, ⨅ j ∈ F, (Submodule.span ℝ {toSpace4 (P i) - toSpace4 (P j)})ᗮ

theorem mem_orthDiffSubspace {n : ℕ} (P : Fin n → Fin 4 → ℝ) (F : Finset (Fin n)) (c : Space4) :
    c ∈ orthDiffSubspace P F ↔
      ∀ i ∈ F, ∀ j ∈ F, ⟪c, toSpace4 (P i) - toSpace4 (P j)⟫ = 0 := by
  simp only [orthDiffSubspace, Submodule.mem_iInf]
  refine ⟨fun h i hi j hj => ?_, fun h i hi j hj => ?_⟩
  · have hmem : toSpace4 (P i) - toSpace4 (P j) ∈
        Submodule.span ℝ ({toSpace4 (P i) - toSpace4 (P j)} : Set Space4) :=
      Submodule.subset_span (Set.mem_singleton _)
    have h0 := (Submodule.mem_orthogonal _ c).mp (h i hi j hj) _ hmem
    simpa [real_inner_comm] using h0
  · refine (Submodule.mem_orthogonal _ c).mpr fun u hu => ?_
    rw [Submodule.mem_span_singleton] at hu
    obtain ⟨a, rfl⟩ := hu
    rw [real_inner_smul_left, real_inner_comm, h i hi j hj, mul_zero]

theorem argminOn_subset {n : ℕ} (P : Fin n → Fin 4 → ℝ) (S : Finset (Fin n)) (c : Space4) :
    argminOn P S c ⊆ S :=
  filter_subset _ _

theorem argminOn_nonempty {n : ℕ} (P : Fin n → Fin 4 → ℝ) {S : Finset (Fin n)}
    (hS : S.Nonempty) (c : Space4) :
    (argminOn P S c).Nonempty := by
  obtain ⟨i, hiS, hmin⟩ := exists_min_image S (fun j => ⟪toSpace4 (P j), c⟫) hS
  exact ⟨i, mem_filter.mpr ⟨hiS, hmin⟩⟩

theorem mem_exposedFacesOn_iff {n : ℕ} (P : Fin n → Fin 4 → ℝ) (S F : Finset (Fin n)) :
    F ∈ exposedFacesOn P S ↔ ∃ c : Space4, argminOn P S c = F := by
  simp only [exposedFacesOn, mem_filter, mem_powerset]
  refine ⟨fun h => h.2, fun ⟨c, hc⟩ => ⟨hc ▸ argminOn_subset P S c, c, hc⟩⟩

theorem argminOn_lt_of_not_mem {n : ℕ} (P : Fin n → Fin 4 → ℝ) {S : Finset (Fin n)}
    {c : Space4} {i k : Fin n} (hi : i ∈ argminOn P S c) (hkS : k ∈ S) (hk : k ∉ argminOn P S c) :
    ⟪toSpace4 (P i), c⟫ < ⟪toSpace4 (P k), c⟫ := by
  have hle : ⟪toSpace4 (P i), c⟫ ≤ ⟪toSpace4 (P k), c⟫ := (mem_filter.mp hi).2 k hkS
  refine lt_of_le_of_ne hle fun heq => hk (mem_filter.mpr ⟨hkS, fun j hjS => ?_⟩)
  linarith [(mem_filter.mp hi).2 j hjS]

private theorem coneOn_subset_orthDiff {n : ℕ} (P : Fin n → Fin 4 → ℝ) (S F : Finset (Fin n)) :
    coneOn P S F ⊆ (orthDiffSubspace P F : Set Space4) := by
  intro c hc
  change argminOn P S c = F at hc
  rw [SetLike.mem_coe, mem_orthDiffSubspace]
  intro i hi j hj
  rw [← hc] at hi hj
  have h1 := (mem_filter.mp hi).2 j (mem_filter.mp hj).1
  have h2 := (mem_filter.mp hj).2 i (mem_filter.mp hi).1
  rw [real_inner_comm, inner_sub_left]
  linarith

private theorem coneOn_convex {n : ℕ} (P : Fin n → Fin 4 → ℝ) {S F : Finset (Fin n)}
    (hS : S.Nonempty) :
    Convex ℝ (coneOn P S F) := by
  intro c1 hc1 c2 hc2 a b ha hb hab
  change argminOn P S c1 = F at hc1
  change argminOn P S c2 = F at hc2
  change argminOn P S (a • c1 + b • c2) = F
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hc2
  · obtain ⟨i0, hi0_c1⟩ := argminOn_nonempty P hS c1
    have hi0F : i0 ∈ F := hc1 ▸ hi0_c1
    have hi0_c2 : i0 ∈ argminOn P S c2 := hc2.symm ▸ hi0F
    ext k
    simp only [argminOn, mem_filter]
    constructor
    · rintro ⟨hkS, hmin⟩
      by_contra hkF
      have hk_not1 : k ∉ argminOn P S c1 := hc1.symm ▸ hkF
      have hlt1 : ⟪toSpace4 (P i0), c1⟫ < ⟪toSpace4 (P k), c1⟫ :=
        argminOn_lt_of_not_mem P hi0_c1 hkS hk_not1
      have hle2 : ⟪toSpace4 (P i0), c2⟫ ≤ ⟪toSpace4 (P k), c2⟫ :=
        (mem_filter.mp hi0_c2).2 k hkS
      have hcomb := hmin i0 (mem_filter.mp hi0_c1).1
      simp only [inner_add_right, real_inner_smul_right] at hcomb
      nlinarith
    · intro hkF
      have hk1 : k ∈ argminOn P S c1 := hc1.symm ▸ hkF
      have hk2 : k ∈ argminOn P S c2 := hc2.symm ▸ hkF
      refine ⟨(mem_filter.mp hk1).1, fun j hjS => ?_⟩
      simp only [inner_add_right, real_inner_smul_right]
      nlinarith [(mem_filter.mp hk1).2 j hjS, (mem_filter.mp hk2).2 j hjS]

private theorem coneOn_isRelOpen4 {n : ℕ} (P : Fin n → Fin 4 → ℝ) {S F : Finset (Fin n)}
    (hS : S.Nonempty) :
    IsRelOpen4 (orthDiffSubspace P F) (coneOn P S F) := by
  intro x hx
  change argminOn P S x = F at hx
  obtain ⟨i0, hi0_x⟩ := argminOn_nonempty P hS x
  have hi0F : i0 ∈ F := hx ▸ hi0_x
  have hi0S : i0 ∈ S := (mem_filter.mp hi0_x).1
  by_cases hSF : (S \ F).Nonempty
  · let gapFn (k : Fin n) : ℝ := ⟪toSpace4 (P k) - toSpace4 (P i0), x⟫
    let normFn (k : Fin n) : ℝ := ‖toSpace4 (P k) - toSpace4 (P i0)‖
    let g : ℝ := (S \ F).inf' hSF gapFn
    let M : ℝ := (S \ F).sup' hSF normFn
    have hg_pos : 0 < g := by
      rw [Finset.lt_inf'_iff]
      intro k hk
      obtain ⟨hkS, hkF⟩ := mem_sdiff.mp hk
      have hlt := argminOn_lt_of_not_mem P hi0_x hkS (hx.symm ▸ hkF)
      dsimp [gapFn]; rw [inner_sub_left]; linarith
    obtain ⟨k0, hk0⟩ := hSF
    have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (Finset.le_sup' normFn hk0)
    let δ : ℝ := g / (M + 1)
    refine ⟨δ, div_pos hg_pos (by positivity), fun y hyW hnorm => ?_⟩
    change argminOn P S y = F
    have hy_orth := (mem_orthDiffSubspace P F y).mp hyW
    have hy_const : ∀ i ∈ F, ⟪toSpace4 (P i), y⟫ = ⟪toSpace4 (P i0), y⟫ := by
      intro i hi
      have h0 := hy_orth i hi i0 hi0F
      rw [real_inner_comm, inner_sub_left] at h0
      linarith
    have hy_gt : ∀ k ∈ S \ F, ⟪toSpace4 (P i0), y⟫ < ⟪toSpace4 (P k), y⟫ := by
      intro k hk
      have hgk : g ≤ gapFn k := Finset.inf'_le gapFn hk
      have hMk : normFn k ≤ M := Finset.le_sup' normFn hk
      have hcs : |⟪toSpace4 (P k) - toSpace4 (P i0), y - x⟫| ≤ normFn k * ‖y - x‖ :=
        abs_real_inner_le_norm _ _
      have hmul : normFn k * ‖y - x‖ < g := by
        have h1 : ‖y - x‖ * (M + 1) < g := (lt_div_iff₀ (by positivity)).mp hnorm
        nlinarith [norm_nonneg (y - x), norm_nonneg (toSpace4 (P k) - toSpace4 (P i0))]
      have hdiff : -g < ⟪toSpace4 (P k) - toSpace4 (P i0), y - x⟫ :=
        (abs_lt.mp (lt_of_le_of_lt hcs hmul)).1
      have hid : ⟪toSpace4 (P k), y⟫ - ⟪toSpace4 (P i0), y⟫ =
          gapFn k + ⟪toSpace4 (P k) - toSpace4 (P i0), y - x⟫ := by
        dsimp [gapFn]
        have hyx : y = x + (y - x) := by abel
        calc ⟪toSpace4 (P k), y⟫ - ⟪toSpace4 (P i0), y⟫
            = ⟪toSpace4 (P k) - toSpace4 (P i0), y⟫ := (inner_sub_left _ _ _).symm
          _ = ⟪toSpace4 (P k) - toSpace4 (P i0), x + (y - x)⟫ := by rw [← hyx]
          _ = ⟪toSpace4 (P k) - toSpace4 (P i0), x⟫ + ⟪toSpace4 (P k) - toSpace4 (P i0), y - x⟫ :=
              inner_add_right _ _ _
      linarith
    ext i
    simp only [argminOn, mem_filter]
    constructor
    · rintro ⟨hiS, hmin⟩
      by_contra hiF
      have hlt := hy_gt i (mem_sdiff.mpr ⟨hiS, hiF⟩)
      linarith [hmin i0 hi0S]
    · intro hiF
      have hiS : i ∈ S := (hx ▸ argminOn_subset P S x) hiF
      refine ⟨hiS, fun j hjS => ?_⟩
      rw [hy_const i hiF]
      by_cases hjF : j ∈ F
      · rw [hy_const j hjF]
      · exact (hy_gt j (mem_sdiff.mpr ⟨hjS, hjF⟩)).le
  · -- S \ F 为空，而 F ⊆ S，故 F = S
    have hFS : F = S := Subset.antisymm (hx ▸ argminOn_subset P S x)
      (sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hSF))
    refine ⟨1, zero_lt_one, fun y hyW _ => ?_⟩
    change argminOn P S y = F
    rw [hFS] at hyW ⊢
    have hy_orth := (mem_orthDiffSubspace P S y).mp hyW
    ext i
    simp only [argminOn, mem_filter, and_iff_left_iff_imp]
    intro hiS j hjS
    have h0 := hy_orth i hiS j hjS
    rw [real_inner_comm, inner_sub_left] at h0
    linarith

/-- **任意非空四维点子集的法扇 Euler–Poincaré 恒等式**：
    对 `ℝ⁴` 中任意索引点集 `P` 与非空子集 `S`，其全体暴露面的正交差子空间交错维数和恒等于 `1`！ -/
theorem exposedFacesOn_euler_sum {n : ℕ} (P : Fin n → Fin 4 → ℝ) {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    (∑ F ∈ exposedFacesOn P S, (-1 : ℤ) ^ (Module.finrank ℝ (orthDiffSubspace P F))) = 1 := by
  let ells : List Space4 :=
    S.toList.flatMap fun i => S.toList.map fun j => toSpace4 (P i) - toSpace4 (P j)
  have hmem_ells : ∀ i ∈ S, ∀ j ∈ S, toSpace4 (P i) - toSpace4 (P j) ∈ ells := by
    intro i hi j hj
    exact List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr hi,
      List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩⟩
  -- 1. 全空间 (Set.univ, ⊤) 的排布交错和等于 (-1)^4 = 1
  have htop_open : IsRelOpen4 (⊤ : Submodule ℝ Space4) Set.univ :=
    fun _ _ => ⟨1, zero_lt_one, fun _ _ _ => Set.mem_univ _⟩
  have h_univ_sum : arrSum Set.univ (⊤ : Submodule ℝ Space4) ells = 1 := by
    rw [arrSum_open_convex ells Set.univ ⊤ (fun _ _ => Submodule.mem_top) Set.univ_nonempty
      convex_univ htop_open]
    have h4 : Module.finrank ℝ (⊤ : Submodule ℝ Space4) = 4 := by
      rw [finrank_top, finrank_euclideanSpace_fin]
    rw [h4]; norm_num
  -- 2. 每个暴露面 F 的法扇锥交错和等于 (-1)^(finrank L(F))
  have h_face_sum : ∀ F ∈ exposedFacesOn P S,
      (-1 : ℤ) ^ (Module.finrank ℝ (orthDiffSubspace P F)) =
        arrSum (coneOn P S F) (orthDiffSubspace P F) ells := by
    intro F hF
    obtain ⟨c0, hc0⟩ := (mem_exposedFacesOn_iff P S F).mp hF
    exact (arrSum_open_convex ells (coneOn P S F) (orthDiffSubspace P F)
      (coneOn_subset_orthDiff P S F) ⟨c0, hc0⟩ (coneOn_convex P hS)
      (coneOn_isRelOpen4 P hS)).symm
  rw [Finset.sum_congr rfl h_face_sum]
  -- 3. 两侧同时按 arrCellsAux Set.univ ⊤ ells 展开并交换求和顺序
  have h_lhs_expand : ∀ F ∈ exposedFacesOn P S,
      arrSum (coneOn P S F) (orthDiffSubspace P F) ells =
        ((arrCellsAux Set.univ ⊤ ells).map fun p =>
          if (coneOn P S F ∩ p.1).Nonempty then
            (-1 : ℤ) ^ (Module.finrank ℝ (orthDiffSubspace P F ⊓ p.2 : Submodule ℝ Space4))
          else 0).sum := by
    intro F _
    have h1 := arrSum_eq_cellsAux_sum ells (coneOn P S F) Set.univ (orthDiffSubspace P F) ⊤
    simpa [Set.inter_univ, inf_top_eq] using h1
  rw [Finset.sum_congr rfl h_lhs_expand, finset_sum_list_sum_comm]
  refine Eq.trans ?_ h_univ_sum
  have h_rhs_expand := arrSum_eq_cellsAux_sum ells Set.univ Set.univ (⊤ : Submodule ℝ Space4) ⊤
  simp only [Set.univ_inter, top_inf_eq] at h_rhs_expand
  rw [h_rhs_expand]
  -- 4. 对每个排布叶子胞腔 p = (C, L)，证明内层关于 F 的求和恰好等于全空间指示项
  congr 1
  apply List.map_congr_left
  intro p hp
  by_cases hp_ne : p.1.Nonempty
  · rcases hp_ne with ⟨c0, hc0⟩
    have hp_ne' : p.1.Nonempty := ⟨c0, hc0⟩
    let F0 : Finset (Fin n) := argminOn P S c0
    have hF0_mem : F0 ∈ exposedFacesOn P S := (mem_exposedFacesOn_iff P S F0).mpr ⟨c0, rfl⟩
    -- 证明 p.1 上所有点的 argminOn P S 恒等于 F0
    have h_uniform : ∀ c ∈ p.1, argminOn P S c = F0 := by
      intro c hc
      ext i
      simp only [argminOn, F0, mem_filter]
      refine and_congr_right fun hiS => ⟨fun h j hjS => ?_, fun h j hjS => ?_⟩
      · have hij := arrCellsAux_sign_uniform Set.univ ⊤ ells p hp _ (hmem_ells i hiS j hjS)
        have h_c : ⟪toSpace4 (P i), c⟫ ≤ ⟪toSpace4 (P j), c⟫ := h j hjS
        rcases hij with ⟨hz, _⟩ | hpos | hneg
        · have h0 := hz c0 hc0; rw [real_inner_comm, inner_sub_left] at h0; linarith
        · have hc_pos := hpos c hc; rw [real_inner_comm, inner_sub_left] at hc_pos; linarith
        · have hc0_neg := hneg c0 hc0; rw [real_inner_comm, inner_sub_left] at hc0_neg; linarith
      · have hij := arrCellsAux_sign_uniform Set.univ ⊤ ells p hp _ (hmem_ells i hiS j hjS)
        have h_c0 : ⟪toSpace4 (P i), c0⟫ ≤ ⟪toSpace4 (P j), c0⟫ := h j hjS
        rcases hij with ⟨hz, _⟩ | hpos | hneg
        · have h0 := hz c hc; rw [real_inner_comm, inner_sub_left] at h0; linarith
        · have hc0_pos := hpos c0 hc0; rw [real_inner_comm, inner_sub_left] at hc0_pos; linarith
        · have hc_neg := hneg c hc; rw [real_inner_comm, inner_sub_left] at hc_neg; linarith
    -- 同时证明 p.2 ≤ orthDiffSubspace P F0
    have hL_le : p.2 ≤ orthDiffSubspace P F0 := by
      intro y hy
      rw [mem_orthDiffSubspace]
      intro i hi j hj
      have hiS : i ∈ S := argminOn_subset P S c0 hi
      have hjS : j ∈ S := argminOn_subset P S c0 hj
      have hc0_eq : ⟪c0, toSpace4 (P i) - toSpace4 (P j)⟫ = 0 := by
        have h1 := (mem_filter.mp hi).2 j hjS
        have h2 := (mem_filter.mp hj).2 i hiS
        rw [real_inner_comm, inner_sub_left]; linarith
      rcases arrCellsAux_sign_uniform Set.univ ⊤ ells p hp _ (hmem_ells i hiS j hjS) with
        ⟨_, hle⟩ | hpos | hneg
      · let Sij : Submodule ℝ Space4 := Submodule.span ℝ {toSpace4 (P i) - toSpace4 (P j)}
        have hmem : toSpace4 (P i) - toSpace4 (P j) ∈ Sij :=
          Submodule.subset_span (Set.mem_singleton _)
        have horth := (Submodule.mem_orthogonal Sij y).mp (hle hy) _ hmem
        simpa [real_inner_comm] using horth
      · linarith [hpos c0 hc0]
      · linarith [hneg c0 hc0]
    rw [Finset.sum_eq_single F0]
    · have h_inter_ne : (coneOn P S F0 ∩ p.1).Nonempty := ⟨c0, rfl, hc0⟩
      have h_inf : orthDiffSubspace P F0 ⊓ p.2 = p.2 := inf_eq_right.mpr hL_le
      simp only [h_inter_ne, hp_ne', ↓reduceIte]
      rw [h_inf, top_inf_eq]
    · intro F _ hF_ne
      have h_disj : ¬ (coneOn P S F ∩ p.1).Nonempty := by
        rintro ⟨c, hcF, hcp⟩
        exact hF_ne ((hcF : argminOn P S c = F).symm.trans (h_uniform c hcp))
      simp [h_disj]
    · intro hnot; exact absurd hF0_mem hnot
  · simp only [hp_ne, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro F _
    have h_empty : ¬ (coneOn P S F ∩ p.1).Nonempty := fun ⟨c, _, hc⟩ => hp_ne ⟨c, hc⟩
    simp [h_empty]

/-! ### 3. 暴露面维数分级（0D–4D）、脊面双维面关联（`∑ r_F = 2 f₂`）与三维/四维 Euler 公式 -/

private theorem submodule_eq_bot_of_finrank_zero (W : Submodule ℝ Space4)
    (h0 : Module.finrank ℝ W = 0) : W = ⊥ := by
  have hle : (⊥ : Submodule ℝ Space4) ≤ W := bot_le
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_bot, h0])).symm

private theorem pos_of_orthDiffSubspace_univ_eq_bot {n : ℕ} (P : Fin n → Fin 4 → ℝ)
    (hfull : orthDiffSubspace P univ = ⊥) : 0 < n := by
  cases n with
  | zero =>
      have htop : orthDiffSubspace P (univ : Finset (Fin 0)) = ⊤ := by
        rw [Submodule.eq_top_iff']; intro c; rw [mem_orthDiffSubspace]; intro i; exact Fin.elim0 i
      rw [htop] at hfull
      exact absurd hfull top_ne_bot
  | succ m => exact Nat.succ_pos m

private theorem finrank_inf_orth_ge (W : Submodule ℝ Space4) (v : Space4) :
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
    have h := finrank_inf_orth_add_one W v w hw hwv
    omega

private theorem finrank_iInf_orth_ge {α : Type*} [DecidableEq α] (T : Finset α) (f : α → Space4) :
    4 ≤ Module.finrank ℝ (⨅ a ∈ T, (Submodule.span ℝ {f a})ᗮ : Submodule ℝ Space4) + T.card := by
  induction T using Finset.induction_on with
  | empty =>
      have hemp : (⨅ a ∈ (∅ : Finset α), (Submodule.span ℝ {f a})ᗮ : Submodule ℝ Space4) = ⊤ := by
        simp
      rw [hemp, Finset.card_empty, finrank_top, finrank_euclideanSpace_fin]
  | @insert a s ha ih =>
      rw [Finset.iInf_insert, Finset.card_insert_of_notMem ha]
      have hstep := finrank_inf_orth_ge (⨅ b ∈ s, (Submodule.span ℝ {f b})ᗮ : Submodule ℝ Space4) (f a)
      have hcomm : ((Submodule.span ℝ {f a})ᗮ ⊓ (⨅ b ∈ s, (Submodule.span ℝ {f b})ᗮ) : Submodule ℝ Space4) =
          ((⨅ b ∈ s, (Submodule.span ℝ {f b})ᗮ) ⊓ (Submodule.span ℝ {f a})ᗮ : Submodule ℝ Space4) := inf_comm _ _
      rw [hcomm]
      omega

/-- 非空顶点集 `F` 的正交差子空间余维数不超过 `|F| - 1`：`4 ≤ finrank L(F) + (|F| - 1)`。 -/
theorem four_le_finrank_orthDiff_add_card_sub_one {n : ℕ} (P : Fin n → Fin 4 → ℝ)
    {F : Finset (Fin n)} (hF : F.Nonempty) :
    4 ≤ Module.finrank ℝ (orthDiffSubspace P F) + (F.card - 1) := by
  obtain ⟨i0, hi0⟩ := hF
  let T := F.erase i0
  have hcard : T.card = F.card - 1 := card_erase_of_mem hi0
  have hsub_eq : orthDiffSubspace P F =
      (⨅ j ∈ T, (Submodule.span ℝ {toSpace4 (P j) - toSpace4 (P i0)})ᗮ : Submodule ℝ Space4) := by
    apply le_antisymm
    · intro c hc
      rw [mem_orthDiffSubspace] at hc
      simp only [Submodule.mem_iInf]
      intro j hj
      refine (Submodule.mem_orthogonal _ c).mpr fun u hu => ?_
      rw [Submodule.mem_span_singleton] at hu
      obtain ⟨a, rfl⟩ := hu
      rw [real_inner_smul_left, real_inner_comm, hc j (mem_of_mem_erase hj) i0 hi0, mul_zero]
    · intro c hc
      rw [mem_orthDiffSubspace]
      simp only [Submodule.mem_iInf] at hc
      have h_to_i0 : ∀ k ∈ F, ⟪c, toSpace4 (P k) - toSpace4 (P i0)⟫ = 0 := by
        intro k hk
        by_cases hk0 : k = i0
        · subst hk0; simp
        · have hkT : k ∈ T := mem_erase.mpr ⟨hk0, hk⟩
          let Sk : Submodule ℝ Space4 := Submodule.span ℝ {toSpace4 (P k) - toSpace4 (P i0)}
          have hmem : toSpace4 (P k) - toSpace4 (P i0) ∈ Sk :=
            Submodule.subset_span (Set.mem_singleton _)
          have h0 := (Submodule.mem_orthogonal Sk c).mp (hc k hkT) _ hmem
          simpa [real_inner_comm] using h0
      intro i hi j hj
      have hdiff : toSpace4 (P i) - toSpace4 (P j) =
          (toSpace4 (P i) - toSpace4 (P i0)) - (toSpace4 (P j) - toSpace4 (P i0)) := by abel
      rw [hdiff, inner_sub_right, h_to_i0 i hi, h_to_i0 j hj, sub_zero]
  rw [hsub_eq, ← hcard]
  exact finrank_iInf_orth_ge T (fun j => toSpace4 (P j) - toSpace4 (P i0))

/-- 四维满维点集的二维暴露脊面族（`finrank L(R) = 2`，即仿射维数为 `2` 的暴露面）。 -/
def ridges4D {n : ℕ} (P : Fin n → Fin 4 → ℝ) : Finset (Finset (Fin n)) :=
  (exposedFacesOn P univ).filter fun R => Module.finrank ℝ (orthDiffSubspace P R) = 2

/-- 四维满维点集的三维暴露维面族（`finrank L(F) = 1`，即仿射维数为 `3` 的暴露维面）。 -/
def facets4D {n : ℕ} (P : Fin n → Fin 4 → ℝ) : Finset (Finset (Fin n)) :=
  (exposedFacesOn P univ).filter fun F => Module.finrank ℝ (orthDiffSubspace P F) = 1

/-- 正数缩放不改变 `argminOn`。 -/
theorem argminOn_smul_pos {n : ℕ} (P : Fin n → Fin 4 → ℝ) (S : Finset (Fin n))
    (c : Space4) {a : ℝ} (ha : 0 < a) :
    argminOn P S (a • c) = argminOn P S c := by
  ext i
  simp only [argminOn, mem_filter, real_inner_smul_right]
  refine and_congr_right fun _ => ⟨fun h j hj => ?_, fun h j hj => ?_⟩
  · exact le_of_mul_le_mul_left (h j hj) ha
  · exact mul_le_mul_of_nonneg_left (h j hj) ha.le

/-- `exposedFacesOn P univ` 与非负齐次仿射支撑迹 `supportTrace` 严格等价。 -/
theorem mem_exposedFacesOn_univ_iff_supportTrace {n : ℕ} (hn : 0 < n) (P : Fin n → Fin 4 → ℝ)
    (F : Finset (Fin n)) :
    F ∈ exposedFacesOn P univ ↔
      F.Nonempty ∧ ∃ w : LiftSpace,
        (∀ k : Fin n, 0 ≤ ⟪homogeneous4 (P k), w⟫) ∧
        supportTrace (homogeneous4 ∘ P) w = F := by
  have huniv : (univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  rw [mem_exposedFacesOn_iff]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨i0, hi0⟩ := argminOn_nonempty P huniv c
    refine ⟨⟨i0, hi0⟩, affineLift4 c (-⟪toSpace4 (P i0), c⟫), fun k => ?_, ?_⟩
    · rw [homogeneous4_inner_affineLift4]
      linarith [(mem_filter.mp hi0).2 k (mem_univ k)]
    · ext k
      simp only [supportTrace, Function.comp_apply, mem_filter, mem_univ, true_and,
        homogeneous4_inner_affineLift4, argminOn, forall_true_left]
      constructor
      · intro hk0 j
        linarith [(mem_filter.mp hi0).2 j (mem_univ j)]
      · intro hmin
        linarith [hmin i0, (mem_filter.mp hi0).2 k (mem_univ k)]
  · rintro ⟨⟨i0, hi0F⟩, w, hnn, htr⟩
    refine ⟨linearPart4 w, ?_⟩
    have hi0_zero : ⟪toSpace4 (P i0), linearPart4 w⟫ + w 4 = 0 := by
      rw [← homogeneous4_inner_eq_linearPart4]
      have : i0 ∈ supportTrace (homogeneous4 ∘ P) w := htr ▸ hi0F
      exact (mem_filter.mp this).2
    ext k
    simp only [argminOn, mem_filter, mem_univ, true_and, forall_true_left]
    rw [← htr]
    simp only [supportTrace, Function.comp_apply, mem_filter, mem_univ, true_and,
      homogeneous4_inner_eq_linearPart4]
    constructor
    · intro hmin
      have hge := hnn k
      rw [homogeneous4_inner_eq_linearPart4] at hge
      linarith [hmin i0]
    · intro hk0 j
      have hge := hnn j
      rw [homogeneous4_inner_eq_linearPart4] at hge
      linarith

/-- 由逐对顶点分离性质 `pointSep` 构造单点严格暴露向量：`argminOn P univ c_i = {i}`。 -/
private theorem exists_singleton_argmin_of_pointSep {n : ℕ} (P : Fin n → Fin 4 → ℝ)
    (pointSep : ∀ i j : Fin n, i ≠ j → ∃ w : LiftSpace,
      ⟪homogeneous4 (P i), w⟫ = 0 ∧ 0 < ⟪homogeneous4 (P j), w⟫ ∧
      ∀ k : Fin n, 0 ≤ ⟪homogeneous4 (P k), w⟫)
    (i : Fin n) :
    ∃ c : Space4, argminOn P univ c = {i} := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
  let wOf (j : Fin n) : LiftSpace :=
    if h : i ≠ j then Classical.choose (pointSep i j h) else 0
  have hw_i : ∀ j : Fin n, ⟪homogeneous4 (P i), wOf j⟫ = 0 := by
    intro j
    dsimp only [wOf]
    split_ifs with h
    · exact (Classical.choose_spec (pointSep i j h)).1
    · exact inner_zero_right _
  have hw_nn : ∀ j k : Fin n, 0 ≤ ⟪homogeneous4 (P k), wOf j⟫ := by
    intro j k
    dsimp only [wOf]
    split_ifs with h
    · exact (Classical.choose_spec (pointSep i j h)).2.2 k
    · rw [inner_zero_right]
  have hw_pos : ∀ j : Fin n, i ≠ j → 0 < ⟪homogeneous4 (P j), wOf j⟫ := by
    intro j h
    dsimp only [wOf]
    split_ifs
    exact (Classical.choose_spec (pointSep i j h)).2.1
  let wSum : LiftSpace := ∑ j : Fin n, wOf j
  have h_sum_nn : ∀ k : Fin n, 0 ≤ ⟪homogeneous4 (P k), wSum⟫ := by
    intro k; dsimp [wSum]; rw [inner_sum]
    exact Finset.sum_nonneg (fun j _ => hw_nn j k)
  have h_trace : supportTrace (homogeneous4 ∘ P) wSum = {i} := by
    ext k
    simp only [supportTrace, Function.comp_apply, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hk0
      by_contra hki
      have hne : i ≠ k := Ne.symm hki
      dsimp [wSum] at hk0
      rw [inner_sum, ← Finset.add_sum_erase univ _ (mem_univ k)] at hk0
      have hrest : 0 ≤ ∑ j ∈ univ.erase k, ⟪homogeneous4 (P k), wOf j⟫ :=
        Finset.sum_nonneg (fun j _ => hw_nn j k)
      linarith [hw_pos k hne]
    · rintro rfl
      dsimp [wSum]; rw [inner_sum]
      exact Finset.sum_eq_zero (fun j _ => hw_i j)
  have hmem := (mem_exposedFacesOn_univ_iff_supportTrace hn P {i}).mpr
    ⟨singleton_nonempty i, wSum, h_sum_nn, h_trace⟩
  exact (mem_exposedFacesOn_iff P univ {i}).mp hmem

private theorem toSpace4_injective_of_pointSep {n : ℕ} (P : Fin n → Fin 4 → ℝ)
    (pointSep : ∀ i j : Fin n, i ≠ j → ∃ w : LiftSpace,
      ⟪homogeneous4 (P i), w⟫ = 0 ∧ 0 < ⟪homogeneous4 (P j), w⟫ ∧
      ∀ k : Fin n, 0 ≤ ⟪homogeneous4 (P k), w⟫) :
    Function.Injective (fun i => toSpace4 (P i)) := by
  intro i j heq
  dsimp only at heq
  by_contra hij
  obtain ⟨w, hi0, hjpos, _⟩ := pointSep i j hij
  rw [homogeneous4_inner_eq_linearPart4] at hi0 hjpos
  rw [heq] at hi0
  linarith

/-- 在 `pointSep` 下，非空子集 `F` 满足 `finrank L(F) = 4` 当且仅当 `|F| = 1`。 -/
private theorem finrank_orthDiff_eq_four_iff {n : ℕ} (P : Fin n → Fin 4 → ℝ)
    (pointSep : ∀ i j : Fin n, i ≠ j → ∃ w : LiftSpace,
      ⟪homogeneous4 (P i), w⟫ = 0 ∧ 0 < ⟪homogeneous4 (P j), w⟫ ∧
      ∀ k : Fin n, 0 ≤ ⟪homogeneous4 (P k), w⟫)
    {F : Finset (Fin n)} (hF : F.Nonempty) :
    Module.finrank ℝ (orthDiffSubspace P F) = 4 ↔ F.card = 1 := by
  have hinj := toSpace4_injective_of_pointSep P pointSep
  have h4 : Module.finrank ℝ Space4 = 4 := finrank_euclideanSpace_fin
  constructor
  · intro hrank
    have htop : orthDiffSubspace P F = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hrank, h4])
    obtain ⟨i0, hi0⟩ := hF
    have h_eq : F = {i0} := by
      ext j
      simp only [mem_singleton]
      refine ⟨fun hj => ?_, fun h => h ▸ hi0⟩
      have hmem : toSpace4 (P j) - toSpace4 (P i0) ∈ orthDiffSubspace P F := by
        rw [htop]; exact Submodule.mem_top
      have h0 := (mem_orthDiffSubspace P F _).mp hmem j hj i0 hi0
      have hv0 : toSpace4 (P j) - toSpace4 (P i0) = 0 := inner_self_eq_zero.mp h0
      exact hinj (sub_eq_zero.mp hv0)
    rw [h_eq, card_singleton]
  · intro hcard
    obtain ⟨i0, rfl⟩ := Finset.card_eq_one.mp hcard
    have htop : orthDiffSubspace P {i0} = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro c
      rw [mem_orthDiffSubspace]
      intro i hi j hj
      rw [mem_singleton.mp hi, mem_singleton.mp hj, sub_self, inner_zero_right]
    rw [htop, finrank_top, h4]

/-- 在 `pointSep` 下，暴露面 `F ∈ exposedFacesOn P univ` 满足 `finrank L(F) = 3` 当且仅当 `|F| = 2`。 -/
private theorem finrank_orthDiff_eq_three_iff {n : ℕ} (P : Fin n → Fin 4 → ℝ)
    (pointSep : ∀ i j : Fin n, i ≠ j → ∃ w : LiftSpace,
      ⟪homogeneous4 (P i), w⟫ = 0 ∧ 0 < ⟪homogeneous4 (P j), w⟫ ∧
      ∀ k : Fin n, 0 ≤ ⟪homogeneous4 (P k), w⟫)
    {F : Finset (Fin n)} (hF_exp : F ∈ exposedFacesOn P univ) :
    Module.finrank ℝ (orthDiffSubspace P F) = 3 ↔ F.card = 2 := by
  have hinj := toSpace4_injective_of_pointSep P pointSep
  obtain ⟨cF, rfl⟩ := (mem_exposedFacesOn_iff P univ F).mp hF_exp
  set F := argminOn P univ cF
  constructor
  · intro hrank
    have hn : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      have hempty : F = ∅ := Finset.eq_empty_of_isEmpty F
      have htop : orthDiffSubspace P ∅ = ⊤ := by
        rw [Submodule.eq_top_iff']; intro c; rw [mem_orthDiffSubspace]; intro i hi; simp at hi
      rw [hempty, htop, finrank_top, finrank_euclideanSpace_fin] at hrank
      omega
    have huniv : (univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
    have hF_ne : F.Nonempty := argminOn_nonempty P huniv cF
    have hne1 : F.card ≠ 1 := fun h1 => by
      have h4 := (finrank_orthDiff_eq_four_iff P pointSep hF_ne).mpr h1
      omega
    have hge2 : 1 < F.card := by
      have := Finset.card_pos.mpr hF_ne; omega
    obtain ⟨i0, hi0, i1, hi1, h01⟩ := Finset.one_lt_card.mp hge2
    let v : Space4 := toSpace4 (P i1) - toSpace4 (P i0)
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr (fun heq => h01 (hinj heq).symm)
    have hv_pos : 0 < ⟪v, v⟫ := real_inner_self_pos.mpr hv_ne
    let Hv : Submodule ℝ Space4 := (Submodule.span ℝ {v})ᗮ
    have hle_Hv : orthDiffSubspace P F ≤ Hv := by
      intro c hc
      refine (Submodule.mem_orthogonal _ c).mpr fun u hu => ?_
      rw [Submodule.mem_span_singleton] at hu
      obtain ⟨a, rfl⟩ := hu
      have h0 := (mem_orthDiffSubspace P F c).mp hc i1 hi1 i0 hi0
      rw [real_inner_smul_left, real_inner_comm, h0, mul_zero]
    have hrank_Hv : Module.finrank ℝ Hv = 3 := by
      have h1 := finrank_inf_orth_add_one ⊤ v v Submodule.mem_top (hv_pos.ne')
      rw [top_inf_eq, finrank_top, finrank_euclideanSpace_fin] at h1
      change Module.finrank ℝ Hv + 1 = 4 at h1
      omega
    have h_eq_Hv : orthDiffSubspace P F = Hv :=
      Submodule.eq_of_le_of_finrank_eq hle_Hv (by rw [hrank, hrank_Hv])
    -- F 中每点都位于直线 P i0 + ℝ • v 上
    let tOf (j : Fin n) : ℝ := ⟪toSpace4 (P j) - toSpace4 (P i0), v⟫ / ⟪v, v⟫
    have h_line : ∀ j ∈ F, toSpace4 (P j) = toSpace4 (P i0) + (tOf j) • v := by
      intro j hj
      let uj : Space4 := toSpace4 (P j) - toSpace4 (P i0)
      let wj : Space4 := uj - (tOf j) • v
      have hwj_Hv : wj ∈ Hv := (Submodule.mem_orthogonal _ wj).mpr fun u hu => by
        rw [Submodule.mem_span_singleton] at hu
        obtain ⟨a, rfl⟩ := hu
        dsimp [wj, tOf, uj]
        rw [real_inner_smul_left, real_inner_comm, inner_sub_left, real_inner_smul_left,
          div_mul_cancel₀ _ hv_pos.ne', sub_self, mul_zero]
      have hwj_L : wj ∈ orthDiffSubspace P F := h_eq_Hv ▸ hwj_Hv
      have hwj_uj : ⟪wj, uj⟫ = 0 := (mem_orthDiffSubspace P F wj).mp hwj_L j hj i0 hi0
      have hwj_v : ⟪wj, v⟫ = 0 := by
        dsimp [wj, tOf, uj]
        rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hv_pos.ne', sub_self]
      have hwj_self : ⟪wj, wj⟫ = 0 := by
        calc ⟪wj, wj⟫ = ⟪wj, uj⟫ - (tOf j) * ⟪wj, v⟫ := by
              dsimp [wj]; rw [inner_sub_right, real_inner_smul_right]
          _ = 0 := by rw [hwj_uj, hwj_v]; ring
      have hwj0 : wj = 0 := inner_self_eq_zero.mp hwj_self
      have huj : uj = (tOf j) • v := sub_eq_zero.mp hwj0
      dsimp [uj] at huj
      exact eq_add_of_sub_eq' huj
    -- 取 tOf 在 F 上的极小点 a 与极大点 b，由单点严格暴露排除中间第三点
    obtain ⟨a, haF, hmin_t⟩ := exists_min_image F tOf hF_ne
    obtain ⟨b, hbF, hmax_t⟩ := exists_max_image F tOf hF_ne
    have ht_inj : ∀ x ∈ F, ∀ y ∈ F, tOf x = tOf y → x = y := by
      intro x hx y hy hteq
      apply hinj
      change toSpace4 (P x) = toSpace4 (P y)
      rw [h_line x hx, h_line y hy, hteq]
    have hab_ne : a ≠ b := by
      intro heq
      have hall_eq : ∀ x ∈ F, x = a := fun x hx =>
        ht_inj x hx a haF (le_antisymm (heq ▸ hmax_t x hx) (hmin_t x hx))
      have : i1 = i0 := (hall_eq i1 hi1).trans (hall_eq i0 hi0).symm
      exact h01 this.symm
    have hta_lt_tb : tOf a < tOf b :=
      lt_of_le_of_ne (hmin_t b hbF) (fun heq => hab_ne (ht_inj a haF b hbF heq))
    have hF_sub : F ⊆ {a, b} := by
      intro m hmF
      rw [mem_insert, mem_singleton]
      by_contra! hm_not
      obtain ⟨hma, hmb⟩ := hm_not
      have hta_lt : tOf a < tOf m :=
        lt_of_le_of_ne (hmin_t m hmF) (fun heq => hma (ht_inj a haF m hmF heq).symm)
      have htm_lt : tOf m < tOf b :=
        lt_of_le_of_ne (hmax_t m hmF) (fun heq => hmb (ht_inj m hmF b hbF heq))
      let lam : ℝ := (tOf m - tOf a) / (tOf b - tOf a)
      have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
      have hlam1 : 0 < 1 - lam := by
        dsimp [lam]; rw [one_sub_div (by linarith : tOf b - tOf a ≠ 0)]
        exact div_pos (by linarith) (by linarith)
      have hcomb : toSpace4 (P m) = (1 - lam) • toSpace4 (P a) + lam • toSpace4 (P b) := by
        rw [h_line m hmF, h_line a haF, h_line b hbF]
        have h_t : tOf m = (1 - lam) * tOf a + lam * tOf b := by
          dsimp [lam]; field_simp [show tOf b - tOf a ≠ 0 by linarith]; ring
        rw [h_t]
        ext idx; simp; ring
      obtain ⟨cm, hcm⟩ := exists_singleton_argmin_of_pointSep P pointSep m
      have hm_in : m ∈ argminOn P univ cm := hcm.symm ▸ mem_singleton_self m
      have ha_lt : ⟪toSpace4 (P m), cm⟫ < ⟪toSpace4 (P a), cm⟫ :=
        argminOn_lt_of_not_mem P hm_in (mem_univ a) (by rw [hcm, mem_singleton]; exact Ne.symm hma)
      have hb_lt : ⟪toSpace4 (P m), cm⟫ < ⟪toSpace4 (P b), cm⟫ :=
        argminOn_lt_of_not_mem P hm_in (mem_univ b) (by rw [hcm, mem_singleton]; exact Ne.symm hmb)
      have heval : ⟪toSpace4 (P m), cm⟫ =
          (1 - lam) * ⟪toSpace4 (P a), cm⟫ + lam * ⟪toSpace4 (P b), cm⟫ := by
        rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith
    have hcard_le : F.card ≤ ({a, b} : Finset (Fin n)).card := card_le_card hF_sub
    rw [card_pair hab_ne] at hcard_le
    omega
  · intro hcard2
    obtain ⟨i, j, hij, heq⟩ := Finset.card_eq_two.mp hcard2
    rw [heq]
    let v : Space4 := toSpace4 (P i) - toSpace4 (P j)
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr (fun h => hij (hinj h))
    have h_eq : orthDiffSubspace P {i, j} = (Submodule.span ℝ {v})ᗮ := by
      apply le_antisymm
      · intro c hc
        refine (Submodule.mem_orthogonal _ c).mpr fun u hu => ?_
        rw [Submodule.mem_span_singleton] at hu
        obtain ⟨a, rfl⟩ := hu
        have h0 := (mem_orthDiffSubspace P {i, j} c).mp hc i (mem_insert_self _ _)
          j (mem_insert_of_mem (mem_singleton_self _))
        rw [real_inner_smul_left, real_inner_comm, h0, mul_zero]
      · intro c hc
        rw [mem_orthDiffSubspace]
        have hmem : v ∈ Submodule.span ℝ ({v} : Set Space4) :=
          Submodule.subset_span (Set.mem_singleton _)
        have hv0 : ⟪c, v⟫ = 0 := by
          have := (Submodule.mem_orthogonal _ c).mp hc v hmem
          simpa [real_inner_comm] using this
        intro p1 hp1 p2 hp2
        simp only [mem_insert, mem_singleton] at hp1 hp2
        rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
        · rw [h1, h2, sub_self, inner_zero_right]
        · rw [h1, h2]; exact hv0
        · rw [h1, h2]
          have hneg : toSpace4 (P j) - toSpace4 (P i) = -v := by
            ext idx; dsimp [v]; simp
          rw [hneg, inner_neg_right, hv0, neg_zero]
        · rw [h1, h2, sub_self, inner_zero_right]
    rw [h_eq]
    have h1 := finrank_inf_orth_add_one ⊤ v v Submodule.mem_top
      ((real_inner_self_pos.mpr hv_ne).ne')
    rw [top_inf_eq, finrank_top, finrank_euclideanSpace_fin] at h1
    omega

/-- **二维脊面双维面关联定理（Diamond 性质）**：
    当 `orthDiffSubspace P univ = ⊥`（点集在 `ℝ⁴` 中仿射满维）时，
    每个二维暴露脊面 `R ∈ ridges4D P` 恰好包含在**两个**三维暴露维面 `F ∈ facets4D P` 中！ -/
theorem card_facets4D_containing_ridge_eq_two {n : ℕ} (P : Fin n → Fin 4 → ℝ)
    (hfull : orthDiffSubspace P univ = ⊥)
    {R : Finset (Fin n)} (hR : R ∈ ridges4D P) :
    ((facets4D P).filter (fun F => R ⊆ F)).card = 2 := by
  have hn : 0 < n := pos_of_orthDiffSubspace_univ_eq_bot P hfull
  have huniv : (univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  obtain ⟨hR_exp, hR_rank⟩ := mem_filter.mp hR
  obtain ⟨e1, he1_arg⟩ := (mem_exposedFacesOn_iff P univ R).mp hR_exp
  obtain ⟨i0, hi0_arg⟩ := argminOn_nonempty P huniv e1
  have hi0R : i0 ∈ R := he1_arg ▸ hi0_arg
  let WR : Submodule ℝ Space4 := orthDiffSubspace P R
  have he1_WR : e1 ∈ WR := coneOn_subset_orthDiff P univ R he1_arg
  have hR_ne_univ : R ≠ univ := fun h => by
    rw [h, hfull, finrank_bot] at hR_rank; omega
  have he1_ne : e1 ≠ 0 := fun h0 => by
    have : argminOn P univ 0 = univ := by ext i; simp [argminOn]
    rw [h0, this] at he1_arg
    exact hR_ne_univ he1_arg.symm
  -- 在二维子空间 WR 中取与 e1 正交的非零向量 e2
  let Wperp : Submodule ℝ Space4 := WR ⊓ (Submodule.span ℝ {e1})ᗮ
  have hrank_perp : Module.finrank ℝ Wperp = 1 := by
    have h1 := finrank_inf_orth_add_one WR e1 e1 he1_WR ((real_inner_self_pos.mpr he1_ne).ne')
    rw [hR_rank] at h1
    change Module.finrank ℝ Wperp + 1 = 2 at h1
    omega
  have hperp_ne_bot : Wperp ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hrank_perp; omega
  obtain ⟨e2, he2_perp, he2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp_ne_bot
  have he2_WR : e2 ∈ WR := he2_perp.1
  have he12_orth : ⟪e1, e2⟫ = 0 := by
    have hmem : e1 ∈ Submodule.span ℝ ({e1} : Set Space4) :=
      Submodule.subset_span (Set.mem_singleton _)
    exact (Submodule.mem_orthogonal _ e2).mp he2_perp.2 e1 hmem
  have he21_orth : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact he12_orth
  have he1_pos : 0 < ⟪e1, e1⟫ := real_inner_self_pos.mpr he1_ne
  have he2_pos : 0 < ⟪e2, e2⟫ := real_inner_self_pos.mpr he2_ne
  -- WR 中任意向量均可唯一展开为 α • e1 + β • e2
  have hWR_decomp : ∀ w ∈ WR,
      w = (⟪w, e1⟫ / ⟪e1, e1⟫) • e1 + (⟪w, e2⟫ / ⟪e2, e2⟫) • e2 := by
    intro w hw
    let Wperp2 : Submodule ℝ Space4 := Wperp ⊓ (Submodule.span ℝ {e2})ᗮ
    have hrank_p2 : Module.finrank ℝ Wperp2 = 0 := by
      have h1 := finrank_inf_orth_add_one Wperp e2 e2 he2_perp (he2_pos.ne')
      rw [hrank_perp] at h1
      change Module.finrank ℝ Wperp2 + 1 = 1 at h1
      omega
    have hp2_bot : Wperp2 = ⊥ := submodule_eq_bot_of_finrank_zero Wperp2 hrank_p2
    let z : Space4 := w - ((⟪w, e1⟫ / ⟪e1, e1⟫) • e1 + (⟪w, e2⟫ / ⟪e2, e2⟫) • e2)
    have hz_WR : z ∈ WR :=
      WR.sub_mem hw (WR.add_mem (WR.smul_mem _ he1_WR) (WR.smul_mem _ he2_WR))
    have hz_e1 : ⟪z, e1⟫ = 0 := by
      dsimp [z]
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        he21_orth, mul_zero, add_zero, div_mul_cancel₀ _ he1_pos.ne', sub_self]
    have hz_e2 : ⟪z, e2⟫ = 0 := by
      dsimp [z]
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        he12_orth, mul_zero, zero_add, div_mul_cancel₀ _ he2_pos.ne', sub_self]
    have hz_p1 : z ∈ Wperp := ⟨hz_WR, (Submodule.mem_orthogonal _ z).mpr fun u hu => by
      rw [Submodule.mem_span_singleton] at hu; obtain ⟨a, rfl⟩ := hu
      rw [real_inner_smul_left, real_inner_comm, hz_e1, mul_zero]⟩
    have hz_p2 : z ∈ Wperp2 := ⟨hz_p1, (Submodule.mem_orthogonal _ z).mpr fun u hu => by
      rw [Submodule.mem_span_singleton] at hu; obtain ⟨a, rfl⟩ := hu
      rw [real_inner_smul_left, real_inner_comm, hz_e2, mul_zero]⟩
    rw [hp2_bot, Submodule.mem_bot] at hz_p2
    exact sub_eq_zero.mp hz_p2
  -- 构造两个边界极值射线 vPlus = sPlus • e1 + e2 与 vMinus = sMinus • e1 - e2
  let Uout : Finset (Fin n) := univ \ R
  have hUout : Uout.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hR_ne_univ (Subset.antisymm (subset_univ _) (sdiff_eq_empty_iff_subset.mp hemp))
  let aFn (k : Fin n) : ℝ := ⟪toSpace4 (P k) - toSpace4 (P i0), e1⟫
  let bFn (k : Fin n) : ℝ := ⟪toSpace4 (P k) - toSpace4 (P i0), e2⟫
  have ha_pos : ∀ k ∈ Uout, 0 < aFn k := by
    intro k hk
    obtain ⟨hkU, hkR⟩ := mem_sdiff.mp hk
    have hlt := argminOn_lt_of_not_mem P hi0_arg hkU (he1_arg.symm ▸ hkR)
    dsimp [aFn]; rw [inner_sub_left]; linarith
  have hR_zero : ∀ i ∈ R, aFn i = 0 ∧ bFn i = 0 := by
    intro i hi
    have h1 := (mem_orthDiffSubspace P R e1).mp he1_WR i hi i0 hi0R
    have h2 := (mem_orthDiffSubspace P R e2).mp he2_WR i hi i0 hi0R
    rw [real_inner_comm] at h1 h2
    exact ⟨h1, h2⟩
  -- 统一封装边界射线引理：给定方向 σ ∈ {+1, -1}，s* = max (-σ * b_k / a_k) 生成维面 F_σ
  let sPlus : ℝ := Uout.sup' hUout (fun k => -bFn k / aFn k)
  let sMinus : ℝ := Uout.sup' hUout (fun k => bFn k / aFn k)
  let vPlus : Space4 := sPlus • e1 + e2
  let vMinus : Space4 := sMinus • e1 - e2
  let FPlus : Finset (Fin n) := argminOn P univ vPlus
  let FMinus : Finset (Fin n) := argminOn P univ vMinus
  have h_ray_facet : ∀ (s : ℝ) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      (∀ k ∈ Uout, 0 ≤ s * aFn k + sgn * bFn k) →
      (∃ kStar ∈ Uout, s * aFn kStar + sgn * bFn kStar = 0) →
      let v := s • e1 + sgn • e2
      let F := argminOn P univ v
      R ⊆ F ∧ F ∈ facets4D P := by
    intro s sgn hsgn hge ⟨kStar, hkStar, hzero⟩
    let v : Space4 := s • e1 + sgn • e2
    let F : Finset (Fin n) := argminOn P univ v
    have hv_eval : ∀ k : Fin n, ⟪toSpace4 (P k) - toSpace4 (P i0), v⟫ = s * aFn k + sgn * bFn k := by
      intro k
      dsimp [v, aFn, bFn]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hv_nonneg : ∀ k : Fin n, 0 ≤ ⟪toSpace4 (P k) - toSpace4 (P i0), v⟫ := by
      intro k
      rw [hv_eval k]
      by_cases hkR : k ∈ R
      · obtain ⟨ha0, hb0⟩ := hR_zero k hkR; rw [ha0, hb0]; linarith
      · exact hge k (mem_sdiff.mpr ⟨mem_univ k, hkR⟩)
    have hR_sub_F : R ⊆ F := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ i, fun j _ => ?_⟩
      obtain ⟨ha0, hb0⟩ := hR_zero i hi
      have hi_eq0 : ⟪toSpace4 (P i) - toSpace4 (P i0), v⟫ = 0 := by
        rw [hv_eval i, ha0, hb0]; ring
      have hj_ge0 := hv_nonneg j
      rw [inner_sub_left] at hi_eq0 hj_ge0
      linarith
    have hkStar_in_F : kStar ∈ F := by
      refine mem_filter.mpr ⟨mem_univ kStar, fun j _ => ?_⟩
      have hk_eq0 : ⟪toSpace4 (P kStar) - toSpace4 (P i0), v⟫ = 0 := by rw [hv_eval kStar, hzero]
      have hj_ge0 := hv_nonneg j
      rw [inner_sub_left] at hk_eq0 hj_ge0
      linarith
    have hv_ne0 : v ≠ 0 := by
      intro hv0
      have h_ip : ⟪v, e2⟫ = sgn * ⟪e2, e2⟫ := by
        dsimp [v]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he12_orth]; ring
      rw [hv0, inner_zero_left] at h_ip
      rcases hsgn with rfl | rfl <;> linarith
    have hv_LF : v ∈ orthDiffSubspace P F := coneOn_subset_orthDiff P univ F rfl
    have hLF_ne_bot : orthDiffSubspace P F ≠ ⊥ := fun hb => hv_ne0 (by rw [hb] at hv_LF; exact hv_LF)
    have hLF_ge1 : 1 ≤ Module.finrank ℝ (orthDiffSubspace P F) :=
      Submodule.one_le_finrank_iff.mpr hLF_ne_bot
    have hLF_le_WR : orthDiffSubspace P F ≤ WR := by
      intro c hc; rw [mem_orthDiffSubspace] at hc ⊢
      intro i hi j hj; exact hc i (hR_sub_F hi) j (hR_sub_F hj)
    have he1_not_LF : e1 ∉ orthDiffSubspace P F := by
      intro he1_in
      have h0 := (mem_orthDiffSubspace P F e1).mp he1_in kStar hkStar_in_F i0 (hR_sub_F hi0R)
      rw [real_inner_comm] at h0
      linarith [ha_pos kStar hkStar]
    have hLF_le2 : Module.finrank ℝ (orthDiffSubspace P F) ≤ 2 := by
      rw [← hR_rank]; exact Submodule.finrank_mono hLF_le_WR
    have hLF_ne2 : Module.finrank ℝ (orthDiffSubspace P F) ≠ 2 := fun h2 =>
      he1_not_LF ((Submodule.eq_of_le_of_finrank_eq hLF_le_WR (h2.trans hR_rank.symm)) ▸ he1_WR)
    have hLF_eq1 : Module.finrank ℝ (orthDiffSubspace P F) = 1 := by
      omega
    refine ⟨hR_sub_F, mem_filter.mpr ⟨(mem_exposedFacesOn_iff P univ F).mpr ⟨v, rfl⟩, hLF_eq1⟩⟩
  -- 检验 vPlus 与 vMinus 各自满足 h_ray_facet
  obtain ⟨kP, hkP, hsP_eq⟩ := Finset.exists_mem_eq_sup' hUout (fun k => -bFn k / aFn k)
  have hPlus_ok := h_ray_facet sPlus 1 (Or.inl rfl)
    (fun k hk => by
      have hle : -bFn k / aFn k ≤ sPlus := Finset.le_sup' (fun j => -bFn j / aFn j) hk
      have hm := (div_le_iff₀ (ha_pos k hk)).mp hle
      linarith)
    ⟨kP, hkP, by
      have haP := (ha_pos kP hkP).ne'
      change sPlus = -bFn kP / aFn kP at hsP_eq
      rw [hsP_eq]; field_simp [haP]; ring⟩
  have hvPlus_eq : sPlus • e1 + (1 : ℝ) • e2 = vPlus := by simp [vPlus]
  change R ⊆ argminOn P univ (sPlus • e1 + (1 : ℝ) • e2) ∧
    argminOn P univ (sPlus • e1 + (1 : ℝ) • e2) ∈ facets4D P at hPlus_ok
  rw [hvPlus_eq] at hPlus_ok
  obtain ⟨kM, hkM, hsM_eq⟩ := Finset.exists_mem_eq_sup' hUout (fun k => bFn k / aFn k)
  have hMinus_ok := h_ray_facet sMinus (-1) (Or.inr rfl)
    (fun k hk => by
      have hle : bFn k / aFn k ≤ sMinus := Finset.le_sup' (fun j => bFn j / aFn j) hk
      have hm := (div_le_iff₀ (ha_pos k hk)).mp hle
      linarith)
    ⟨kM, hkM, by
      have haM := (ha_pos kM hkM).ne'
      change sMinus = bFn kM / aFn kM at hsM_eq
      rw [hsM_eq]; field_simp [haM]; ring⟩
  have hvMinus_eq : sMinus • e1 + (-1 : ℝ) • e2 = vMinus := by
    ext idx; dsimp [vMinus]; simp; ring
  change R ⊆ argminOn P univ (sMinus • e1 + (-1 : ℝ) • e2) ∧
    argminOn P univ (sMinus • e1 + (-1 : ℝ) • e2) ∈ facets4D P at hMinus_ok
  rw [hvMinus_eq] at hMinus_ok
  -- FPlus ≠ FMinus
  have hPM_ne : FPlus ≠ FMinus := by
    intro heq
    have hconv := coneOn_convex P huniv (F := FPlus)
    have hmid : (1 / 2 : ℝ) • vPlus + (1 / 2 : ℝ) • vMinus ∈ coneOn P univ FPlus :=
      hconv rfl heq.symm (by norm_num) (by norm_num) (by norm_num)
    change argminOn P univ ((1 / 2 : ℝ) • vPlus + (1 / 2 : ℝ) • vMinus) = FPlus at hmid
    have hsum_vec : (1 / 2 : ℝ) • vPlus + (1 / 2 : ℝ) • vMinus = ((sPlus + sMinus) / 2) • e1 := by
      dsimp [vPlus, vMinus]; ext idx; simp; ring
    rw [hsum_vec] at hmid
    obtain ⟨k0, hk0⟩ := hUout
    have hsum_nonneg : 0 ≤ sPlus + sMinus := by
      have h1 : -bFn k0 / aFn k0 ≤ sPlus := Finset.le_sup' (fun j => -bFn j / aFn j) hk0
      have h2 : bFn k0 / aFn k0 ≤ sMinus := Finset.le_sup' (fun j => bFn j / aFn j) hk0
      linarith [show -bFn k0 / aFn k0 + bFn k0 / aFn k0 = 0 by ring]
    have hFP_rank : Module.finrank ℝ (orthDiffSubspace P FPlus) = 1 := (mem_filter.mp hPlus_ok.2).2
    rcases eq_or_lt_of_le hsum_nonneg with h0 | hpos
    · have h0' : (sPlus + sMinus) / 2 = 0 := by linarith
      rw [h0', zero_smul] at hmid
      have : argminOn P univ 0 = univ := by ext i; simp [argminOn]
      rw [← hmid, this, hfull, finrank_bot] at hFP_rank; omega
    · rw [argminOn_smul_pos P univ e1 (by linarith : 0 < (sPlus + sMinus) / 2), he1_arg] at hmid
      rw [← hmid, hR_rank] at hFP_rank; omega
  -- 证明全体包含 R 的三维维面集恰好等于 {FPlus, FMinus}
  suffices hset_eq : (facets4D P).filter (fun F => R ⊆ F) = {FPlus, FMinus} by
    rw [hset_eq, card_pair hPM_ne]
  ext F
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hF_fac, hR_sub⟩
    obtain ⟨hF_exp, hF_rank⟩ := mem_filter.mp hF_fac
    obtain ⟨w, hw_arg⟩ := (mem_exposedFacesOn_iff P univ F).mp hF_exp
    have hw_LF : w ∈ orthDiffSubspace P F := coneOn_subset_orthDiff P univ F hw_arg
    have hw_WR : w ∈ WR := by
      rw [mem_orthDiffSubspace] at hw_LF ⊢
      intro i hi j hj; exact hw_LF i (hR_sub hi) j (hR_sub hj)
    let α : ℝ := ⟪w, e1⟫ / ⟪e1, e1⟫
    let β : ℝ := ⟪w, e2⟫ / ⟪e2, e2⟫
    have hw_eq : w = α • e1 + β • e2 := hWR_decomp w hw_WR
    have hw_nonneg : ∀ k ∈ Uout, 0 ≤ α * aFn k + β * bFn k := by
      intro k hk
      have hle : ⟪toSpace4 (P i0), w⟫ ≤ ⟪toSpace4 (P k), w⟫ :=
        (mem_filter.mp (show i0 ∈ argminOn P univ w from hw_arg.symm ▸ hR_sub hi0R)).2 k (mem_univ k)
      have hdiff : ⟪toSpace4 (P k) - toSpace4 (P i0), w⟫ = α * aFn k + β * bFn k := by
        rw [hw_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rw [inner_sub_left] at hdiff; linarith
    rcases lt_trichotomy β 0 with hβ_neg | hβ0 | hβ_pos
    · right
      let s : ℝ := α / (-β)
      have hnb_pos : 0 < -β := neg_pos.mpr hβ_neg
      have hβ_ne : β ≠ 0 := hβ_neg.ne
      have hw_scale : w = (-β) • (s • e1 - e2) := by
        rw [hw_eq]; dsimp [s]
        ext idx; simp [sub_eq_add_neg]; field_simp [hβ_ne]
      have hF_s : F = argminOn P univ (s • e1 - e2) := by
        rw [← hw_arg, hw_scale, argminOn_smul_pos P univ _ hnb_pos]
      have hs_ge : sMinus ≤ s := by
        rw [Finset.sup'_le_iff]
        intro k hk
        rw [div_le_iff₀ (ha_pos k hk)]
        have h1 := hw_nonneg k hk
        have h2 : (-β) * (s * aFn k - bFn k) = α * aFn k + β * bFn k := by
          dsimp [s]; field_simp [hβ_ne]; ring
        nlinarith
      rcases eq_or_lt_of_le hs_ge with hs_eq | hs_gt
      · rw [hF_s, ← hs_eq]
      · -- 若 s > sMinus，则所有 k ∈ Uout 严格 > 0，导致 argminOn = R，与 finrank = 1 矛盾
        have hF_eq_R : F = R := by
          rw [hF_s]
          ext k
          simp only [argminOn, mem_filter, mem_univ, true_and, forall_true_left]
          have h_eval : ∀ j : Fin n, ⟪toSpace4 (P j) - toSpace4 (P i0), s • e1 - e2⟫ =
              s * aFn j - bFn j := by
            intro j; dsimp [aFn, bFn]
            rw [inner_sub_right, real_inner_smul_right]
          constructor
          · intro hmin
            by_contra hkR
            have hkU : k ∈ Uout := mem_sdiff.mpr ⟨mem_univ k, hkR⟩
            have hle_sup : bFn k / aFn k ≤ sMinus := Finset.le_sup' (fun j => bFn j / aFn j) hkU
            have hlt_s : bFn k < s * aFn k := (div_lt_iff₀ (ha_pos k hkU)).mp (lt_of_le_of_lt hle_sup hs_gt)
            have hk_pos := h_eval k
            rw [inner_sub_left] at hk_pos
            linarith [hmin i0]
          · intro hkR j
            obtain ⟨ha0, hb0⟩ := hR_zero k hkR
            have hk0 := h_eval k; rw [ha0, hb0] at hk0
            have hj_ge : 0 ≤ s * aFn j - bFn j := by
              by_cases hjR : j ∈ R
              · obtain ⟨ha', hb'⟩ := hR_zero j hjR; rw [ha', hb']; ring_nf; norm_num
              · have hjU : j ∈ Uout := mem_sdiff.mpr ⟨mem_univ j, hjR⟩
                have hle_sup : bFn j / aFn j ≤ sMinus := Finset.le_sup' (fun m => bFn m / aFn m) hjU
                have := (div_le_iff₀ (ha_pos j hjU)).mp (le_trans hle_sup hs_gt.le)
                linarith
            have hj0 := h_eval j
            rw [inner_sub_left] at hk0 hj0
            linarith
        rw [hF_eq_R, hR_rank] at hF_rank; omega
    · -- β = 0 导出矛盾
      exfalso
      rw [hβ0, zero_smul, add_zero] at hw_eq
      rcases lt_trichotomy α 0 with hα_neg | hα0 | hα_pos
      · obtain ⟨k0, hk0⟩ := hUout
        have h1 := hw_nonneg k0 hk0
        rw [hβ0, zero_mul, add_zero] at h1
        nlinarith [ha_pos k0 hk0]
      · rw [hα0, zero_smul] at hw_eq
        have : argminOn P univ 0 = univ := by ext i; simp [argminOn]
        rw [← hw_arg, hw_eq, this, hfull, finrank_bot] at hF_rank; omega
      · rw [← hw_arg, hw_eq, argminOn_smul_pos P univ e1 hα_pos, he1_arg, hR_rank] at hF_rank
        omega
    · left
      let s : ℝ := α / β
      have hw_scale : w = β • (s • e1 + e2) := by
        rw [hw_eq]; dsimp [s]
        ext idx; simp; field_simp [hβ_pos.ne']
      have hF_s : F = argminOn P univ (s • e1 + e2) := by
        rw [← hw_arg, hw_scale, argminOn_smul_pos P univ _ hβ_pos]
      have hs_ge : sPlus ≤ s := by
        rw [Finset.sup'_le_iff]
        intro k hk
        rw [div_le_iff₀ (ha_pos k hk)]
        have h1 := hw_nonneg k hk
        have h2 : β * (s * aFn k + bFn k) = α * aFn k + β * bFn k := by
          dsimp [s]; field_simp [hβ_pos.ne']
        nlinarith
      rcases eq_or_lt_of_le hs_ge with hs_eq | hs_gt
      · rw [hF_s, ← hs_eq]
      · exfalso
        have hF_eq_R : F = R := by
          rw [hF_s]
          ext k
          simp only [argminOn, mem_filter, mem_univ, true_and, forall_true_left]
          have h_eval : ∀ j : Fin n, ⟪toSpace4 (P j) - toSpace4 (P i0), s • e1 + e2⟫ =
              s * aFn j + bFn j := by
            intro j; dsimp [aFn, bFn]
            rw [inner_add_right, real_inner_smul_right]
          constructor
          · intro hmin
            by_contra hkR
            have hkU : k ∈ Uout := mem_sdiff.mpr ⟨mem_univ k, hkR⟩
            have hle_sup : -bFn k / aFn k ≤ sPlus := Finset.le_sup' (fun j => -bFn j / aFn j) hkU
            have hlt_s : -bFn k < s * aFn k := (div_lt_iff₀ (ha_pos k hkU)).mp (lt_of_le_of_lt hle_sup hs_gt)
            have hk_pos := h_eval k
            rw [inner_sub_left] at hk_pos
            linarith [hmin i0]
          · intro hkR j
            obtain ⟨ha0, hb0⟩ := hR_zero k hkR
            have hk0 := h_eval k; rw [ha0, hb0] at hk0
            have hj_ge : 0 ≤ s * aFn j + bFn j := by
              by_cases hjR : j ∈ R
              · obtain ⟨ha', hb'⟩ := hR_zero j hjR; rw [ha', hb']; ring_nf; norm_num
              · have hjU : j ∈ Uout := mem_sdiff.mpr ⟨mem_univ j, hjR⟩
                have hle_sup : -bFn j / aFn j ≤ sPlus := Finset.le_sup' (fun m => -bFn m / aFn m) hjU
                have := (div_le_iff₀ (ha_pos j hjU)).mp (le_trans hle_sup hs_gt.le)
                linarith
            have hj0 := h_eval j
            rw [inner_sub_left] at hk0 hj0
            linarith
        rw [hF_eq_R, hR_rank] at hF_rank; omega
  · rintro (rfl | rfl)
    · exact ⟨hPlus_ok.2, hPlus_ok.1⟩
    · exact ⟨hMinus_ok.2, hMinus_ok.1⟩

/-- 三维暴露维面内的真暴露子面与全多胞体包含于该维面的暴露面一一对应。 -/
private theorem mem_exposedFacesOn_facet_iff {n : ℕ} (P : Fin n → Fin 4 → ℝ)
    (hfull : orthDiffSubspace P univ = ⊥)
    {F : Finset (Fin n)} (hF : F ∈ facets4D P) (G : Finset (Fin n)) :
    (G ∈ exposedFacesOn P F ∧ G ≠ F) ↔ (G ∈ exposedFacesOn P univ ∧ G ⊂ F) := by
  have hn : 0 < n := pos_of_orthDiffSubspace_univ_eq_bot P hfull
  have huniv : (univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  obtain ⟨hF_exp, hF_rank⟩ := mem_filter.mp hF
  obtain ⟨cF, hcF_arg⟩ := (mem_exposedFacesOn_iff P univ F).mp hF_exp
  have hF_ne : F.Nonempty := hcF_arg ▸ argminOn_nonempty P huniv cF
  constructor
  · rintro ⟨hG_in, hGF_ne⟩
    obtain ⟨u, hu_arg⟩ := (mem_exposedFacesOn_iff P F G).mp hG_in
    have hG_sub_F : G ⊆ F := hu_arg ▸ argminOn_subset P F u
    have hG_ssub : G ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨hG_sub_F, hGF_ne⟩
    obtain ⟨i0, hi0_u⟩ := argminOn_nonempty P hF_ne u
    have hi0G : i0 ∈ G := hu_arg ▸ hi0_u
    have hi0F : i0 ∈ F := hG_sub_F hi0G
    have hi0_cF : i0 ∈ argminOn P univ cF := hcF_arg.symm ▸ hi0F
    have hF_ne_univ : F ≠ univ := fun h => by rw [h, hfull, finrank_bot] at hF_rank; omega
    let Uout : Finset (Fin n) := univ \ F
    have hUout : Uout.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      exact hF_ne_univ (Subset.antisymm (subset_univ _) (sdiff_eq_empty_iff_subset.mp hemp))
    let g : ℝ := Uout.inf' hUout (fun k => ⟪toSpace4 (P k) - toSpace4 (P i0), cF⟫)
    let M : ℝ := Uout.sup' hUout (fun k => |⟪toSpace4 (P k) - toSpace4 (P i0), u⟫|)
    have hg_pos : 0 < g := by
      rw [Finset.lt_inf'_iff]; intro k hk
      obtain ⟨hkU, hkF⟩ := mem_sdiff.mp hk
      have hlt := argminOn_lt_of_not_mem P hi0_cF hkU (hcF_arg.symm ▸ hkF)
      rw [inner_sub_left]; linarith
    obtain ⟨k0, hk0⟩ := hUout
    have hM_nn : 0 ≤ M :=
      le_trans (abs_nonneg _) (Finset.le_sup' (fun k => |⟪toSpace4 (P k) - toSpace4 (P i0), u⟫|) hk0)
    let ε : ℝ := g / (2 * (M + 1))
    have hε_pos : 0 < ε := div_pos hg_pos (by positivity)
    let c' : Space4 := cF + ε • u
    have hcF_const : ∀ j ∈ F, ⟪toSpace4 (P j), cF⟫ = ⟪toSpace4 (P i0), cF⟫ := by
      intro j hj
      have hj_cF : j ∈ argminOn P univ cF := hcF_arg.symm ▸ hj
      linarith [(mem_filter.mp hi0_cF).2 j (mem_univ j), (mem_filter.mp hj_cF).2 i0 (mem_univ i0)]
    have hc'_out : ∀ k ∈ Uout, ⟪toSpace4 (P i0), c'⟫ < ⟪toSpace4 (P k), c'⟫ := by
      intro k hk
      have hgk : g ≤ ⟪toSpace4 (P k) - toSpace4 (P i0), cF⟫ :=
        Finset.inf'_le (fun j => ⟪toSpace4 (P j) - toSpace4 (P i0), cF⟫) hk
      have hMk : |⟪toSpace4 (P k) - toSpace4 (P i0), u⟫| ≤ M :=
        Finset.le_sup' (fun j => |⟪toSpace4 (P j) - toSpace4 (P i0), u⟫|) hk
      have h_abs := (abs_le.mp hMk).1
      have hεM : ε * M < g := by
        have h1 : ε * (2 * (M + 1)) = g := div_mul_cancel₀ g (by positivity)
        nlinarith
      dsimp [c']
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rw [inner_sub_left] at hgk h_abs
      nlinarith
    refine ⟨(mem_exposedFacesOn_iff P univ G).mpr ⟨c', ?_⟩, hG_ssub⟩
    ext i
    simp only [argminOn, mem_filter, mem_univ, true_and, forall_true_left]
    constructor
    · intro hmin
      have hiF : i ∈ F := by
        by_contra hi_notF
        linarith [hc'_out i (mem_sdiff.mpr ⟨mem_univ i, hi_notF⟩), hmin i0]
      rw [← hu_arg]
      refine mem_filter.mpr ⟨hiF, fun j hjF => ?_⟩
      have h1 := hmin j
      dsimp [c'] at h1
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hcF_const i hiF, hcF_const j hjF] at h1
      nlinarith
    · intro hiG j
      have hiF : i ∈ F := hG_sub_F hiG
      have hi_u : i ∈ argminOn P F u := hu_arg.symm ▸ hiG
      have hi_le_i0 : ⟪toSpace4 (P i), u⟫ ≤ ⟪toSpace4 (P i0), u⟫ := (mem_filter.mp hi_u).2 i0 hi0F
      by_cases hjF : j ∈ F
      · have hi_le_j : ⟪toSpace4 (P i), u⟫ ≤ ⟪toSpace4 (P j), u⟫ := (mem_filter.mp hi_u).2 j hjF
        dsimp [c']
        rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hcF_const i hiF, hcF_const j hjF]
        nlinarith
      · have h_i0_lt_j := hc'_out j (mem_sdiff.mpr ⟨mem_univ j, hjF⟩)
        have hi_le_i0' : ⟪toSpace4 (P i), c'⟫ ≤ ⟪toSpace4 (P i0), c'⟫ := by
          dsimp [c']
          rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            hcF_const i hiF]
          nlinarith
        linarith
  · rintro ⟨hG_exp, hG_ssub⟩
    obtain ⟨u, rfl⟩ := (mem_exposedFacesOn_iff P univ G).mp hG_exp
    have hsub : argminOn P univ u ⊆ F := hG_ssub.subset
    refine ⟨(mem_exposedFacesOn_iff P F _).mpr ⟨u, ?_⟩, hG_ssub.ne⟩
    ext i
    simp only [argminOn, mem_filter]
    constructor
    · rintro ⟨hiF, hminF⟩
      obtain ⟨i0, hi0_u⟩ := argminOn_nonempty P huniv u
      have hi0F : i0 ∈ F := hsub hi0_u
      refine ⟨mem_univ i, fun j _ => ?_⟩
      linarith [hminF i0 hi0F, (mem_filter.mp hi0_u).2 j (mem_univ j)]
    · rintro ⟨_, hminU⟩
      exact ⟨hsub (mem_filter.mpr ⟨mem_univ i, hminU⟩), fun j _ => hminU j (mem_univ j)⟩

/-- **四维凸多胞体无条件 Euler 关系、脊面双计数与最佳常数 `8` 富维面主定理**（顶点表示版）：
    给定 `ℝ⁴` 中任意仿射满维（`orthDiffSubspace P univ = ⊥`）且逐点极值分离（`pointSep`）的有限点集 `P : Fin n → Fin 4 → ℝ`，
    **无需假设任何 Euler 关系或脊面双计数前提**，即可自动导出：
    1. `5 ≤ n` 且每个三维暴露维面 `F ∈ facets4D P` 至少含 `4` 个顶点；
    2. 四维 Euler–Poincaré 公式 `n - f₁ + f₂ - f₃ = 0`；
    3. 脊面双计数恒等式 `∑_{F ∈ facets4D P} r_F = 2 f₂`；
    4. 每个三维维面的三维 Euler 公式 `k_F - e_F + r_F = 2`；
    5. 二次预算不等式 `∑_{F ∈ facets4D P} k_F(k_F - 3) ≤ 2n(n - 3)`，以及对一切 `r ≥ 3`（记 `s = max 4 r`）：
       `s(s - 3) · #{F ∈ facets4D P : k_F ≥ r} ≤ 2n(n - 3)` 与 `r² · #{F ∈ facets4D P : k_F ≥ r} ≤ 8n(n - 3)`！ -/
theorem unconditional_rich_facets_of_4d_vertices {n : ℕ} (P : Fin n → Fin 4 → ℝ)
    (hfull : orthDiffSubspace P univ = ⊥)
    (pointSep : ∀ i j : Fin n, i ≠ j → ∃ w : LiftSpace,
      ⟪homogeneous4 (P i), w⟫ = 0 ∧ 0 < ⟪homogeneous4 (P j), w⟫ ∧
      ∀ k : Fin n, 0 ≤ ⟪homogeneous4 (P k), w⟫) :
    5 ≤ n ∧
    (∀ F ∈ facets4D P, 4 ≤ F.card) ∧
    ((n : ℝ) - ((exposedPairs (homogeneous4 ∘ P)).card : ℝ) +
      ((ridges4D P).card : ℝ) - ((facets4D P).card : ℝ) = 0) ∧
    ((∑ F ∈ facets4D P, ((ridges4D P).filter (· ⊆ F)).card) = 2 * (ridges4D P).card) ∧
    (∀ F ∈ facets4D P,
      (F.card : ℝ) - ((F.powersetCard 2 ∩ exposedPairs (homogeneous4 ∘ P)).card : ℝ) +
        (((ridges4D P).filter (· ⊆ F)).card : ℝ) = 2) ∧
    ((∑ F ∈ facets4D P, (F.card : ℝ) * ((F.card : ℝ) - 3)) ≤ 2 * (n : ℝ) * ((n : ℝ) - 3)) ∧
    (∀ r : ℕ, 3 ≤ r →
      let s := max 4 r
      ((s : ℝ) * ((s : ℝ) - 3)) * (((facets4D P).filter (fun F => r ≤ F.card)).card : ℝ) ≤
        2 * (n : ℝ) * ((n : ℝ) - 3) ∧
      (r : ℝ) ^ 2 * (((facets4D P).filter (fun F => r ≤ F.card)).card : ℝ) ≤
        8 * (n : ℝ) * ((n : ℝ) - 3)) := by
  have hn_pos : 0 < n := pos_of_orthDiffSubspace_univ_eq_bot P hfull
  have huniv : (univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn_pos)
  -- 1. n ≥ 5 且每个三维维面至少 4 个顶点
  have hn5 : 5 ≤ n := by
    have h4 := four_le_finrank_orthDiff_add_card_sub_one P huniv
    rw [hfull, finrank_bot, card_univ, Fintype.card_fin] at h4
    omega
  have hh4 : ∀ F ∈ facets4D P, 4 ≤ F.card := by
    intro F hF
    obtain ⟨hF_exp, hF_rank⟩ := mem_filter.mp hF
    obtain ⟨c, rfl⟩ := (mem_exposedFacesOn_iff P univ F).mp hF_exp
    have h4 := four_le_finrank_orthDiff_add_card_sub_one P (argminOn_nonempty P huniv c)
    rw [hF_rank] at h4
    omega
  -- 2. 刻画各余维数层：k = 0 恰为 {univ}，k = 4 恰为单点集族，k = 3 恰为 exposedPairs
  let E := exposedFacesOn P univ
  have hE_nonempty_mem : ∀ F ∈ E, F.Nonempty := by
    intro F hF; obtain ⟨c, rfl⟩ := (mem_exposedFacesOn_iff P univ F).mp hF
    exact argminOn_nonempty P huniv c
  have hE_rank_le4 : ∀ F ∈ E, Module.finrank ℝ (orthDiffSubspace P F) ≤ 4 := by
    intro F _
    have h := Submodule.finrank_le (orthDiffSubspace P F)
    rwa [finrank_euclideanSpace_fin] at h
  have hE0 : E.filter (fun F => Module.finrank ℝ (orthDiffSubspace P F) = 0) = {univ} := by
    ext F
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hFE, hr0⟩
      obtain ⟨c, rfl⟩ := (mem_exposedFacesOn_iff P univ F).mp hFE
      have hbot : orthDiffSubspace P (argminOn P univ c) = ⊥ :=
        submodule_eq_bot_of_finrank_zero _ hr0
      have hc0 : c = 0 := by
        have hc_in := coneOn_subset_orthDiff P univ (argminOn P univ c) rfl
        rwa [SetLike.mem_coe, hbot, Submodule.mem_bot] at hc_in
      rw [hc0]; ext i; simp [argminOn]
    · rintro rfl
      refine ⟨(mem_exposedFacesOn_iff P univ univ).mpr ⟨0, by ext i; simp [argminOn]⟩, ?_⟩
      rw [hfull, finrank_bot]
  have hE4 : E.filter (fun F => Module.finrank ℝ (orthDiffSubspace P F) = 4) =
      (univ : Finset (Fin n)).image (fun i => ({i} : Finset (Fin n))) := by
    ext F
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hFE, hr4⟩
      have hc1 := (finrank_orthDiff_eq_four_iff P pointSep (hE_nonempty_mem F hFE)).mp hr4
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨ci, hci⟩ := exists_singleton_argmin_of_pointSep P pointSep i
      refine ⟨(mem_exposedFacesOn_iff P univ {i}).mpr ⟨ci, hci⟩, ?_⟩
      exact (finrank_orthDiff_eq_four_iff P pointSep (singleton_nonempty i)).mpr (card_singleton i)
  have hE4_card : (E.filter (fun F => Module.finrank ℝ (orthDiffSubspace P F) = 4)).card = n := by
    rw [hE4, card_image_of_injective _ (fun a b h => mem_singleton.mp (h ▸ mem_singleton_self a)),
      card_univ, Fintype.card_fin]
  have hE3 : E.filter (fun F => Module.finrank ℝ (orthDiffSubspace P F) = 3) =
      exposedPairs (homogeneous4 ∘ P) := by
    ext F
    simp only [mem_filter, exposedPairs, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨hFE, hr3⟩
      have hc2 := (finrank_orthDiff_eq_three_iff P pointSep hFE).mp hr3
      obtain ⟨_, w, hnn, htr⟩ := (mem_exposedFacesOn_univ_iff_supportTrace hn_pos P F).mp hFE
      exact ⟨hc2, w, hnn, htr⟩
    · rintro ⟨hc2, w, hnn, htr⟩
      have hne : F.Nonempty := Finset.card_pos.mp (by omega)
      have hFE := (mem_exposedFacesOn_univ_iff_supportTrace hn_pos P F).mpr ⟨hne, w, hnn, htr⟩
      exact ⟨hFE, (finrank_orthDiff_eq_three_iff P pointSep hFE).mpr hc2⟩
  -- 3. 四维 Euler 公式：n - f₁ + f₂ - f₃ = 0
  have heuler4 : (n : ℝ) - ((exposedPairs (homogeneous4 ∘ P)).card : ℝ) +
      ((ridges4D P).card : ℝ) - ((facets4D P).card : ℝ) = 0 := by
    have hsum := exposedFacesOn_euler_sum P huniv
    -- 按 finrank ∈ {0, 1, 2, 3, 4} 将 E 上的求和拆为五项
    have hsplit : ∀ F ∈ E,
        (-1 : ℤ) ^ (Module.finrank ℝ (orthDiffSubspace P F)) =
          (if Module.finrank ℝ (orthDiffSubspace P F) = 0 then 1 else 0) +
          (if Module.finrank ℝ (orthDiffSubspace P F) = 1 then -1 else 0) +
          (if Module.finrank ℝ (orthDiffSubspace P F) = 2 then 1 else 0) +
          (if Module.finrank ℝ (orthDiffSubspace P F) = 3 then -1 else 0) +
          (if Module.finrank ℝ (orthDiffSubspace P F) = 4 then 1 else 0) := by
      intro F hFE
      have hle := hE_rank_le4 F hFE
      rcases (show Module.finrank ℝ (orthDiffSubspace P F) = 0 ∨
                   Module.finrank ℝ (orthDiffSubspace P F) = 1 ∨
                   Module.finrank ℝ (orthDiffSubspace P F) = 2 ∨
                   Module.finrank ℝ (orthDiffSubspace P F) = 3 ∨
                   Module.finrank ℝ (orthDiffSubspace P F) = 4 by omega) with
        h | h | h | h | h <;> simp [h]
    rw [Finset.sum_congr rfl hsplit] at hsum
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
    change ((E.filter fun F => Module.finrank ℝ (orthDiffSubspace P F) = 0).card : ℤ) * 1 +
      ((facets4D P).card : ℤ) * (-1) +
      ((ridges4D P).card : ℤ) * 1 +
      ((E.filter fun F => Module.finrank ℝ (orthDiffSubspace P F) = 3).card : ℤ) * (-1) +
      ((E.filter fun F => Module.finrank ℝ (orthDiffSubspace P F) = 4).card : ℤ) * 1 = 1 at hsum
    rw [hE0, card_singleton, hE3, hE4_card] at hsum
    have hint : (n : ℤ) - ((exposedPairs (homogeneous4 ∘ P)).card : ℤ) +
        ((ridges4D P).card : ℤ) - ((facets4D P).card : ℤ) = 0 := by omega
    exact_mod_cast hint
  -- 4. 脊面双计数恒等式 ∑_{F ∈ facets4D P} r_F = 2 f₂
  have hridgeSum : (∑ F ∈ facets4D P, ((ridges4D P).filter (· ⊆ F)).card) =
      2 * (ridges4D P).card := by
    calc (∑ F ∈ facets4D P, ((ridges4D P).filter (· ⊆ F)).card)
        = ∑ R ∈ ridges4D P, ((facets4D P).filter (fun F => R ⊆ F)).card := by
            simp only [card_filter]; exact sum_comm
      _ = ∑ _R ∈ ridges4D P, 2 :=
            sum_congr rfl (fun R hR => card_facets4D_containing_ridge_eq_two P hfull hR)
      _ = 2 * (ridges4D P).card := by simp [Nat.mul_comm]
  -- 5. 每个三维暴露维面的三维 Euler 公式 k_F - e_F + r_F = 2
  have heulerF : ∀ F ∈ facets4D P,
      (F.card : ℝ) - ((F.powersetCard 2 ∩ exposedPairs (homogeneous4 ∘ P)).card : ℝ) +
        (((ridges4D P).filter (· ⊆ F)).card : ℝ) = 2 := by
    intro F hF
    have hF_card4 := hh4 F hF
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hF_exp, hF_rank⟩ := mem_filter.mp hF
    have hsumF := exposedFacesOn_euler_sum P hF_ne
    let EF := exposedFacesOn P F
    -- 证明 EF 中每个子面 G 的余维数 ∈ {1, 2, 3, 4}，且余维数为 1 当且仅当 G = F
    have hEF_rank : ∀ G ∈ EF,
        1 ≤ Module.finrank ℝ (orthDiffSubspace P G) ∧
        Module.finrank ℝ (orthDiffSubspace P G) ≤ 4 := by
      intro G hG
      obtain ⟨c, rfl⟩ := (mem_exposedFacesOn_iff P F G).mp hG
      have hsub : argminOn P F c ⊆ F := argminOn_subset P F c
      have hLF_le : orthDiffSubspace P F ≤ orthDiffSubspace P (argminOn P F c) := by
        intro x hx; rw [mem_orthDiffSubspace] at hx ⊢
        intro i hi j hj; exact hx i (hsub hi) j (hsub hj)
      have h1 : 1 ≤ Module.finrank ℝ (orthDiffSubspace P (argminOn P F c)) := by
        rw [← hF_rank]; exact Submodule.finrank_mono hLF_le
      have h2 := Submodule.finrank_le (orthDiffSubspace P (argminOn P F c))
      rw [finrank_euclideanSpace_fin] at h2
      exact ⟨h1, h2⟩
    have hEF1 : EF.filter (fun G => Module.finrank ℝ (orthDiffSubspace P G) = 1) = {F} := by
      ext G
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hGE, hr1⟩
        obtain ⟨c, rfl⟩ := (mem_exposedFacesOn_iff P F G).mp hGE
        have hsub : argminOn P F c ⊆ F := argminOn_subset P F c
        have hLF_le : orthDiffSubspace P F ≤ orthDiffSubspace P (argminOn P F c) := by
          intro x hx; rw [mem_orthDiffSubspace] at hx ⊢
          intro i hi j hj; exact hx i (hsub hi) j (hsub hj)
        have heq_sub : orthDiffSubspace P F = orthDiffSubspace P (argminOn P F c) :=
          Submodule.eq_of_le_of_finrank_eq hLF_le (by rw [hF_rank, hr1])
        have hc_in_LF : c ∈ orthDiffSubspace P F := by
          rw [heq_sub]; exact coneOn_subset_orthDiff P F (argminOn P F c) rfl
        ext i
        simp only [argminOn, mem_filter]
        refine ⟨fun h => h.1, fun hiF => ⟨hiF, fun j hjF => ?_⟩⟩
        have h0 := (mem_orthDiffSubspace P F c).mp hc_in_LF i hiF j hjF
        rw [real_inner_comm, inner_sub_left] at h0; linarith
      · intro hGF
        rw [hGF]
        exact ⟨(mem_exposedFacesOn_iff P F F).mpr ⟨0, by ext i; simp [argminOn]⟩, hF_rank⟩
    have hEF2 : EF.filter (fun G => Module.finrank ℝ (orthDiffSubspace P G) = 2) =
        (ridges4D P).filter (· ⊆ F) := by
      ext G
      simp only [ridges4D, mem_filter]
      constructor
      · rintro ⟨hGE, hr2⟩
        have hGF_ne : G ≠ F := fun h => by rw [h, hF_rank] at hr2; omega
        obtain ⟨hGU, hssub⟩ := (mem_exposedFacesOn_facet_iff P hfull hF G).mp ⟨hGE, hGF_ne⟩
        exact ⟨⟨hGU, hr2⟩, hssub.subset⟩
      · rintro ⟨⟨hGU, hr2⟩, hsub⟩
        have hGF_ne : G ≠ F := fun h => by rw [h, hF_rank] at hr2; omega
        have hGE := ((mem_exposedFacesOn_facet_iff P hfull hF G).mpr
          ⟨hGU, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hGF_ne⟩⟩).1
        exact ⟨hGE, hr2⟩
    have hEF3 : EF.filter (fun G => Module.finrank ℝ (orthDiffSubspace P G) = 3) =
        F.powersetCard 2 ∩ exposedPairs (homogeneous4 ∘ P) := by
      ext G
      simp only [mem_filter, mem_inter, mem_powersetCard]
      constructor
      · rintro ⟨hGE, hr3⟩
        have hGF_ne : G ≠ F := fun h => by rw [h, hF_rank] at hr3; omega
        obtain ⟨hGU, hssub⟩ := (mem_exposedFacesOn_facet_iff P hfull hF G).mp ⟨hGE, hGF_ne⟩
        have hGP : G ∈ exposedPairs (homogeneous4 ∘ P) := by
          rw [← hE3]; exact mem_filter.mpr ⟨hGU, hr3⟩
        exact ⟨⟨hssub.subset, (mem_powersetCard.mp (mem_filter.mp hGP).1).2⟩, hGP⟩
      · rintro ⟨⟨hsub, hc2⟩, hGP⟩
        have hr3_mem : G ∈ E.filter (fun H => Module.finrank ℝ (orthDiffSubspace P H) = 3) := by
          rwa [hE3]
        obtain ⟨hGU, hr3⟩ := mem_filter.mp hr3_mem
        have hGF_ne : G ≠ F := fun h => by rw [h] at hc2; omega
        have hGE := ((mem_exposedFacesOn_facet_iff P hfull hF G).mpr
          ⟨hGU, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hGF_ne⟩⟩).1
        exact ⟨hGE, hr3⟩
    have hEF4 : EF.filter (fun G => Module.finrank ℝ (orthDiffSubspace P G) = 4) =
        F.image (fun i => ({i} : Finset (Fin n))) := by
      ext G
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨hGE, hr4⟩
        obtain ⟨c, hGc⟩ := (mem_exposedFacesOn_iff P F G).mp hGE
        have hG_ne : G.Nonempty := hGc ▸ argminOn_nonempty P hF_ne c
        have hsub : G ⊆ F := hGc ▸ argminOn_subset P F c
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp ((finrank_orthDiff_eq_four_iff P pointSep hG_ne).mp hr4)
        exact ⟨i, hsub (mem_singleton_self i), rfl⟩
      · rintro ⟨i, hiF, rfl⟩
        have hr4_mem : ({i} : Finset (Fin n)) ∈
            E.filter (fun H => Module.finrank ℝ (orthDiffSubspace P H) = 4) := by
          rw [hE4]; exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
        obtain ⟨hGU, hr4⟩ := mem_filter.mp hr4_mem
        have hsub : ({i} : Finset (Fin n)) ⊆ F := singleton_subset_iff.mpr hiF
        have hne : ({i} : Finset (Fin n)) ≠ F := fun h => by
          have := congrArg Finset.card h; simp at this; omega
        have hGE := ((mem_exposedFacesOn_facet_iff P hfull hF {i}).mpr
          ⟨hGU, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩⟩).1
        exact ⟨hGE, hr4⟩
    have hEF4_card : (EF.filter (fun G => Module.finrank ℝ (orthDiffSubspace P G) = 4)).card =
        F.card := by
      rw [hEF4, card_image_of_injective _ (fun a b h => mem_singleton.mp (h ▸ mem_singleton_self a))]
    have hsplitF : ∀ G ∈ EF,
        (-1 : ℤ) ^ (Module.finrank ℝ (orthDiffSubspace P G)) =
          (if Module.finrank ℝ (orthDiffSubspace P G) = 1 then -1 else 0) +
          (if Module.finrank ℝ (orthDiffSubspace P G) = 2 then 1 else 0) +
          (if Module.finrank ℝ (orthDiffSubspace P G) = 3 then -1 else 0) +
          (if Module.finrank ℝ (orthDiffSubspace P G) = 4 then 1 else 0) := by
      intro G hGE
      obtain ⟨h1, h2⟩ := hEF_rank G hGE
      rcases (show Module.finrank ℝ (orthDiffSubspace P G) = 1 ∨
                   Module.finrank ℝ (orthDiffSubspace P G) = 2 ∨
                   Module.finrank ℝ (orthDiffSubspace P G) = 3 ∨
                   Module.finrank ℝ (orthDiffSubspace P G) = 4 by omega) with
        h | h | h | h <;> simp [h]
    rw [Finset.sum_congr rfl hsplitF] at hsumF
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsumF
    rw [hEF1, card_singleton, hEF2, hEF3, hEF4_card] at hsumF
    have hintF : (F.card : ℤ) - ((F.powersetCard 2 ∩ exposedPairs (homogeneous4 ∘ P)).card : ℤ) +
        (((ridges4D P).filter (· ⊆ F)).card : ℤ) = 2 := by
      change (1 : ℤ) * (-1) + (((ridges4D P).filter (· ⊆ F)).card : ℤ) * 1 +
        ((F.powersetCard 2 ∩ exposedPairs (homogeneous4 ∘ P)).card : ℤ) * (-1) +
        (F.card : ℤ) * 1 = 1 at hsumF
      omega
    exact_mod_cast hintF
  -- 6. 非棱顶点对至多共属 2 个三维暴露维面，由此合龙 ∑_F k_F(k_F - 3) ≤ 2n(n - 3) 及常数 8 上界！
  let U := homogeneous4 ∘ P
  let ev : Fin (facets4D P).card ≃ ↥(facets4D P) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  have hfac_support : ∀ f : Fin (facets4D P).card,
      ∃ w : LiftSpace, (∀ k : Fin n, 0 ≤ ⟪U k, w⟫) ∧ supportTrace U w = (ev f).1 := by
    intro f
    have hfE : (ev f).1 ∈ E := (mem_filter.mp (ev f).2).1
    exact ((mem_exposedFacesOn_univ_iff_supportTrace hn_pos P (ev f).1).mp hfE).2
  let W (f : Fin (facets4D P).card) : LiftSpace := Classical.choose (hfac_support f)
  have hW_nn : ∀ f i, 0 ≤ ⟪U i, W f⟫ := fun f => (Classical.choose_spec (hfac_support f)).1
  have hW_tr : ∀ f, supportTrace U (W f) = (ev f).1 := fun f => (Classical.choose_spec (hfac_support f)).2
  -- 三维维面族两两互不包含
  have hW_anti : ∀ e f : Fin (facets4D P).card, e ≠ f → ¬ supportTrace U (W e) ⊆ supportTrace U (W f) := by
    intro e f hef hsub
    rw [hW_tr e, hW_tr f] at hsub
    obtain ⟨heE, he_rank⟩ := mem_filter.mp (ev e).2
    obtain ⟨hfE, hf_rank⟩ := mem_filter.mp (ev f).2
    have hLF_le : orthDiffSubspace P (ev f).1 ≤ orthDiffSubspace P (ev e).1 := by
      intro c hc; rw [mem_orthDiffSubspace] at hc ⊢
      intro i hi j hj; exact hc i (hsub hi) j (hsub hj)
    have hL_eq : orthDiffSubspace P (ev f).1 = orthDiffSubspace P (ev e).1 :=
      Submodule.eq_of_le_of_finrank_eq hLF_le (by rw [he_rank, hf_rank])
    obtain ⟨ce, hce⟩ := (mem_exposedFacesOn_iff P univ (ev e).1).mp heE
    obtain ⟨cf, hcf⟩ := (mem_exposedFacesOn_iff P univ (ev f).1).mp hfE
    have hce_L : ce ∈ orthDiffSubspace P (ev e).1 := coneOn_subset_orthDiff P univ _ hce
    have hcf_L : cf ∈ orthDiffSubspace P (ev e).1 := hL_eq ▸ coneOn_subset_orthDiff P univ _ hcf
    have hce_ne : ce ≠ 0 := fun h0 => by
      have : argminOn P univ 0 = univ := by ext i; simp [argminOn]
      rw [h0, this] at hce; rw [← hce, hfull, finrank_bot] at he_rank; omega
    have hce_pos : 0 < ⟪ce, ce⟫ := real_inner_self_pos.mpr hce_ne
    let α : ℝ := ⟪cf, ce⟫ / ⟪ce, ce⟫
    have hcf_eq : cf = α • ce := by
      let Lperp : Submodule ℝ Space4 := orthDiffSubspace P (ev e).1 ⊓ (Submodule.span ℝ {ce})ᗮ
      have hr0 : Module.finrank ℝ Lperp = 0 := by
        have h1 := finrank_inf_orth_add_one _ ce ce hce_L hce_pos.ne'
        rw [he_rank] at h1
        change Module.finrank ℝ Lperp + 1 = 1 at h1
        omega
      have hbot : Lperp = ⊥ := submodule_eq_bot_of_finrank_zero Lperp hr0
      let z : Space4 := cf - α • ce
      have hz_L : z ∈ orthDiffSubspace P (ev e).1 :=
        (orthDiffSubspace P (ev e).1).sub_mem hcf_L ((orthDiffSubspace P (ev e).1).smul_mem α hce_L)
      have hz_ce : ⟪z, ce⟫ = 0 := by
        dsimp [z, α]; rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hce_pos.ne', sub_self]
      have hz_bot : z ∈ Lperp := ⟨hz_L, (Submodule.mem_orthogonal _ z).mpr fun u hu => by
        rw [Submodule.mem_span_singleton] at hu; obtain ⟨a, rfl⟩ := hu
        rw [real_inner_smul_left, real_inner_comm, hz_ce, mul_zero]⟩
      rw [hbot, Submodule.mem_bot] at hz_bot
      exact sub_eq_zero.mp hz_bot
    have hα_pos : 0 < α := by
      by_contra hα_le
      push Not at hα_le
      rcases eq_or_lt_of_le hα_le with hα0 | hα_neg
      · rw [hα0, zero_smul] at hcf_eq
        have : argminOn P univ 0 = univ := by ext i; simp [argminOn]
        rw [hcf_eq, this] at hcf; rw [← hcf, hfull, finrank_bot] at hf_rank; omega
      · obtain ⟨i0, hi0_e⟩ := argminOn_nonempty P huniv ce
        have hi0_f : i0 ∈ argminOn P univ cf := hcf.symm ▸ hsub (hce ▸ hi0_e)
        have hf_ne_univ : (ev f).1 ≠ univ := fun h => by
          rw [h, hfull, finrank_bot] at hf_rank; omega
        have hex_out : ∃ k : Fin n, k ∉ (ev f).1 := by
          by_contra hall; push Not at hall
          exact hf_ne_univ (Subset.antisymm (subset_univ _) (fun k _ => hall k))
        obtain ⟨k, hk_out⟩ := hex_out
        have hlt_f := argminOn_lt_of_not_mem P hi0_f (mem_univ k) (hcf.symm ▸ hk_out)
        have hle_e := (mem_filter.mp hi0_e).2 k (mem_univ k)
        rw [hcf_eq, real_inner_smul_right, real_inner_smul_right] at hlt_f
        nlinarith
    have heq_set : (ev f).1 = (ev e).1 := by
      rw [← hcf, hcf_eq, argminOn_smul_pos P univ ce hα_pos, hce]
    exact hef (ev.injective (Subtype.ext heq_set.symm))
  have htwo_idx := exposed_nonedge_at_most_two U W pointSep hW_nn hW_anti
  have htwo_set : ∀ t ∈ (univ : Finset (Fin n)).powersetCard 2 \ exposedPairs U,
      ((facets4D P).filter (fun F => t ⊆ F)).card ≤ 2 := by
    intro t ht
    have hbij : ((facets4D P).filter (fun F => t ⊆ F)).card =
        (univ.filter (fun f : Fin (facets4D P).card => t ⊆ supportTrace U (W f))).card := by
      refine Finset.card_bij (fun F hF => ev.symm ⟨F, (mem_filter.mp hF).1⟩) ?_ ?_ ?_
      · intro F hF
        obtain ⟨hF_mem, htF⟩ := mem_filter.mp hF
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [hW_tr]; simpa using htF
      · intro F1 hF1 F2 hF2 heq
        have hsub_eq := ev.symm.injective heq
        exact congrArg Subtype.val hsub_eq
      · intro f hf
        have htf := (mem_filter.mp hf).2
        rw [hW_tr f] at htf
        refine ⟨(ev f).1, mem_filter.mpr ⟨(ev f).2, htf⟩, by simp⟩
    rw [hbij]
    exact htwo_idx t ht
  -- 由双计数得到二次预算 ∑_{F ∈ facets4D P} k_F(k_F - 3) ≤ 2n(n - 3)
  have hnonedge := nonedge_facet_double_count (univ : Finset (Fin n)) (facets4D P) id
    (exposedPairs U) (fun _ _ => subset_univ _) (filter_subset _ _) htwo_set
  rw [card_univ, Fintype.card_fin] at hnonedge
  have hD_real : (∑ F ∈ facets4D P, ((F.powersetCard 2 \ exposedPairs U).card : ℝ)) ≤
      2 * ((n.choose 2 : ℝ) - ((exposedPairs U).card : ℝ)) := by
    have hecard : (exposedPairs U).card ≤ n.choose 2 := by
      have hsub : exposedPairs U ⊆ (univ : Finset (Fin n)).powersetCard 2 := filter_subset _ _
      have := card_le_card hsub
      simpa [card_powersetCard] using this
    have hcast : ((∑ F ∈ facets4D P, (F.powersetCard 2 \ exposedPairs U).card : ℕ) : ℝ) ≤
        ((2 * (n.choose 2 - (exposedPairs U).card) : ℕ) : ℝ) := by exact_mod_cast hnonedge
    rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hecard] at hcast
    simpa using hcast
  have hA_id : ∀ F ∈ facets4D P,
      (F.card : ℝ) * ((F.card : ℝ) - 3) =
        2 * ((F.powersetCard 2 \ exposedPairs U).card : ℝ) +
        2 * (((ridges4D P).filter (· ⊆ F)).card : ℝ) - 4 := by
    intro F hF
    have hc := card_sdiff_add_card_inter (F.powersetCard 2) (exposedPairs U)
    rw [card_powersetCard] at hc
    have hcr : ((F.powersetCard 2 \ exposedPairs U).card : ℝ) +
        ((F.powersetCard 2 ∩ exposedPairs U).card : ℝ) = (F.card.choose 2 : ℝ) := by
      exact_mod_cast hc
    rw [Nat.cast_choose_two] at hcr
    have heu := heulerF F hF
    linarith
  have hsum_budget : (∑ F ∈ facets4D P, (F.card : ℝ) * ((F.card : ℝ) - 3)) ≤
      2 * (n : ℝ) * ((n : ℝ) - 3) := by
    rw [Finset.sum_congr rfl hA_id]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    have hR_real : (∑ F ∈ facets4D P, (((ridges4D P).filter (· ⊆ F)).card : ℝ)) =
        2 * ((ridges4D P).card : ℝ) := by exact_mod_cast hridgeSum
    rw [hR_real]
    rw [Nat.cast_choose_two] at hD_real
    nlinarith [hD_real, heuler4]
  refine ⟨hn5, hh4, heuler4, hridgeSum, heulerF, hsum_budget, ?_⟩
  intro r hr
  let s : ℕ := max 4 r
  have hs4 : 4 ≤ s := le_max_left 4 r
  have hsr : r ≤ s := le_max_right 4 r
  have hmarkov_term : ∀ F ∈ facets4D P,
      (if r ≤ F.card then ((s : ℝ) * ((s : ℝ) - 3)) else 0) ≤
        (F.card : ℝ) * ((F.card : ℝ) - 3) := by
    intro F hF
    have hk4 := hh4 F hF
    split_ifs with hrf
    · have hks : (s : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast (max_le hk4 hrf)
      have hs4' : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4
      nlinarith
    · have hk4' : (4 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hk4
      nlinarith
  have hmarkov_sum := Finset.sum_le_sum hmarkov_term
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm] at hmarkov_sum
  have hs_bound : ((s : ℝ) * ((s : ℝ) - 3)) * (((facets4D P).filter (fun F => r ≤ F.card)).card : ℝ) ≤
      2 * (n : ℝ) * ((n : ℝ) - 3) := le_trans hmarkov_sum hsum_budget
  have hr2_le_4s : (r : ℝ) ^ 2 ≤ 4 * ((s : ℝ) * ((s : ℝ) - 3)) := by
    have hI := r_sq_le_four_k_k_minus_3 (r : Int) (s : Int) (by omega) (by omega) (by omega)
    have hR : ((r : Int) * (r : Int) : ℝ) ≤ ((4 * ((s : Int) * ((s : Int) - 3)) : Int) : ℝ) := by
      exact_mod_cast hI
    push_cast at hR
    nlinarith
  have hcard_nn : (0 : ℝ) ≤ (((facets4D P).filter (fun F => r ≤ F.card)).card : ℝ) :=
    Nat.cast_nonneg _
  refine ⟨hs_bound, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hr2_le_4s hcard_nn]

/-! ### 4. 从任意仿射满维有限点集 `S ⊂ ℝ⁴`（允许含凸包内部冗余点）提取极点并导出无条件富维面定理 -/

/-- 任意有限点集 `S ⊂ ℝ⁴` 的严格暴露极点（凸包顶点）集合。 -/
def exposedVertices4D (S : Finset (Fin 4 → ℝ)) : Finset (Fin 4 → ℝ) :=
  S.filter fun p => ∃ c : Space4, ∀ q ∈ S, q ≠ p → ⟪toSpace4 p, c⟫ < ⟪toSpace4 q, c⟫

/-- 词典序微扰引理：任意非空有限点集 `S ⊂ ℝ⁴` 上任意线性泛函 `c` 的极小值必在某个严格暴露极点处达到。 -/
theorem exists_exposedVertex_argmin (S : Finset (Fin 4 → ℝ)) (hS : S.Nonempty) (c : Space4) :
    ∃ v ∈ exposedVertices4D S, ∀ q ∈ S, ⟪toSpace4 v, c⟫ ≤ ⟪toSpace4 q, c⟫ := by
  -- 依次按 c、坐标 0、坐标 1、坐标 2、坐标 3 逐级收窄极小集，最终唯一剩下一个点 v*
  let Mc := S.filter fun p => ∀ q ∈ S, ⟪toSpace4 p, c⟫ ≤ ⟪toSpace4 q, c⟫
  have hMc : Mc.Nonempty := by
    obtain ⟨p, hpS, hmin⟩ := exists_min_image S (fun q => ⟪toSpace4 q, c⟫) hS
    exact ⟨p, mem_filter.mpr ⟨hpS, hmin⟩⟩
  let M0 := Mc.filter fun p => ∀ q ∈ Mc, p 0 ≤ q 0
  have hM0 : M0.Nonempty := by
    obtain ⟨p, hp, hmin⟩ := exists_min_image Mc (fun q => q 0) hMc
    exact ⟨p, mem_filter.mpr ⟨hp, hmin⟩⟩
  let M1 := M0.filter fun p => ∀ q ∈ M0, p 1 ≤ q 1
  have hM1 : M1.Nonempty := by
    obtain ⟨p, hp, hmin⟩ := exists_min_image M0 (fun q => q 1) hM0
    exact ⟨p, mem_filter.mpr ⟨hp, hmin⟩⟩
  let M2 := M1.filter fun p => ∀ q ∈ M1, p 2 ≤ q 2
  have hM2 : M2.Nonempty := by
    obtain ⟨p, hp, hmin⟩ := exists_min_image M1 (fun q => q 2) hM1
    exact ⟨p, mem_filter.mpr ⟨hp, hmin⟩⟩
  obtain ⟨v, hv2, hmin3⟩ := exists_min_image M2 (fun q => q 3) hM2
  have hv1 : v ∈ M1 := (mem_filter.mp hv2).1
  have hv0 : v ∈ M0 := (mem_filter.mp hv1).1
  have hvc : v ∈ Mc := (mem_filter.mp hv0).1
  have hvS : v ∈ S := (mem_filter.mp hvc).1
  -- 构造基向量 e_0..e_3 并适当选取递减正步长 ε_0..ε_3
  let e0 : Space4 := toSpace4 ![1, 0, 0, 0]
  let e1 : Space4 := toSpace4 ![0, 1, 0, 0]
  let e2 : Space4 := toSpace4 ![0, 0, 1, 0]
  let e3 : Space4 := toSpace4 ![0, 0, 0, 1]
  have he_eval : ∀ p : Fin 4 → ℝ,
      ⟪toSpace4 p, e0⟫ = p 0 ∧ ⟪toSpace4 p, e1⟫ = p 1 ∧
      ⟪toSpace4 p, e2⟫ = p 2 ∧ ⟪toSpace4 p, e3⟫ = p 3 := by
    intro p
    simp [toSpace4, e0, e1, e2, e3, PiLp.inner_apply, Fin.sum_univ_succ]
  -- 逐步叠加小扰动：给定当前泛函 u，使 v 在 A ⊆ S 上极小且在 S \ A 上严格大于 v，叠加 η • w 保持 S \ A 严格性
  have perturb_step : ∀ (A : Finset (Fin 4 → ℝ)) (u w : Space4),
      v ∈ A → A ⊆ S →
      (∀ q ∈ A, ⟪toSpace4 v, u⟫ = ⟪toSpace4 q, u⟫) →
      (∀ q ∈ S \ A, ⟪toSpace4 v, u⟫ < ⟪toSpace4 q, u⟫) →
      (∀ q ∈ A, ⟪toSpace4 v, w⟫ ≤ ⟪toSpace4 q, w⟫) →
      ∃ u' : Space4,
        (∀ q ∈ A.filter (fun q => ⟪toSpace4 v, w⟫ = ⟪toSpace4 q, w⟫),
          ⟪toSpace4 v, u'⟫ = ⟪toSpace4 q, u'⟫) ∧
        (∀ q ∈ S \ A.filter (fun q => ⟪toSpace4 v, w⟫ = ⟪toSpace4 q, w⟫),
          ⟪toSpace4 v, u'⟫ < ⟪toSpace4 q, u'⟫) := by
    intro A u w hvA hAS hu_eq hu_lt hw_le
    by_cases hSA : (S \ A).Nonempty
    · let g : ℝ := (S \ A).inf' hSA (fun q => ⟪toSpace4 q, u⟫ - ⟪toSpace4 v, u⟫)
      let B : ℝ := (S \ A).sup' hSA (fun q => |⟪toSpace4 q, w⟫ - ⟪toSpace4 v, w⟫|)
      have hg : 0 < g := by
        rw [Finset.lt_inf'_iff]; intro q hq; linarith [hu_lt q hq]
      obtain ⟨q0, hq0⟩ := hSA
      have hB : 0 ≤ B := le_trans (abs_nonneg _)
        (Finset.le_sup' (fun q => |⟪toSpace4 q, w⟫ - ⟪toSpace4 v, w⟫|) hq0)
      let η : ℝ := g / (2 * (B + 1))
      have hη : 0 < η := div_pos hg (by positivity)
      refine ⟨u + η • w, fun q hq => ?_, fun q hq => ?_⟩
      · obtain ⟨hqA, hqw⟩ := mem_filter.mp hq
        rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hu_eq q hqA, hqw]
      · obtain ⟨hqS, hq_not⟩ := mem_sdiff.mp hq
        rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        by_cases hqA : q ∈ A
        · have hw_ne : ⟪toSpace4 v, w⟫ ≠ ⟪toSpace4 q, w⟫ := fun he =>
            hq_not (mem_filter.mpr ⟨hqA, he⟩)
          have hw_lt : ⟪toSpace4 v, w⟫ < ⟪toSpace4 q, w⟫ := lt_of_le_of_ne (hw_le q hqA) hw_ne
          rw [hu_eq q hqA]; nlinarith
        · have hqSA : q ∈ S \ A := mem_sdiff.mpr ⟨hqS, hqA⟩
          have hgq : g ≤ ⟪toSpace4 q, u⟫ - ⟪toSpace4 v, u⟫ :=
            Finset.inf'_le (fun r => ⟪toSpace4 r, u⟫ - ⟪toSpace4 v, u⟫) hqSA
          have hBq : |⟪toSpace4 q, w⟫ - ⟪toSpace4 v, w⟫| ≤ B :=
            Finset.le_sup' (fun r => |⟪toSpace4 r, w⟫ - ⟪toSpace4 v, w⟫|) hqSA
          have h_abs := (abs_le.mp hBq).1
          have hηB : η * B < g := by
            have h1 : η * (2 * (B + 1)) = g := div_mul_cancel₀ g (by positivity)
            nlinarith
          nlinarith
    · have hSA_emp : S \ A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSA
      have hS_sub_A : S ⊆ A := sdiff_eq_empty_iff_subset.mp hSA_emp
      refine ⟨u + w, fun q hq => ?_, fun q hq => ?_⟩
      · obtain ⟨hqA, hqw⟩ := mem_filter.mp hq
        rw [inner_add_right, inner_add_right, hu_eq q hqA, hqw]
      · obtain ⟨hqS, hq_not⟩ := mem_sdiff.mp hq
        have hqA : q ∈ A := hS_sub_A hqS
        have hw_ne : ⟪toSpace4 v, w⟫ ≠ ⟪toSpace4 q, w⟫ := fun he =>
          hq_not (mem_filter.mpr ⟨hqA, he⟩)
        have hw_lt : ⟪toSpace4 v, w⟫ < ⟪toSpace4 q, w⟫ := lt_of_le_of_ne (hw_le q hqA) hw_ne
        rw [inner_add_right, inner_add_right, hu_eq q hqA]; linarith
  -- 连续四次调用 perturb_step 依次破除 e0, e1, e2, e3 平局
  have hMc_eq : ∀ q ∈ Mc, ⟪toSpace4 v, c⟫ = ⟪toSpace4 q, c⟫ := fun q hq =>
    le_antisymm ((mem_filter.mp hvc).2 q (mem_filter.mp hq).1) ((mem_filter.mp hq).2 v hvS)
  have hMc_lt : ∀ q ∈ S \ Mc, ⟪toSpace4 v, c⟫ < ⟪toSpace4 q, c⟫ := by
    intro q hq
    obtain ⟨hqS, hq_not⟩ := mem_sdiff.mp hq
    refine lt_of_le_of_ne ((mem_filter.mp hvc).2 q hqS) fun heq => hq_not (mem_filter.mpr ⟨hqS, fun r hrS => ?_⟩)
    linarith [(mem_filter.mp hvc).2 r hrS]
  have hM0_filt : Mc.filter (fun q => ⟪toSpace4 v, e0⟫ = ⟪toSpace4 q, e0⟫) = M0 := by
    ext q; simp only [M0, mem_filter, (he_eval v).1, (he_eval q).1]
    refine and_congr_right fun hqMc => ⟨fun heq r hrMc => by linarith [(mem_filter.mp hv0).2 r hrMc],
      fun hle => le_antisymm ((mem_filter.mp hv0).2 q hqMc) (hle v hvc)⟩
  obtain ⟨u0, hu0_eq, hu0_lt⟩ := perturb_step Mc c e0 hvc (filter_subset _ _) hMc_eq hMc_lt
    (fun q hq => by rw [(he_eval v).1, (he_eval q).1]; exact (mem_filter.mp hv0).2 q hq)
  rw [hM0_filt] at hu0_eq hu0_lt
  have hM1_filt : M0.filter (fun q => ⟪toSpace4 v, e1⟫ = ⟪toSpace4 q, e1⟫) = M1 := by
    ext q; simp only [M1, mem_filter, (he_eval v).2.1, (he_eval q).2.1]
    refine and_congr_right fun hqM0 => ⟨fun heq r hrM0 => by linarith [(mem_filter.mp hv1).2 r hrM0],
      fun hle => le_antisymm ((mem_filter.mp hv1).2 q hqM0) (hle v hv0)⟩
  obtain ⟨u1, hu1_eq, hu1_lt⟩ := perturb_step M0 u0 e1 hv0
    ((filter_subset _ _).trans (filter_subset _ _)) hu0_eq hu0_lt
    (fun q hq => by rw [(he_eval v).2.1, (he_eval q).2.1]; exact (mem_filter.mp hv1).2 q hq)
  rw [hM1_filt] at hu1_eq hu1_lt
  have hM2_filt : M1.filter (fun q => ⟪toSpace4 v, e2⟫ = ⟪toSpace4 q, e2⟫) = M2 := by
    ext q; simp only [M2, mem_filter, (he_eval v).2.2.1, (he_eval q).2.2.1]
    refine and_congr_right fun hqM1 => ⟨fun heq r hrM1 => by linarith [(mem_filter.mp hv2).2 r hrM1],
      fun hle => le_antisymm ((mem_filter.mp hv2).2 q hqM1) (hle v hv1)⟩
  obtain ⟨u2, hu2_eq, hu2_lt⟩ := perturb_step M1 u1 e2 hv1
    ((filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))) hu1_eq hu1_lt
    (fun q hq => by rw [(he_eval v).2.2.1, (he_eval q).2.2.1]; exact (mem_filter.mp hv2).2 q hq)
  rw [hM2_filt] at hu2_eq hu2_lt
  obtain ⟨u3, _, hu3_lt⟩ := perturb_step M2 u2 e3 hv2
    ((filter_subset _ _).trans ((filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))))
    hu2_eq hu2_lt
    (fun q hq => by rw [(he_eval v).2.2.2, (he_eval q).2.2.2]; exact hmin3 q hq)
  -- M2 中满足 q 3 = v 3 的元素全四维坐标与 v 相等，故必等于 v！
  have h_only_v : M2.filter (fun q => ⟪toSpace4 v, e3⟫ = ⟪toSpace4 q, e3⟫) = {v} := by
    ext q
    simp only [mem_filter, mem_singleton, (he_eval v).2.2.2, (he_eval q).2.2.2]
    constructor
    · rintro ⟨hqM2, heq3⟩
      have hqM1 : q ∈ M1 := (mem_filter.mp hqM2).1
      have hqM0 : q ∈ M0 := (mem_filter.mp hqM1).1
      have hqMc : q ∈ Mc := (mem_filter.mp hqM0).1
      have heq2 : v 2 = q 2 := le_antisymm ((mem_filter.mp hv2).2 q hqM1) ((mem_filter.mp hqM2).2 v hv1)
      have heq1 : v 1 = q 1 := le_antisymm ((mem_filter.mp hv1).2 q hqM0) ((mem_filter.mp hqM1).2 v hv0)
      have heq0 : v 0 = q 0 := le_antisymm ((mem_filter.mp hv0).2 q hqMc) ((mem_filter.mp hqM0).2 v hvc)
      funext idx
      fin_cases idx
      · exact heq0.symm
      · exact heq1.symm
      · exact heq2.symm
      · exact heq3.symm
    · rintro rfl; exact ⟨hv2, rfl⟩
  rw [h_only_v] at hu3_lt
  refine ⟨v, mem_filter.mpr ⟨hvS, u3, fun q hqS hqv => ?_⟩, (mem_filter.mp hvc).2⟩
  exact hu3_lt q (mem_sdiff.mpr ⟨hqS, mem_singleton.not.mpr hqv⟩)

/-- **任意满维有限点集凸包 `Q = conv(S) ⊂ ℝ⁴` 的无条件富维面与 Euler 主定理**：
    对 `ℝ⁴` 中任意仿射满维的非空有限点集 `S`（允许包含凸包内部点或面内冗余点），
    记其极点（顶点）集 `V = exposedVertices4D S`（`n = |V|`），则**无条件**存在 `V` 的枚举 `P : Fin n → Fin 4 → ℝ`，使得：
    1. `S` 与 `V` 在一切线性泛函下具有相同的极小值（即支撑超平面完全一致），且 `5 ≤ n`；
    2. `P` 自动满足四维 Euler 关系 `n - f₁ + f₂ - f₃ = 0`、脊面双计数 `∑ r_F = 2 f₂` 与每面三维 Euler 关系 `k_F - e_F + r_F = 2`；
    3. `∑_{F ∈ facets4D P} k_F(k_F - 3) ≤ 2n(n - 3)`，且对一切 `r ≥ 3`（`s = max 4 r`）：
       `s(s - 3) · #{F ∈ facets4D P : k_F ≥ r} ≤ 2n(n - 3)` 且 `r² · #{F ∈ facets4D P : k_F ≥ r} ≤ 8n(n - 3)`！ -/
theorem unconditional_convexHull_4d_rich_facets (S : Finset (Fin 4 → ℝ)) (hS : S.Nonempty)
    (hfullS : ∀ c : Space4, (∀ p ∈ S, ∀ q ∈ S, ⟪c, toSpace4 p - toSpace4 q⟫ = 0) → c = 0) :
    let V := exposedVertices4D S
    let n := V.card
    5 ≤ n ∧
    (∀ c : Space4, ∃ v ∈ V, ∀ q ∈ S, ⟪toSpace4 v, c⟫ ≤ ⟪toSpace4 q, c⟫) ∧
    ∃ (P : Fin n → Fin 4 → ℝ),
      (univ.image P = V) ∧
      Function.Injective P ∧
      orthDiffSubspace P univ = ⊥ ∧
      (∀ F ∈ facets4D P, 4 ≤ F.card) ∧
      ((n : ℝ) - ((exposedPairs (homogeneous4 ∘ P)).card : ℝ) +
        ((ridges4D P).card : ℝ) - ((facets4D P).card : ℝ) = 0) ∧
      ((∑ F ∈ facets4D P, ((ridges4D P).filter (· ⊆ F)).card) = 2 * (ridges4D P).card) ∧
      (∀ F ∈ facets4D P,
        (F.card : ℝ) - ((F.powersetCard 2 ∩ exposedPairs (homogeneous4 ∘ P)).card : ℝ) +
          (((ridges4D P).filter (· ⊆ F)).card : ℝ) = 2) ∧
      ((∑ F ∈ facets4D P, (F.card : ℝ) * ((F.card : ℝ) - 3)) ≤ 2 * (n : ℝ) * ((n : ℝ) - 3)) ∧
      (∀ r : ℕ, 3 ≤ r →
        let s := max 4 r
        ((s : ℝ) * ((s : ℝ) - 3)) * (((facets4D P).filter (fun F => r ≤ F.card)).card : ℝ) ≤
          2 * (n : ℝ) * ((n : ℝ) - 3) ∧
        (r : ℝ) ^ 2 * (((facets4D P).filter (fun F => r ≤ F.card)).card : ℝ) ≤
          8 * (n : ℝ) * ((n : ℝ) - 3)) := by
  dsimp only
  let V := exposedVertices4D S
  let ev : Fin V.card ≃ ↥V := (Fintype.equivFinOfCardEq (by simp)).symm
  let P (i : Fin V.card) : Fin 4 → ℝ := (ev i).1
  have hP_inj : Function.Injective P := fun i j h => ev.injective (Subtype.ext h)
  have hP_img : (univ : Finset (Fin V.card)).image P = V := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (ev i).2, fun hx => ⟨ev.symm ⟨x, hx⟩, by simp [P]⟩⟩
  have hfullP : orthDiffSubspace P univ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    have hc_orth := (mem_orthDiffSubspace P univ c).mp hc
    obtain ⟨vMin, hvMinV, hMin⟩ := exists_exposedVertex_argmin S hS c
    obtain ⟨vMax, hvMaxV, hMax⟩ := exists_exposedVertex_argmin S hS (-c)
    let iMin : Fin V.card := ev.symm ⟨vMin, hvMinV⟩
    let iMax : Fin V.card := ev.symm ⟨vMax, hvMaxV⟩
    have hPiMin : P iMin = vMin := by simp [P, iMin]
    have hPiMax : P iMax = vMax := by simp [P, iMax]
    have heq_minmax : ⟪toSpace4 vMax, c⟫ = ⟪toSpace4 vMin, c⟫ := by
      have h0 := hc_orth iMax (mem_univ _) iMin (mem_univ _)
      rw [hPiMax, hPiMin, real_inner_comm, inner_sub_left] at h0
      linarith
    apply hfullS c
    intro p hp q hq
    have hp_lo := hMin p hp
    have hp_hi := hMax p hp
    have hq_lo := hMin q hq
    have hq_hi := hMax q hq
    simp only [inner_neg_right] at hp_hi hq_hi
    rw [real_inner_comm, inner_sub_left]
    linarith
  have pointSepP : ∀ i j : Fin V.card, i ≠ j → ∃ w : LiftSpace,
      ⟪homogeneous4 (P i), w⟫ = 0 ∧ 0 < ⟪homogeneous4 (P j), w⟫ ∧
      ∀ k : Fin V.card, 0 ≤ ⟪homogeneous4 (P k), w⟫ := by
    intro i j hij
    have hiV : P i ∈ V := (ev i).2
    have hjS : P j ∈ S := (mem_filter.mp (ev j).2).1
    obtain ⟨_, ci, hci⟩ := mem_filter.mp hiV
    refine ⟨affineLift4 ci (-⟪toSpace4 (P i), ci⟫), ?_, ?_, fun k => ?_⟩
    · rw [homogeneous4_inner_affineLift4]; ring
    · rw [homogeneous4_inner_affineLift4]
      have hlt := hci (P j) hjS (fun heq => hij (hP_inj heq.symm))
      linarith
    · rw [homogeneous4_inner_affineLift4]
      by_cases hki : k = i
      · subst hki; linarith
      · have hkS : P k ∈ S := (mem_filter.mp (ev k).2).1
        have hlt := hci (P k) hkS (fun heq => hki (hP_inj heq))
        linarith
  obtain ⟨hn5, hh4, heu4, hridge, heuF, hsum, hrich⟩ :=
    unconditional_rich_facets_of_4d_vertices P hfullP pointSepP
  exact ⟨hn5, fun c => exists_exposedVertex_argmin S hS c,
    ⟨P, hP_img, hP_inj, hfullP, hh4, heu4, hridge, heuF, hsum, hrich⟩⟩

end
end EpsNets3D
