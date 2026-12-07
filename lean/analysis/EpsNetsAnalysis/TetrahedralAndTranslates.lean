/-
  命题 5.1（普适 `r = 2` 上界、一般位置四面体外接球完全分解与二次项对消有理微扰）
  及定理 1.3(1)（任意 `t ≥ 1` 分离平移无限点集族达成 `τ·ε ≥ 54/25`）形式化模块：
  `EpsNetsAnalysis.TetrahedralAndTranslates`

  核心成果：
  1. `universal_r2_ball_bound`（命题 5.1(1)）：对 `ℝ³` 中任意基数 `N ≥ 2` 的有限点集 `P`，
     删去任一点即得大小 `N - 1` 的强 `(2/N)`-网，满足 `(2/N)·|N| = 2 - 2/N < 2`；
  2. `infinite_translates_54_25_lower_bound`（定理 1.3(1) 任意大点数平移族）：
     对任意整数 `t ≥ 1`，将 25 点圣杯配置 `P_{25,6} ⊂ ℤ³` 沿 X 轴以步长 `3×10^7` 平移 `t` 份，
     所得基数 `25t` 的整数点集 `P_t` 在尺度 `ε = 6/(25t)` 下强制一切强 `ε`-网满足 `|N| ≥ 9t` 与 `ε|N| ≥ 54/25`；
  3. `quadratic_absorbing_ball_perturbation_identity`、`general_position_ball_tetrahedral_decomposition`
     与 `rational_tetrahedral_ball_perturbation`（命题 5.1(2)）：
     证明三维一般位置点集（无 4 点共面、无 5 点共球，`|P| ≥ 4`）上有界开球迹的四面体外接球完全充要分解
     （含平面半空间分支的充分性），以及 `P ⊂ ℚ³`（特例 `ℤ³`）上通过求解非奇异 `4×4` 有理线性方程组与二次项精确抵消恒等式
     构造严格有理球心与有理半径平方见证球的一般定理。
-/
module

public import EpsNets3D
public import EpsNetsAnalysis.GeometricNets
public import EpsNetsAnalysis.EmptyBalls
public import EpsNetsAnalysis.Polytope4DEuler
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace EpsNets3D
noncomputable section
open Finset Submodule
open scoped RealInnerProductSpace BigOperators Classical

/-! ### 1. 命题 5.1(1)：普适 `r = 2` 强网天花板 `< 2` -/

/-- **命题 5.1(1)（普适 `r = 2` 天花板）**：
    对 `ℝ³` 中任意大小 `N ≥ 2` 的有限点集 `P`，删去任一点后的 `(N - 1)`-元子集 `N ⊆ P`
    构成三维开球族在阈值 `ε = 2/N` 下的强 `ε`-网，且归一化代价精确等于 `2 - 2/N < 2`。 -/
theorem universal_r2_ball_bound (P : Finset Pt3) (hP : 2 ≤ P.card) :
    ∃ N : Finset Pt3,
      StrongNetAtLeast ContinuousBall3.contains (2 / (P.card : ℝ)) P N ∧
      N.card = P.card - 1 ∧
      (2 / (P.card : ℝ)) * (N.card : ℝ) = 2 - 2 / (P.card : ℝ) ∧
      (2 / (P.card : ℝ)) * (N.card : ℝ) < 2 := by
  have hP_pos : 0 < P.card := by omega
  have hP_real_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hP_pos
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hP_pos
  let N := P.erase p0
  have hN_sub : N ⊆ P := Finset.erase_subset p0 P
  have hN_card : N.card = P.card - 1 := Finset.card_erase_of_mem hp0
  have h_net : StrongNetAtLeast ContinuousBall3.contains (2 / (P.card : ℝ)) P N := by
    refine ⟨hN_sub, fun B hB => ?_⟩
    have h_mul : (2 / (P.card : ℝ)) * (P.card : ℝ) = 2 := div_mul_cancel₀ 2 hP_real_pos.ne'
    rw [h_mul] at hB
    have h_card2 : 2 ≤ (P.filter B.contains).card := by exact_mod_cast hB
    have h_er_pos : 0 < ((P.filter B.contains).erase p0).card := by
      by_cases h_in : p0 ∈ P.filter B.contains
      · rw [Finset.card_erase_of_mem h_in]; omega
      · rw [Finset.erase_eq_self.mpr h_in]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp h_er_pos
    have hz_ne : z ≠ p0 := (Finset.mem_erase.mp hz).1
    have hz_filt : z ∈ P.filter B.contains := (Finset.mem_erase.mp hz).2
    exact ⟨z, Finset.mem_erase.mpr ⟨hz_ne, (Finset.mem_filter.mp hz_filt).1⟩,
      (Finset.mem_filter.mp hz_filt).2⟩
  have hN_real : (N.card : ℝ) = (P.card : ℝ) - 1 := by
    rw [hN_card, Nat.cast_sub (by omega), Nat.cast_one]
  have h_prod_eq : (2 / (P.card : ℝ)) * (N.card : ℝ) = 2 - 2 / (P.card : ℝ) := by
    rw [hN_real]
    field_simp [hP_real_pos.ne']
  have h_lt2 : (2 / (P.card : ℝ)) * (N.card : ℝ) < 2 := by
    rw [h_prod_eq]
    have : 0 < 2 / (P.card : ℝ) := div_pos (by norm_num) hP_real_pos
    linarith
  exact ⟨N, h_net, hN_card, h_prod_eq, h_lt2⟩

/-! ### 2. 定理 1.3(1)：任意多份分离平移 `P^{(t)}` 实现 `τ·ε ≥ 54/25 = 2.16` -/

private theorem zCast_nat_real_eq (n : ℕ) : (zCast (n : Int) : ℝ) = (n : ℝ) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, zCast_zero]
  | succ k ih =>
    have h_step : (zCast (((k + 1 : ℕ) : Int)) : ℝ) = zCast (k : Int) + 1 := by
      unfold zCast; grind
    rw [h_step, ih]
    push_cast
    ring

private theorem zCast_real_eq (a : Int) : (zCast a : ℝ) = (a : ℝ) := by
  rcases a with n | n
  · exact zCast_nat_real_eq n
  · have h_sum0 : (zCast (Int.negSucc n) : ℝ) + zCast (((n + 1 : ℕ) : Int)) = 0 := by
      have : Int.negSucc n + ((n + 1 : ℕ) : Int) = 0 := by omega
      have h_add : (zCast (Int.negSucc n + ((n + 1 : ℕ) : Int)) : ℝ) =
          zCast (Int.negSucc n) + zCast (((n + 1 : ℕ) : Int)) := by
        unfold zCast; grind
      rw [this, zCast_zero] at h_add
      exact h_add.symm
    rw [zCast_nat_real_eq (n + 1)] at h_sum0
    have h_cast0 : ((Int.negSucc n : Int) : ℝ) + ((n + 1 : ℕ) : ℝ) = 0 := by
      push_cast; ring
    linarith

private theorem countIn_append_aux (S : Nat → Bool) (l1 l2 : List Nat) :
    countIn S (l1 ++ l2) = countIn S l1 + countIn S l2 := by
  induction l1 with
  | nil => simp [countIn]
  | cons a as ih =>
    simp only [List.cons_append, countIn, ih]
    omega

private theorem countIn_range_eq_card_filter (P : Nat → Prop) [DecidablePred P] (k : ℕ) :
    countIn (fun u => decide (P u)) (List.range k) = ((Finset.range k).filter P).card := by
  induction k with
  | zero => simp [countIn]
  | succ m ih =>
    rw [List.range_succ, countIn_append_aux, ih]
    simp only [countIn, Finset.range_add_one, Finset.filter_insert]
    have hnot : m ∉ (Finset.range m).filter P := fun h =>
      (Finset.mem_range.mp (Finset.mem_filter.mp h).1).false
    by_cases hPm : P m
    · simp [hPm, Finset.card_insert_of_notMem hnot]
    · simp [hPm]

private theorem strictlyIncreasing_head_lt :
    ∀ (a b : Nat) (rest : List Nat),
      isStrictlyIncreasing (a :: b :: rest) = true →
      ∀ x ∈ b :: rest, a < x
  | a, b, [], h => by
      simp only [isStrictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq] at h
      intro x hx
      rcases List.mem_singleton.mp hx with rfl
      exact h.1
  | a, b, c :: rs, h => by
      have hsplit : decide (a < b) = true ∧ isStrictlyIncreasing (b :: c :: rs) = true := by
        change (decide (a < b) && isStrictlyIncreasing (b :: c :: rs)) = true at h
        simpa only [Bool.and_eq_true] using h
      have hab : a < b := of_decide_eq_true hsplit.1
      have hrest : isStrictlyIncreasing (b :: c :: rs) = true := hsplit.2
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h_in
      · exact hab
      · exact Nat.lt_trans hab (strictlyIncreasing_head_lt b c rs hrest x h_in)

private theorem strictlyIncreasing_nodup :
    ∀ l : List Nat, isStrictlyIncreasing l = true → l.Nodup
  | [], _ => by simp
  | [_], _ => List.nodup_singleton _
  | a :: b :: rs, h => by
      have hsplit : decide (a < b) = true ∧ isStrictlyIncreasing (b :: rs) = true := by
        change (decide (a < b) && isStrictlyIncreasing (b :: rs)) = true at h
        simpa only [Bool.and_eq_true] using h
      have htail : isStrictlyIncreasing (b :: rs) = true := hsplit.2
      refine List.nodup_cons.mpr ⟨fun ha_in => ?_, strictlyIncreasing_nodup (b :: rs) htail⟩
      exact Nat.lt_irrefl a (strictlyIncreasing_head_lt a b rs h a ha_in)

private theorem n25r6_pts_nodup_and_len : n25r6_pts.length = 25 ∧ n25r6_pts.Nodup := by
  decide

/-- **定理 1.3(1)（无限分离平移点集族实现 `τ·ε ≥ 54/25 = 2.16`）**：
    对任意正整数 `t ≥ 1`，存在基数恰为 `25 * t` 的三维整数格点集 `P_t ⊂ ℤ³ ⊂ ℝ³`，
    使得在尺度 `ε = 6 / (25 * t)` 下，任何满足 `StrongNetAtLeast ContinuousBall3.contains ε P_t N` 的强网 `N ⊆ P_t`
    必然满足 `9 * t ≤ N.card` 与 `54 / 25 ≤ ε * N.card`！ -/
theorem infinite_translates_54_25_lower_bound (t : ℕ) (ht : 1 ≤ t) :
    ∃ P_t : Finset Pt3,
      P_t.card = 25 * t ∧
      (∀ p ∈ P_t, ∃ z : IntPt3, p = ((z.1 : ℝ), (z.2.1 : ℝ), (z.2.2 : ℝ))) ∧
      ∀ N : Finset Pt3,
        StrongNetAtLeast ContinuousBall3.contains (6 / (25 * (t : ℝ))) P_t N →
        9 * t ≤ N.card ∧
        (54 / 25 : ℝ) ≤ (6 / (25 * (t : ℝ))) * (N.card : ℝ) := by
  obtain ⟨hlen25, hnodup25⟩ := n25r6_pts_nodup_and_len
  have h_cert := n25r6_pts_and_balls_confined_10M
  simp only [Bool.and_eq_true] at h_cert
  obtain ⟨⟨h_pts_ok, h_bst_ok⟩, h_tree_ok⟩ := h_cert
  have h_pt_slab (i : Fin 25) :
      -10000000 < (getPt3D n25r6_pts i.1).1 ∧ (getPt3D n25r6_pts i.1).1 < 10000000 := by
    have hi_len : i.1 < n25r6_pts.length := by rw [hlen25]; exact i.2
    cases h_gi : n25r6_pts[i.1]? with
    | none => rw [List.getElem?_eq_getElem hi_len] at h_gi; cases h_gi
    | some pi =>
      have h_mem : pi ∈ n25r6_pts := List.mem_of_getElem? h_gi
      have h_dec := List.all_eq_true.mp h_pts_ok pi h_mem
      have h_get3 : getPt3D n25r6_pts i.1 = pi := by simp [getPt3D, h_gi]
      rw [h_get3]
      exact of_decide_eq_true h_dec
  let shiftInt (ji : Fin t × Fin 25) : IntPt3 :=
    let p := getPt3D n25r6_pts ji.2.1
    (p.1 + 30000000 * (ji.1.1 : Int), p.2.1, p.2.2)
  let P_fn (ji : Fin t × Fin 25) : Pt3 :=
    let z := shiftInt ji
    ((z.1 : ℝ), (z.2.1 : ℝ), (z.2.2 : ℝ))
  have hP_inj : Function.Injective P_fn := by
    intro ⟨j1, i1⟩ ⟨j2, i2⟩ heq
    have hx_real : (((shiftInt (j1, i1)).1 : Int) : ℝ) = (((shiftInt (j2, i2)).1 : Int) : ℝ) :=
      congrArg Prod.fst heq
    have hy_real : (((shiftInt (j1, i1)).2.1 : Int) : ℝ) = (((shiftInt (j2, i2)).2.1 : Int) : ℝ) :=
      congrArg (fun q => q.2.1) heq
    have hz_real : (((shiftInt (j1, i1)).2.2 : Int) : ℝ) = (((shiftInt (j2, i2)).2.2 : Int) : ℝ) :=
      congrArg (fun q => q.2.2) heq
    have hx_int : (shiftInt (j1, i1)).1 = (shiftInt (j2, i2)).1 := by exact_mod_cast hx_real
    have hy_int : (shiftInt (j1, i1)).2.1 = (shiftInt (j2, i2)).2.1 := by exact_mod_cast hy_real
    have hz_int : (shiftInt (j1, i1)).2.2 = (shiftInt (j2, i2)).2.2 := by exact_mod_cast hz_real
    dsimp [shiftInt] at hx_int hy_int hz_int
    have hs1 := h_pt_slab i1
    have hs2 := h_pt_slab i2
    have hj_eq : j1 = j2 := Fin.ext (by omega)
    subst hj_eq
    have hpt_eq : getPt3D n25r6_pts i1.1 = getPt3D n25r6_pts i2.1 :=
      Prod.ext (by omega) (Prod.ext hy_int hz_int)
    have hi1_len : i1.1 < n25r6_pts.length := by rw [hlen25]; exact i1.2
    have hi2_len : i2.1 < n25r6_pts.length := by rw [hlen25]; exact i2.2
    have hg1 : getPt3D n25r6_pts i1.1 = n25r6_pts[i1.1]'hi1_len := by
      simp [getPt3D, List.getElem?_eq_getElem hi1_len]
    have hg2 : getPt3D n25r6_pts i2.1 = n25r6_pts[i2.1]'hi2_len := by
      simp [getPt3D, List.getElem?_eq_getElem hi2_len]
    rw [hg1, hg2] at hpt_eq
    have hi_val : i1.1 = i2.1 := (List.Nodup.getElem_inj_iff hnodup25).mp hpt_eq
    exact Prod.ext rfl (Fin.ext hi_val)
  let P_t : Finset Pt3 := (univ : Finset (Fin t × Fin 25)).image P_fn
  have hPt_card : P_t.card = 25 * t := by
    rw [Finset.card_image_of_injective _ hP_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    ring
  refine ⟨P_t, hPt_card, ?_, ?_⟩
  · intro p hp
    obtain ⟨ji, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨shiftInt ji, rfl⟩
  · intro N hN
    -- 证明每个平移块 j ∈ Fin t 中至少有 9 个点落入强网 N
    have h_per_block (j : Fin t) :
        9 ≤ ((univ : Finset (Fin 25)).filter (fun i => P_fn (j, i) ∈ N)).card := by
      by_contra! h_lt9
      have h_le8 : ((univ : Finset (Fin 25)).filter (fun i => P_fn (j, i) ∈ N)).card ≤ 8 := by omega
      let predJ (u : Nat) : Prop := ∃ hu : u < 25, P_fn (j, ⟨u, hu⟩) ∈ N
      let S_bool (u : Nat) : Bool := decide (predJ u)
      have h_range_eq : ((Finset.range 25).filter predJ).card =
          ((univ : Finset (Fin 25)).filter (fun i => P_fn (j, i) ∈ N)).card := by
        refine Finset.card_bij (fun u hu => ⟨u, Finset.mem_range.mp (Finset.mem_filter.mp hu).1⟩)
          ?_ ?_ ?_
        · intro u hu
          obtain ⟨_, hpred⟩ := Finset.mem_filter.mp hu
          obtain ⟨hu25, hmem⟩ := hpred
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
        · intro u1 _ u2 _ heq
          exact congrArg Fin.val heq
        · intro i hi
          have hmem := (Finset.mem_filter.mp hi).2
          exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, ⟨i.2, hmem⟩⟩, Fin.ext rfl⟩
      have hS_cnt : countIn S_bool (List.range n25r6_pts.length) ≤ 8 := by
        rw [hlen25]
        dsimp [S_bool]
        rw [countIn_range_eq_card_filter predJ 25, h_range_eq]
        exact h_le8
      obtain ⟨tr, b, h_valid, h_miss⟩ :=
        checkHittingTree_sound n25r6_traceBST
          (fun tr b => isValidHeavyBall n25r6_pts 6 tr b && scaledBallConfinedX b 10000000)
          n25r6_bnbTree [] (List.range n25r6_pts.length) 8
          S_bool h_bst_ok h_tree_ok (fun _ hw => by cases hw) hS_cnt
      simp only [Bool.and_eq_true] at h_valid
      obtain ⟨h_heavy, h_conf⟩ := h_valid
      simp only [isValidHeavyBall, Bool.and_eq_true, decide_eq_true_eq] at h_heavy
      obtain ⟨⟨⟨hr_len, h_inc⟩, h_tr_all⟩, h_only⟩ := h_heavy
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
          let B0 : ContinuousBall3 ℝ := scaledToContinuousBall (F := ℝ) b h_dm.1 h_dm.2
          let shiftX : ℝ := 30000000 * (j.1 : ℝ)
          let Bj : ContinuousBall3 ℝ :=
            { cx := B0.cx + shiftX
              cy := B0.cy
              cz := B0.cz
              rSq := B0.rSq
              rSq_pos := B0.rSq_pos }
          -- 1. 证明 (idx0 :: rest) 的全部 ≥ 6 个平移点都落在 P_t.filter Bj.contains 中
          have h_tr_in (idx : Nat) (h_idx : idx ∈ idx0 :: rest) :
              ∃ h25 : idx < 25, P_fn (j, ⟨idx, h25⟩) ∈ P_t.filter Bj.contains := by
            have h_i_ok := List.all_eq_true.mp h_tr_all idx h_idx
            cases h_geti : n25r6_pts[idx]? with
            | none => rw [h_geti] at h_i_ok; cases h_i_ok
            | some pi =>
              rw [h_geti] at h_i_ok
              have h_lt_len : idx < n25r6_pts.length := (List.getElem?_eq_some_iff.mp h_geti).1
              have h25 : idx < 25 := by rw [← hlen25]; exact h_lt_len
              have h_get3 : getPt3D n25r6_pts idx = pi := by simp [getPt3D, h_geti]
              have hB0_in : B0.containsInt pi :=
                (scaledToContinuousBall_iff (F := ℝ) b h_dm.1 h_dm.2 pi).mpr h_i_ok
              dsimp only [ContinuousBall3.containsInt] at hB0_in
              rw [zCast_real_eq, zCast_real_eq, zCast_real_eq] at hB0_in
              have hBj_in : Bj.contains (P_fn (j, ⟨idx, h25⟩)) := by
                dsimp only [Bj, P_fn, shiftInt, shiftX, ContinuousBall3.contains] at hB0_in ⊢
                rw [h_get3]
                push_cast
                linarith
              refine ⟨h25, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(j, ⟨idx, h25⟩), Finset.mem_univ _, rfl⟩, hBj_in⟩⟩
          have h_nodup_tr : (idx0 :: rest).Nodup := strictlyIncreasing_nodup (idx0 :: rest) h_inc
          let mapTr (u : Nat) : Pt3 :=
            if hu : u < 25 then P_fn (j, ⟨u, hu⟩) else (0, 0, 0)
          have h_sub_filt : (idx0 :: rest).toFinset.image mapTr ⊆ P_t.filter Bj.contains := by
            intro q hq
            obtain ⟨u, hu_fin, rfl⟩ := Finset.mem_image.mp hq
            have hu_mem : u ∈ idx0 :: rest := List.mem_toFinset.mp hu_fin
            obtain ⟨hu25, h_in_filt⟩ := h_tr_in u hu_mem
            simpa [mapTr, hu25] using h_in_filt
          have h_injOn_tr : Set.InjOn mapTr ((idx0 :: rest).toFinset : Set Nat) := by
            intro u1 hu1 u2 hu2 heq
            obtain ⟨h1, _⟩ := h_tr_in u1 (List.mem_toFinset.mp hu1)
            obtain ⟨h2, _⟩ := h_tr_in u2 (List.mem_toFinset.mp hu2)
            simp only [mapTr, h1, h2, ↓reduceDIte] at heq
            exact congrArg (fun x => x.2.1) (hP_inj heq)
          have h_card_ge6 : 6 ≤ (P_t.filter Bj.contains).card := by
            calc 6 ≤ (idx0 :: rest).length := hr_len
              _ = (idx0 :: rest).toFinset.card := (List.toFinset_card_of_nodup h_nodup_tr).symm
              _ = ((idx0 :: rest).toFinset.image mapTr).card := (Finset.card_image_of_injOn h_injOn_tr).symm
              _ ≤ (P_t.filter Bj.contains).card := Finset.card_le_card h_sub_filt
          -- 2. 由强网条件取出命中点 z ∈ N ∩ Bj，并由板条隔离推出它必落在第 j 块且属于 idx0 :: rest
          have ht_pos : (0 : ℝ) < 25 * (t : ℝ) := by
            have : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
            linarith
          have h_eps_card : (6 / (25 * (t : ℝ))) * (P_t.card : ℝ) ≤ ((P_t.filter Bj.contains).card : ℝ) := by
            rw [hPt_card]
            push_cast
            rw [div_mul_cancel₀ 6 ht_pos.ne']
            exact_mod_cast h_card_ge6
          obtain ⟨z, hzN, hzBj⟩ := hN.2 Bj h_eps_card
          obtain ⟨⟨j', i'⟩, _, rfl⟩ := Finset.mem_image.mp (hN.1 hzN)
          have hB0_unshift : B0.contains ((P_fn (j', i')).1 - shiftX, (P_fn (j', i')).2.1, (P_fn (j', i')).2.2) := by
            dsimp only [Bj, ContinuousBall3.contains] at hzBj ⊢
            linarith
          have h_slab_z :=
            scaledToContinuousBall_confinedX (F := ℝ) b 10000000 h_dm.1 h_dm.2 h_conf _ hB0_unshift
          rw [zCast_real_eq] at h_slab_z
          have h_x_bounds :
              (-10000000 : ℝ) < ((getPt3D n25r6_pts i'.1).1 : ℝ) + 30000000 * ((j'.1 : ℝ) - (j.1 : ℝ)) ∧
              ((getPt3D n25r6_pts i'.1).1 : ℝ) + 30000000 * ((j'.1 : ℝ) - (j.1 : ℝ)) < 10000000 := by
            dsimp only [P_fn, shiftInt, shiftX] at h_slab_z
            push_cast at h_slab_z
            exact ⟨by linarith [h_slab_z.1], by linarith [h_slab_z.2]⟩
          have h_x_int :
              -10000000 < (getPt3D n25r6_pts i'.1).1 + 30000000 * ((j'.1 : Int) - (j.1 : Int)) ∧
              (getPt3D n25r6_pts i'.1).1 + 30000000 * ((j'.1 : Int) - (j.1 : Int)) < 10000000 := by
            constructor
            · exact_mod_cast h_x_bounds.1
            · exact_mod_cast h_x_bounds.2
          have hs_i' := h_pt_slab i'
          have hj'_eq : j' = j := Fin.ext (by omega)
          subst hj'_eq
          have hB0_int : B0.containsInt (getPt3D n25r6_pts i'.1) := by
            dsimp only [ContinuousBall3.containsInt]
            rw [zCast_real_eq, zCast_real_eq, zCast_real_eq]
            dsimp only [P_fn, shiftInt, shiftX, ContinuousBall3.contains] at hB0_unshift ⊢
            push_cast at hB0_unshift
            convert hB0_unshift using 2; ring
          have hi'_len : i'.1 < n25r6_pts.length := by rw [hlen25]; exact i'.2
          have h_sc_in : scaledBallContainsPt b (getPt3D n25r6_pts i'.1) = true :=
            (scaledToContinuousBall_iff (F := ℝ) b h_dm.1 h_dm.2 _).mp hB0_int
          have h_only_i' := List.all_eq_true.mp h_only i'.1 (List.mem_range.mpr hi'_len)
          cases h_gi' : n25r6_pts[i'.1]? with
          | none => rw [List.getElem?_eq_getElem hi'_len] at h_gi'; cases h_gi'
          | some pi' =>
            rw [h_gi'] at h_only_i'
            have h_get3' : getPt3D n25r6_pts i'.1 = pi' := by simp [getPt3D, h_gi']
            rw [h_get3'] at h_sc_in
            simp only [h_sc_in, Bool.not_true, Bool.false_or] at h_only_i'
            have hi'_in_tr : i'.1 ∈ idx0 :: rest := List.contains_iff_mem.mp h_only_i'
            have hS_false : S_bool i'.1 = false := h_miss i'.1 hi'_in_tr
            have hS_true : S_bool i'.1 = true := by
              dsimp [S_bool, predJ]
              exact decide_eq_true ⟨i'.2, hzN⟩
            rw [hS_false] at hS_true
            cases hS_true
    -- 3. 按平移块 j ∈ Fin t 求和即得 9 * t ≤ N.card
    let M := (univ : Finset (Fin t × Fin 25)).filter (fun ji => P_fn ji ∈ N)
    have hM_le_N : M.card ≤ N.card := by
      rw [← Finset.card_image_of_injective M hP_inj]
      refine Finset.card_le_card fun p hp => ?_
      obtain ⟨ji, hji, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hji).2
    have hM_sum : M.card = ∑ j ∈ (univ : Finset (Fin t)),
        ((univ : Finset (Fin 25)).filter (fun i => P_fn (j, i) ∈ N)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
        (t := (univ : Finset (Fin t))) (fun ji _ => Finset.mem_univ ji.1)]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.card_bij (fun ji _ => ji.2) ?_ ?_ ?_
      · intro ji hji
        obtain ⟨hM, hfst⟩ := Finset.mem_filter.mp hji
        have hmem := (Finset.mem_filter.mp hM).2
        rcases ji with ⟨j0, i0⟩
        dsimp at hfst; subst hfst
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hmem⟩
      · intro ji1 h1 ji2 h2 heq
        have hf1 : ji1.1 = j := (Finset.mem_filter.mp h1).2
        have hf2 : ji2.1 = j := (Finset.mem_filter.mp h2).2
        exact Prod.ext (hf1.trans hf2.symm) heq
      · intro i hi
        have hmem := (Finset.mem_filter.mp hi).2
        exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩, rfl⟩
    have h9t_le_M : 9 * t ≤ M.card := by
      rw [hM_sum]
      calc 9 * t = ∑ _j ∈ (univ : Finset (Fin t)), 9 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ (univ : Finset (Fin t)),
              ((univ : Finset (Fin 25)).filter (fun i => P_fn (j, i) ∈ N)).card :=
            Finset.sum_le_sum fun j _ => h_per_block j
    have h9t_le_N : 9 * t ≤ N.card := h9t_le_M.trans hM_le_N
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have h_prod : (54 / 25 : ℝ) ≤ (6 / (25 * (t : ℝ))) * (N.card : ℝ) := by
      have h_cast : (9 : ℝ) * (t : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast h9t_le_N
      have h_eq : (54 / 25 : ℝ) = (6 / (25 * (t : ℝ))) * ((9 : ℝ) * (t : ℝ)) := by
        field_simp [ht_pos.ne']; ring
      rw [h_eq]
      exact mul_le_mul_of_nonneg_left h_cast (by positivity)
    exact ⟨h9t_le_N, h_prod⟩

/-! ### 3. 命题 5.1(2)：一般位置三维点集的四面体外接球完全分解与二次项对消有理微扰 -/

/-- 按下标模式匹配的四维实向量构造（`0..3` 分量定义相等 `rfl`）。 -/
def vec4Pt (a0 a1 a2 a3 : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3

/-- 三维点 `p = (x, y, z)` 的四维齐次仿射嵌入 `(x, y, z, 1) ∈ Space4`。 -/
def homPt3 (p : Pt3) : Space4 :=
  WithLp.toLp 2 (vec4Pt p.1 p.2.1 p.2.2 1)

private theorem inner_homPt3_eq (p : Pt3) (w : Space4) :
    ⟪homPt3 p, w⟫ = p.1 * w 0 + p.2.1 * w 1 + p.2.2 * w 2 + w 3 := by
  simp [homPt3, vec4Pt, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

/-- 无 4 点共面条件：`P` 的任何 4 元子集均不落入同一张三维仿射平面。 -/
def NoFourCoplanar (P : Finset Pt3) : Prop :=
  ∀ Q ⊆ P, Q.card = 4 → ∀ w : Space4, (∀ q ∈ Q, ⟪homPt3 q, w⟫ = 0) → w = 0

/-- 无 5 点共球条件：`P` 的任何 5 元子集均不落入同一颗有界球面上。 -/
def NoFiveCospherical (P : Finset Pt3) : Prop :=
  ∀ S ⊆ P, S.card = 5 → ¬ ∃ B : ContinuousBall3 ℝ, ∀ p ∈ S, ballPower B p = 0

/-- 三维有限点集的一般位置谓词（无 4 点共面且无 5 点共球）。 -/
def InGeneralPosition3D (P : Finset Pt3) : Prop :=
  NoFourCoplanar P ∧ NoFiveCospherical P

/-- 二次项对消球微扰：球心 `c'(η) = c + η δc`，半径平方 `R'²(η) = R² + η δρ + η² ‖δc‖²`。 -/
def perturbedBall3 (B : ContinuousBall3 ℝ) (dc : Pt3) (drho η : ℝ)
    (hr : 0 < B.rSq + η * drho + η ^ 2 * (dc.1 ^ 2 + dc.2.1 ^ 2 + dc.2.2 ^ 2)) :
    ContinuousBall3 ℝ :=
  { cx := B.cx + η * dc.1
    cy := B.cy + η * dc.2.1
    cz := B.cz + η * dc.2.2
    rSq := B.rSq + η * drho + η ^ 2 * (dc.1 ^ 2 + dc.2.1 ^ 2 + dc.2.2 ^ 2)
    rSq_pos := hr }

/-- **命题 5.1(2) 二次项精确抵消恒等式**：
    微扰中的 `η² ‖δc‖²` 精确吸收球心平移产生的二次项，使 `ballPower` 关于 `η` 严格仿射线性！ -/
theorem quadratic_absorbing_ball_perturbation_identity
    (B : ContinuousBall3 ℝ) (dc : Pt3) (drho η : ℝ)
    (hr : 0 < B.rSq + η * drho + η ^ 2 * (dc.1 ^ 2 + dc.2.1 ^ 2 + dc.2.2 ^ 2)) (p : Pt3) :
    ballPower (perturbedBall3 B dc drho η hr) p =
      ballPower B p -
        η * (2 * (dc.1 * (p.1 - B.cx) + dc.2.1 * (p.2.1 - B.cy) + dc.2.2 * (p.2.2 - B.cz)) + drho) := by
  dsimp [perturbedBall3, ballPower]
  ring

private theorem ball_contains_iff_ballPower_neg (B : ContinuousBall3 ℝ) (p : Pt3) :
    B.contains p ↔ ballPower B p < 0 := by
  dsimp [ContinuousBall3.contains, ballPower]
  constructor <;> intro h <;> nlinarith

/-- 四点求值线性映射：`w ↦ (⟪homPt3 (q i), w⟫)_{i ∈ Fin 4}`。 -/
private def eval4Linear (q : Fin 4 → Pt3) : Space4 →ₗ[ℝ] Space4 where
  toFun w := WithLp.toLp 2 (fun i => ⟪homPt3 (q i), w⟫)
  map_add' x y := by
    ext i; simp [inner_add_right]
  map_smul' r x := by
    ext i; simp [real_inner_smul_right]

private theorem eval4Linear_surjective_of_noFourCoplanar {P : Finset Pt3}
    (hnfc : NoFourCoplanar P) {Q : Finset Pt3} (hQP : Q ⊆ P) (hQ4 : Q.card = 4)
    (q : Fin 4 ≃ ↥Q) :
    Function.Surjective (eval4Linear (fun i => (q i).1)) := by
  let L := eval4Linear (fun i => (q i).1)
  have h_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    refine hnfc Q hQP hQ4 w fun p hp => ?_
    let idx : Fin 4 := q.symm ⟨p, hp⟩
    have hidx : (q idx).1 = p := by simp [idx]
    have h0 := congrFun (congrArg WithLp.ofLp hw) idx
    simpa [L, eval4Linear, hidx] using h0
  let eBasis (j : Fin 4) : Space4 := WithLp.toLp 2 (fun i => if i = j then (1 : ℝ) else 0)
  have h_li : LinearIndependent ℝ (fun j => L (eBasis j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmap : L (∑ j : Fin 4, c j • eBasis j) = 0 := by
      simpa [map_sum, map_smul] using hc
    have hzero : ∑ j : Fin 4, c j • eBasis j = 0 := h_inj (by simpa using hmap)
    intro i
    have hi := congrFun (congrArg WithLp.ofLp hzero) i
    simpa [eBasis] using hi
  have hrk_span : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => L (eBasis j))) = 4 := by
    simpa using finrank_span_eq_card h_li
  have hspan_top : Submodule.span ℝ (Set.range fun j => L (eBasis j)) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [hrk_span, finrank_top, finrank_euclideanSpace_fin]
  intro y
  have hy : y ∈ Submodule.span ℝ (Set.range fun j => L (eBasis j)) := by
    rw [hspan_top]; trivial
  have h_le : Submodule.span ℝ (Set.range fun j => L (eBasis j)) ≤ LinearMap.range L := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨eBasis j, rfl⟩
  exact h_le hy

/-- 对任意子集 `A ⊆ P`，记其四维齐次约束零空间为 `activeNullspace A`。 -/
private def activeNullspace (A : Finset Pt3) : Submodule ℝ Space4 where
  carrier := { v : Space4 | ∀ p ∈ A, ⟪homPt3 p, v⟫ = 0 }
  add_mem' {x y} hx hy p hp := by rw [inner_add_right, hx p hp, hy p hp, add_zero]
  zero_mem' p _ := inner_zero_right _
  smul_mem' r {x} hx p hp := by rw [real_inner_smul_right, hx p hp, mul_zero]

private theorem activeNullspace_eq_orthogonal (A : Finset Pt3) :
    activeNullspace A = (Submodule.span ℝ ((A.image homPt3 : Finset Space4) : Set Space4))ᗮ := by
  ext v
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hv x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact hv p hp
    | zero => simp
    | add x y _ _ h1 h2 => simp [inner_add_left, h1, h2]
    | smul r x _ h => simp [real_inner_smul_left, h]
  · intro hv p hp
    exact hv (homPt3 p) (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))

/-- 球测试松弛量 `‖p‖² + ⟪homPt3 p, w⟫` 及相对于目标子集 `E` 的带符号非负松弛量。 -/
private def ballSlack (w : Space4) (p : Pt3) : ℝ :=
  (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) + ⟪homPt3 p, w⟫

private def signedBallSlack (E : Finset Pt3) (w : Space4) (p : Pt3) : ℝ :=
  if p ∈ E then -ballSlack w p else ballSlack w p

private def activeBallPts (P : Finset Pt3) (w : Space4) : Finset Pt3 :=
  P.filter (fun p => ballSlack w p = 0)

/-- 沿活跃零空间枢轴降维引理：在保持 `∀ p ∈ P, 0 ≤ signedBallSlack E w p` 的前提下将零空间维数降至 `0`。 -/
private theorem pivot_ballSlack_to_vertex {P E : Finset Pt3}
    (h4 : 4 ≤ P.card) (hnfc : NoFourCoplanar P) :
    ∀ (d : ℕ) (w : Space4),
      Module.finrank ℝ (activeNullspace (activeBallPts P w)) ≤ d →
      (∀ p ∈ P, 0 ≤ signedBallSlack E w p) →
      ∃ w_star : Space4,
        activeNullspace (activeBallPts P w_star) = ⊥ ∧
        (∀ p ∈ P, 0 ≤ signedBallSlack E w_star p) := by
  have hP_null_bot : activeNullspace P = ⊥ := by
    obtain ⟨Q0, hQ0P, hQ0_4⟩ := Finset.exists_subset_card_eq h4
    rw [Submodule.eq_bot_iff]
    intro v hv
    exact hnfc Q0 hQ0P hQ0_4 v fun q hq => hv q (hQ0P hq)
  intro d
  induction d with
  | zero =>
    intro w hrk hnn
    have hbot : activeNullspace (activeBallPts P w) = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hrk)
    exact ⟨w, hbot, hnn⟩
  | succ d ih =>
    intro w hrk hnn
    by_cases hbot : activeNullspace (activeBallPts P w) = ⊥
    · exact ⟨w, hbot, hnn⟩
    · obtain ⟨v0, hv0_in, hv0_ne⟩ := (Submodule.ne_bot_iff _).mp hbot
      have hv0_not_P : v0 ∉ activeNullspace P := by
        rw [hP_null_bot]; exact hv0_ne
      have hex_ne : ∃ p1 ∈ P, ⟪homPt3 p1, v0⟫ ≠ 0 := by
        by_contra! hall
        exact hv0_not_P hall
      obtain ⟨p1, hp1_P, hp1_ne⟩ := hex_ne
      let dirSign (u : Space4) (p : Pt3) : ℝ :=
        if p ∈ E then -⟪homPt3 p, u⟫ else ⟪homPt3 p, u⟫
      -- 调整符号 v = ±v0，使 dirSign v p1 < 0
      have hex_v : ∃ v ∈ activeNullspace (activeBallPts P w), v ≠ 0 ∧ dirSign v p1 < 0 := by
        have hds_ne : dirSign v0 p1 ≠ 0 := by
          dsimp [dirSign]; split_ifs <;> simp [hp1_ne]
        rcases lt_or_gt_of_ne hds_ne with hlt | hgt
        · exact ⟨v0, hv0_in, hv0_ne, hlt⟩
        · refine ⟨-v0, Submodule.neg_mem _ hv0_in, neg_ne_zero.mpr hv0_ne, ?_⟩
          dsimp [dirSign] at hgt ⊢
          rw [inner_neg_right]
          split_ifs at hgt ⊢ <;> linarith
      obtain ⟨v, hv_in, _, hv_neg_p1⟩ := hex_v
      let S_bad := P.filter (fun p => dirSign v p < 0)
      have hS_ne : S_bad.Nonempty := ⟨p1, Finset.mem_filter.mpr ⟨hp1_P, hv_neg_p1⟩⟩
      have h_pos_on_S (p : Pt3) (hpS : p ∈ S_bad) : 0 < signedBallSlack E w p := by
        obtain ⟨hpP, hdir_lt⟩ := Finset.mem_filter.mp hpS
        have h_ge := hnn p hpP
        refine lt_of_le_of_ne h_ge fun h0 => ?_
        have h_sl0 : ballSlack w p = 0 := by
          dsimp [signedBallSlack] at h0
          split_ifs at h0 <;> linarith
        have hp_act : p ∈ activeBallPts P w := Finset.mem_filter.mpr ⟨hpP, h_sl0⟩
        have hv0_p : ⟪homPt3 p, v⟫ = 0 := hv_in p hp_act
        dsimp [dirSign] at hdir_lt
        rw [hv0_p] at hdir_lt
        split_ifs at hdir_lt <;> linarith
      let ratioFn (p : Pt3) : ℝ := signedBallSlack E w p / (-dirSign v p)
      let t_star : ℝ := S_bad.inf' hS_ne ratioFn
      obtain ⟨p_hit, hphit_S, hphit_eq⟩ := Finset.exists_mem_eq_inf' hS_ne ratioFn
      have ht_pos : 0 < t_star := by
        rw [Finset.lt_inf'_iff]
        intro p hpS
        have hnum := h_pos_on_S p hpS
        have hden : 0 < -dirSign v p := by linarith [(Finset.mem_filter.mp hpS).2]
        exact div_pos hnum hden
      let w' : Space4 := w + t_star • v
      have h_slack_step (p : Pt3) :
          signedBallSlack E w' p = signedBallSlack E w p + t_star * dirSign v p := by
        dsimp [signedBallSlack, ballSlack, dirSign, w']
        rw [inner_add_right, real_inner_smul_right]
        split_ifs <;> ring
      have hnn' (p : Pt3) (hpP : p ∈ P) : 0 ≤ signedBallSlack E w' p := by
        rw [h_slack_step p]
        by_cases hpS : p ∈ S_bad
        · have hle : t_star ≤ ratioFn p := Finset.inf'_le ratioFn hpS
          have hden : 0 < -dirSign v p := by linarith [(Finset.mem_filter.mp hpS).2]
          have hmul : t_star * (-dirSign v p) ≤ signedBallSlack E w p :=
            (le_div_iff₀ hden).mp hle
          linarith
        · have hdir_ge : 0 ≤ dirSign v p := by
            by_contra! hlt
            exact hpS (Finset.mem_filter.mpr ⟨hpP, hlt⟩)
          nlinarith [hnn p hpP]
      have h_act_sub : activeBallPts P w ⊆ activeBallPts P w' := by
        intro p hp_act
        obtain ⟨hpP, hsl0⟩ := Finset.mem_filter.mp hp_act
        refine Finset.mem_filter.mpr ⟨hpP, ?_⟩
        dsimp [ballSlack, w'] at hsl0 ⊢
        rw [inner_add_right, real_inner_smul_right, hv_in p hp_act]
        linarith
      have hphit_act : p_hit ∈ activeBallPts P w' := by
        obtain ⟨hphit_P, hdir_hit⟩ := Finset.mem_filter.mp hphit_S
        refine Finset.mem_filter.mpr ⟨hphit_P, ?_⟩
        have hden : 0 < -dirSign v p_hit := by linarith
        have hmul : t_star * (-dirSign v p_hit) = signedBallSlack E w p_hit := by
          change S_bad.inf' hS_ne ratioFn * (-dirSign v p_hit) = _
          rw [hphit_eq]
          dsimp [ratioFn]
          exact div_mul_cancel₀ _ hden.ne'
        have hs0 : signedBallSlack E w' p_hit = 0 := by
          rw [h_slack_step p_hit]; linarith
        dsimp [signedBallSlack] at hs0
        split_ifs at hs0 <;> linarith
      have hL_lt : activeNullspace (activeBallPts P w') < activeNullspace (activeBallPts P w) := by
        refine lt_of_le_of_ne (fun y hy p hp => hy p (h_act_sub hp)) fun heq => ?_
        have hv_in' : v ∈ activeNullspace (activeBallPts P w') := heq ▸ hv_in
        have hv0_hit : ⟪homPt3 p_hit, v⟫ = 0 := hv_in' p_hit hphit_act
        have hdir_hit := (Finset.mem_filter.mp hphit_S).2
        dsimp [dirSign] at hdir_hit
        rw [hv0_hit] at hdir_hit
        split_ifs at hdir_hit <;> linarith
      have hrk_lt : Module.finrank ℝ (activeNullspace (activeBallPts P w')) <
          Module.finrank ℝ (activeNullspace (activeBallPts P w)) :=
        Submodule.finrank_lt_finrank_of_lt hL_lt
      exact ih w' (by omega) hnn'

/-- **命题 5.1(2) 强形式（四面体外接球单独充要定理）**：
    对 `|P| ≥ 4` 的三维一般位置有限点集 `P` 与任意 `E ⊆ P`，`E` 可由有界三维开球切出当且仅当
    存在四元组 `Q ⊆ P`（`|Q| = 4`）、其外接球 `B_Q` 以及边界子集 `S_sub ⊆ Q`，使 `E = (P ∩ B_Q) ∪ S_sub`。 -/
theorem general_position_ball_iff_tetrahedral_only (P E : Finset Pt3)
    (h4 : 4 ≤ P.card) (hgp : InGeneralPosition3D P) (hEP : E ⊆ P) :
    (∃ B : ContinuousBall3 ℝ, P.filter B.contains = E) ↔
    (∃ Q ⊆ P, Q.card = 4 ∧
      ∃ B_Q : ContinuousBall3 ℝ, (∀ q ∈ Q, ballPower B_Q q = 0) ∧
        ∃ S_sub ⊆ Q, E = P.filter B_Q.contains ∪ S_sub) := by
  obtain ⟨hnfc, hn5c⟩ := hgp
  constructor
  · -- 必要性：微缩开球消除边界点 -> 4 维齐次松弛枢轴降维至 4 点外接球顶点！
    rintro ⟨B, hB_eq⟩
    have hE_neg (p : Pt3) (hpE : p ∈ E) : ballPower B p < 0 := by
      have hp_filt : p ∈ P.filter B.contains := hB_eq ▸ hpE
      exact (ball_contains_iff_ballPower_neg B p).mp (Finset.mem_filter.mp hp_filt).2
    have hOut_nn (p : Pt3) (hpP : p ∈ P) (hp_notE : p ∉ E) : 0 ≤ ballPower B p := by
      have h_not_in : ¬ B.contains p := fun h_in =>
        hp_notE (hB_eq ▸ Finset.mem_filter.mpr ⟨hpP, h_in⟩)
      rw [ball_contains_iff_ballPower_neg] at h_not_in
      linarith
    -- 取微缩量 δ > 0，使 rSq' = B.rSq - δ > 0 且 E 上 ballPower B + δ < 0
    have hex_delta : ∃ δ : ℝ, 0 < δ ∧ δ < B.rSq ∧ (∀ p ∈ E, ballPower B p + δ < 0) := by
      by_cases hE_ne : E.Nonempty
      · let δ0 : ℝ := E.inf' hE_ne (fun p => (-ballPower B p) / 2)
        have hδ0_pos : 0 < δ0 := by
          rw [Finset.lt_inf'_iff]
          intro p hpE
          linarith [hE_neg p hpE]
        let δ : ℝ := min (B.rSq / 2) δ0
        refine ⟨δ, lt_min (by linarith [B.rSq_pos]) hδ0_pos,
          lt_of_le_of_lt (min_le_left _ _) (by linarith [B.rSq_pos]), fun p hpE => ?_⟩
        have h1 : δ ≤ δ0 := min_le_right _ _
        have h2 : δ0 ≤ (-ballPower B p) / 2 := Finset.inf'_le _ hpE
        linarith [hE_neg p hpE]
      · refine ⟨B.rSq / 2, by linarith [B.rSq_pos], by linarith [B.rSq_pos], fun p hpE => ?_⟩
        exact False.elim (hE_ne ⟨p, hpE⟩)
    obtain ⟨δ, hδ_pos, hδ_lt_r, hδ_E⟩ := hex_delta
    let rSq' : ℝ := B.rSq - δ
    let w0 : Space4 := WithLp.toLp 2
      (vec4Pt (-2 * B.cx) (-2 * B.cy) (-2 * B.cz) (B.cx ^ 2 + B.cy ^ 2 + B.cz ^ 2 - rSq'))
    have hw0_slack (p : Pt3) : ballSlack w0 p = ballPower B p + δ := by
      dsimp [ballSlack, w0, rSq', ballPower]
      rw [inner_homPt3_eq]
      dsimp [vec4Pt]
      ring
    have hw0_nn (p : Pt3) (hpP : p ∈ P) : 0 ≤ signedBallSlack E w0 p := by
      dsimp [signedBallSlack]
      rw [hw0_slack p]
      by_cases hpE : p ∈ E
      · simp [hpE]; linarith [hδ_E p hpE]
      · simp [hpE]; linarith [hOut_nn p hpP hpE]
    have hrk_le4 : Module.finrank ℝ (activeNullspace (activeBallPts P w0)) ≤ 4 := by
      calc Module.finrank ℝ (activeNullspace (activeBallPts P w0))
          ≤ Module.finrank ℝ Space4 := Submodule.finrank_le _
        _ = 4 := finrank_euclideanSpace_fin
    obtain ⟨w_star, hbot_star, hnn_star⟩ :=
      pivot_ballSlack_to_vertex h4 hnfc 4 w0 hrk_le4 hw0_nn
    -- 由 activeNullspace = ⊥ 及正交补维数公式推出 (activeBallPts P w_star).card ≥ 4
    let A := activeBallPts P w_star
    have hA_card_ge4 : 4 ≤ A.card := by
      let S := Submodule.span ℝ ((A.image homPt3 : Finset Space4) : Set Space4)
      have h_sum := S.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin, ← activeNullspace_eq_orthogonal A, hbot_star,
          finrank_bot, add_zero] at h_sum
      have h_le : Module.finrank ℝ S ≤ A.card := by
        calc Module.finrank ℝ S
            ≤ (A.image homPt3).card := by
              simpa [S] using finrank_span_le_card ((A.image homPt3 : Finset Space4) : Set Space4)
          _ ≤ A.card := Finset.card_image_le
      omega
    obtain ⟨Q, hQA, hQ4⟩ := Finset.exists_subset_card_eq hA_card_ge4
    have hQP : Q ⊆ P := fun q hq => (Finset.mem_filter.mp (hQA hq)).1
    let cx : ℝ := -w_star 0 / 2
    let cy : ℝ := -w_star 1 / 2
    let cz : ℝ := -w_star 2 / 2
    let rSq_Q : ℝ := cx ^ 2 + cy ^ 2 + cz ^ 2 - w_star 3
    have h_complete_sq (p : Pt3) :
        (p.1 - cx) ^ 2 + (p.2.1 - cy) ^ 2 + (p.2.2 - cz) ^ 2 - rSq_Q = ballSlack w_star p := by
      dsimp [cx, cy, cz, rSq_Q, ballSlack]
      rw [inner_homPt3_eq]
      ring
    -- Q 含 4 个互异点（≥ 2），故外接球半径平方 rSq_Q > 0
    have hrSq_pos : 0 < rSq_Q := by
      obtain ⟨q1, hq1, q2, hq2, hq_ne⟩ := Finset.one_lt_card.mp (show 1 < Q.card by omega)
      have h1_0 : (q1.1 - cx) ^ 2 + (q1.2.1 - cy) ^ 2 + (q1.2.2 - cz) ^ 2 - rSq_Q = 0 := by
        rw [h_complete_sq]; exact (Finset.mem_filter.mp (hQA hq1)).2
      have h2_0 : (q2.1 - cx) ^ 2 + (q2.2.1 - cy) ^ 2 + (q2.2.2 - cz) ^ 2 - rSq_Q = 0 := by
        rw [h_complete_sq]; exact (Finset.mem_filter.mp (hQA hq2)).2
      by_contra! hr_le0
      have hq1_c : q1 = (cx, cy, cz) := by
        have hx : (q1.1 - cx) ^ 2 = 0 := by
          nlinarith [sq_nonneg (q1.1 - cx), sq_nonneg (q1.2.1 - cy), sq_nonneg (q1.2.2 - cz)]
        have hy : (q1.2.1 - cy) ^ 2 = 0 := by
          nlinarith [sq_nonneg (q1.1 - cx), sq_nonneg (q1.2.1 - cy), sq_nonneg (q1.2.2 - cz)]
        have hz : (q1.2.2 - cz) ^ 2 = 0 := by
          nlinarith [sq_nonneg (q1.1 - cx), sq_nonneg (q1.2.1 - cy), sq_nonneg (q1.2.2 - cz)]
        exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hx))
          (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hy)) (sub_eq_zero.mp (sq_eq_zero_iff.mp hz)))
      have hq2_c : q2 = (cx, cy, cz) := by
        have hx : (q2.1 - cx) ^ 2 = 0 := by
          nlinarith [sq_nonneg (q2.1 - cx), sq_nonneg (q2.2.1 - cy), sq_nonneg (q2.2.2 - cz)]
        have hy : (q2.2.1 - cy) ^ 2 = 0 := by
          nlinarith [sq_nonneg (q2.1 - cx), sq_nonneg (q2.2.1 - cy), sq_nonneg (q2.2.2 - cz)]
        have hz : (q2.2.2 - cz) ^ 2 = 0 := by
          nlinarith [sq_nonneg (q2.1 - cx), sq_nonneg (q2.2.1 - cy), sq_nonneg (q2.2.2 - cz)]
        exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hx))
          (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hy)) (sub_eq_zero.mp (sq_eq_zero_iff.mp hz)))
      exact hq_ne (hq1_c.trans hq2_c.symm)
    let B_Q : ContinuousBall3 ℝ := ⟨cx, cy, cz, rSq_Q, hrSq_pos⟩
    have hBQ_pow (p : Pt3) : ballPower B_Q p = ballSlack w_star p := h_complete_sq p
    have hBQ_on_Q (q : Pt3) (hq : q ∈ Q) : ballPower B_Q q = 0 := by
      rw [hBQ_pow]; exact (Finset.mem_filter.mp (hQA hq)).2
    -- 由无 5 点共球知 Q 外无任何 P 中点落在 ∂B_Q 上
    have hBQ_off_Q (p : Pt3) (hpP : p ∈ P) (hp_notQ : p ∉ Q) : ballPower B_Q p ≠ 0 := by
      intro hp0
      have h5_sub : insert p Q ⊆ P := Finset.insert_subset_iff.mpr ⟨hpP, hQP⟩
      have h5_card : (insert p Q).card = 5 := by
        rw [Finset.card_insert_of_notMem hp_notQ, hQ4]
      refine hn5c (insert p Q) h5_sub h5_card ⟨B_Q, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxQ
      · exact hp0
      · exact hBQ_on_Q x hxQ
    refine ⟨Q, hQP, hQ4, B_Q, hBQ_on_Q, E ∩ Q, Finset.inter_subset_right, ?_⟩
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter, ball_contains_iff_ballPower_neg]
    constructor
    · intro hpE
      have hpP : p ∈ P := hEP hpE
      by_cases hpQ : p ∈ Q
      · exact Or.inr ⟨hpE, hpQ⟩
      · left
        refine ⟨hpP, ?_⟩
        have hne0 := hBQ_off_Q p hpP hpQ
        have hge0 := hnn_star p hpP
        dsimp [signedBallSlack] at hge0
        simp only [hpE, ↓reduceIte, ← hBQ_pow p] at hge0
        exact lt_of_le_of_ne (by linarith) hne0
    · rintro (⟨hpP, hneg⟩ | ⟨hpE, _⟩)
      · by_contra hp_notE
        have hge0 := hnn_star p hpP
        dsimp [signedBallSlack] at hge0
        simp only [hp_notE, ↓reduceIte, ← hBQ_pow p] at hge0
        linarith
      · exact hpE
  · -- 充分性（Case (i) 二次项对消微扰）
    rintro ⟨Q, hQP, hQ4, B_Q, hBQ_on_Q, S_sub, hS_sub, rfl⟩
    let qEquiv : Fin 4 ≃ ↥Q := (Fintype.equivFinOfCardEq (by simp [hQ4])).symm
    let target : Space4 := WithLp.toLp 2
      (fun i => if (qEquiv i).1 ∈ S_sub then (1 : ℝ) else -1)
    obtain ⟨u, hu_eq⟩ := eval4Linear_surjective_of_noFourCoplanar hnfc hQP hQ4 qEquiv target
    let dc : Pt3 := (u 0 / 2, u 1 / 2, u 2 / 2)
    let drho : ℝ := u 3 + 2 * (dc.1 * B_Q.cx + dc.2.1 * B_Q.cy + dc.2.2 * B_Q.cz)
    have h_lin_eq (p : Pt3) :
        2 * (dc.1 * (p.1 - B_Q.cx) + dc.2.1 * (p.2.1 - B_Q.cy) + dc.2.2 * (p.2.2 - B_Q.cz)) + drho =
        ⟪homPt3 p, u⟫ := by
      dsimp [dc, drho]
      rw [inner_homPt3_eq]
      ring
    have h_on_Q (q : Pt3) (hqQ : q ∈ Q) :
        2 * (dc.1 * (q.1 - B_Q.cx) + dc.2.1 * (q.2.1 - B_Q.cy) + dc.2.2 * (q.2.2 - B_Q.cz)) + drho =
        if q ∈ S_sub then 1 else -1 := by
      rw [h_lin_eq q]
      let idx : Fin 4 := qEquiv.symm ⟨q, hqQ⟩
      have hidx : (qEquiv idx).1 = q := by simp [idx]
      have h_ev := congrFun (congrArg WithLp.ofLp hu_eq) idx
      simpa [eval4Linear, target, hidx] using h_ev
    have hBQ_off_Q (p : Pt3) (hpP : p ∈ P) (hp_notQ : p ∉ Q) : ballPower B_Q p ≠ 0 := by
      intro hp0
      exact hn5c (insert p Q) (Finset.insert_subset_iff.mpr ⟨hpP, hQP⟩)
        (by rw [Finset.card_insert_of_notMem hp_notQ, hQ4])
        ⟨B_Q, fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hxQ
          · exact hp0
          · exact hBQ_on_Q x hxQ⟩
    -- 选充分小的 η > 0 同时保持半径平方 > 0 且不翻转 P \ Q 上一切非零 ballPower 的严格符号！
    let M_lin : ℝ := 1 + (P.sup' (Finset.card_pos.mp (by omega)) (fun p => |⟪homPt3 p, u⟫|))
    have hM_pos : 0 < M_lin := by
      obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
      have : 0 ≤ |⟪homPt3 p0, u⟫| := abs_nonneg _
      have hle := Finset.le_sup' (fun p => |⟪homPt3 p, u⟫|) hp0
      dsimp [M_lin]; linarith
    have hex_min_pow : ∃ m_pow : ℝ, 0 < m_pow ∧ ∀ p ∈ P \ Q, m_pow ≤ |ballPower B_Q p| := by
      by_cases hne : (P \ Q).Nonempty
      · refine ⟨(P \ Q).inf' hne (fun p => |ballPower B_Q p|), ?_, fun p hp => Finset.inf'_le _ hp⟩
        rw [Finset.lt_inf'_iff]
        intro p hp
        obtain ⟨hpP, hp_notQ⟩ := Finset.mem_sdiff.mp hp
        exact abs_pos.mpr (hBQ_off_Q p hpP hp_notQ)
      · exact ⟨1, by norm_num, fun p hp => False.elim (hne ⟨p, hp⟩)⟩
    obtain ⟨m_pow, hm_pos, hm_le⟩ := hex_min_pow
    let dcNormSq : ℝ := dc.1 ^ 2 + dc.2.1 ^ 2 + dc.2.2 ^ 2
    let η1 : ℝ := B_Q.rSq / (2 * (|drho| + 1))
    let η2 : ℝ := m_pow / (2 * M_lin)
    let η : ℝ := min 1 (min η1 η2)
    have hη_pos : 0 < η := by
      have h1 : 0 < η1 := div_pos B_Q.rSq_pos (by positivity)
      have h2 : 0 < η2 := div_pos hm_pos (by positivity)
      exact lt_min (by norm_num) (lt_min h1 h2)
    have hr_pert : 0 < B_Q.rSq + η * drho + η ^ 2 * dcNormSq := by
      have hη_le1 : η ≤ η1 := (min_le_right _ _).trans (min_le_left _ _)
      have hden_pos : 0 < 2 * (|drho| + 1) := by positivity
      have hmul : η * (2 * (|drho| + 1)) ≤ B_Q.rSq := (le_div_iff₀ hden_pos).mp hη_le1
      have habs : -|drho| ≤ drho := neg_abs_le drho
      have hdc_nn : 0 ≤ η ^ 2 * dcNormSq := by dsimp [dcNormSq]; positivity
      nlinarith [abs_nonneg drho]
    let B' := perturbedBall3 B_Q dc drho η hr_pert
    refine ⟨B', ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, ball_contains_iff_ballPower_neg]
    constructor
    · intro ⟨hpP, hB'_neg⟩
      rw [quadratic_absorbing_ball_perturbation_identity, h_lin_eq] at hB'_neg
      by_cases hpQ : p ∈ Q
      · right
        have hq0 := hBQ_on_Q p hpQ
        have hq_sign := h_on_Q p hpQ
        rw [h_lin_eq] at hq_sign
        rw [hq0, hq_sign] at hB'_neg
        by_contra hp_notS
        simp [hp_notS] at hB'_neg
        linarith
      · left
        refine ⟨hpP, ?_⟩
        have h_sdiff : p ∈ P \ Q := Finset.mem_sdiff.mpr ⟨hpP, hpQ⟩
        have h_abs_ge : m_pow ≤ |ballPower B_Q p| := hm_le p h_sdiff
        have h_u_le : |⟪homPt3 p, u⟫| < M_lin := by
          have := Finset.le_sup' (fun x => |⟪homPt3 x, u⟫|) hpP
          dsimp [M_lin]; linarith
        have hη_le2 : η ≤ η2 := (min_le_right _ _).trans (min_le_right _ _)
        have h_pert_small : η * |⟪homPt3 p, u⟫| < m_pow := by
          have h1 : η * |⟪homPt3 p, u⟫| ≤ η2 * M_lin :=
            mul_le_mul hη_le2 h_u_le.le (abs_nonneg _) (by positivity)
          have h2 : η2 * M_lin = m_pow / 2 := by dsimp [η2]; field_simp [hM_pos.ne']
          linarith
        by_contra h_not_neg
        have h_pos : m_pow ≤ ballPower B_Q p := by
          have h_nn : 0 ≤ ballPower B_Q p := by linarith
          rwa [abs_of_nonneg h_nn] at h_abs_ge
        have h_le_abs : ⟪homPt3 p, u⟫ ≤ |⟪homPt3 p, u⟫| := le_abs_self _
        nlinarith
    · rintro (⟨hpP, hBQ_neg⟩ | hpS)
      · refine ⟨hpP, ?_⟩
        rw [quadratic_absorbing_ball_perturbation_identity, h_lin_eq]
        have hp_notQ : p ∉ Q := fun hq => by linarith [hBQ_on_Q p hq]
        have h_abs_ge : m_pow ≤ |ballPower B_Q p| := hm_le p (Finset.mem_sdiff.mpr ⟨hpP, hp_notQ⟩)
        rw [abs_of_neg hBQ_neg] at h_abs_ge
        have h_u_le : |⟪homPt3 p, u⟫| < M_lin := by
          have := Finset.le_sup' (fun x => |⟪homPt3 x, u⟫|) hpP
          dsimp [M_lin]; linarith
        have hη_le2 : η ≤ η2 := (min_le_right _ _).trans (min_le_right _ _)
        have h_pert_small : η * |⟪homPt3 p, u⟫| < m_pow := by
          have h1 : η * |⟪homPt3 p, u⟫| ≤ η2 * M_lin :=
            mul_le_mul hη_le2 h_u_le.le (abs_nonneg _) (by positivity)
          have h2 : η2 * M_lin = m_pow / 2 := by dsimp [η2]; field_simp [hM_pos.ne']
          linarith
        have h_ge_neg_abs : -|⟪homPt3 p, u⟫| ≤ ⟪homPt3 p, u⟫ := neg_abs_le _
        nlinarith
      · have hpQ : p ∈ Q := hS_sub hpS
        refine ⟨hQP hpQ, ?_⟩
        rw [quadratic_absorbing_ball_perturbation_identity, hBQ_on_Q p hpQ, h_on_Q p hpQ]
        simp [hpS, hη_pos]

/-- **命题 5.1(2) 完整陈述（含平面开半空间分支 (ii) 的双分支充要分解定理）**：
    对 `|P| ≥ 4` 的三维一般位置有限点集 `P` 与任意 `E ⊆ P`，`E = P ∩ B` 对某颗有界三维开球 `B` 成立
    当且仅当满足四面体外接球分解 (i) 或三点仿射平面开半空间分解 (ii)。 -/
theorem general_position_ball_tetrahedral_decomposition (P E : Finset Pt3)
    (h4 : 4 ≤ P.card) (hgp : InGeneralPosition3D P) (hEP : E ⊆ P) :
    (∃ B : ContinuousBall3 ℝ, P.filter B.contains = E) ↔
    ((∃ Q ⊆ P, Q.card = 4 ∧
        ∃ B_Q : ContinuousBall3 ℝ, (∀ q ∈ Q, ballPower B_Q q = 0) ∧
          ∃ S_sub ⊆ Q, E = P.filter B_Q.contains ∪ S_sub) ∨
     (∃ T ⊆ P, T.card = 3 ∧
        ∃ (a : Pt3) (b : ℝ), a ≠ (0, 0, 0) ∧
          (∀ q ∈ T, a.1 * q.1 + a.2.1 * q.2.1 + a.2.2 * q.2.2 + b = 0) ∧
          ∃ S_sub ⊆ T,
            E = P.filter (fun p => a.1 * p.1 + a.2.1 * p.2.1 + a.2.2 * p.2.2 + b < 0) ∪ S_sub)) := by
  constructor
  · intro hB
    exact Or.inl ((general_position_ball_iff_tetrahedral_only P E h4 hgp hEP).mp hB)
  · rintro (h_case1 | h_case2)
    · exact (general_position_ball_iff_tetrahedral_only P E h4 hgp hEP).mpr h_case1
    · -- Case (ii) 平面开半空间 + 边界三元组子集 S_sub ⊆ T -> 微扰仿射平面 -> 大半径有界开球实现！
      obtain ⟨hnfc, _⟩ := hgp
      rcases h_case2 with ⟨T, hTP, hT3, a, b, ha_ne, ha_on_T, S_sub, hS_sub, rfl⟩
      have h_sdiff_ne : (P \ T).Nonempty := by
        have : 0 < (P \ T).card := by
          rw [Finset.card_sdiff_of_subset hTP]; omega
        exact Finset.card_pos.mp this
      obtain ⟨p4, hp4_sdiff⟩ := h_sdiff_ne
      obtain ⟨hp4_P, hp4_notT⟩ := Finset.mem_sdiff.mp hp4_sdiff
      let Q4 := insert p4 T
      have hQ4_P : Q4 ⊆ P := Finset.insert_subset_iff.mpr ⟨hp4_P, hTP⟩
      have hQ4_card : Q4.card = 4 := by rw [Finset.card_insert_of_notMem hp4_notT, hT3]
      let qEquiv : Fin 4 ≃ ↥Q4 := (Fintype.equivFinOfCardEq (by simp [hQ4_card])).symm
      let target : Space4 := WithLp.toLp 2
        (fun i => if (qEquiv i).1 ∈ S_sub then (-1 : ℝ) else 1)
      obtain ⟨u, hu_eq⟩ := eval4Linear_surjective_of_noFourCoplanar hnfc hQ4_P hQ4_card qEquiv target
      have hu_on_T (q : Pt3) (hqT : q ∈ T) :
          ⟪homPt3 q, u⟫ = if q ∈ S_sub then -1 else 1 := by
        have hqQ : q ∈ Q4 := Finset.mem_insert_of_mem hqT
        let idx : Fin 4 := qEquiv.symm ⟨q, hqQ⟩
        have hidx : (qEquiv idx).1 = q := by simp [idx]
        have h_ev := congrFun (congrArg WithLp.ofLp hu_eq) idx
        simpa [eval4Linear, target, hidx] using h_ev
      let L0 (p : Pt3) : ℝ := a.1 * p.1 + a.2.1 * p.2.1 + a.2.2 * p.2.2 + b
      have hL0_off_T (p : Pt3) (hpP : p ∈ P) (hp_notT : p ∉ T) : L0 p ≠ 0 := by
        intro hp0
        let w_a : Space4 := WithLp.toLp 2 (vec4Pt a.1 a.2.1 a.2.2 b)
        have hw0 : w_a = 0 := hnfc (insert p T) (Finset.insert_subset_iff.mpr ⟨hpP, hTP⟩)
          (by rw [Finset.card_insert_of_notMem hp_notT, hT3]) w_a fun x hx => by
            rw [inner_homPt3_eq]
            dsimp [w_a, vec4Pt]
            rcases Finset.mem_insert.mp hx with rfl | hxT
            · dsimp [L0] at hp0; linarith
            · have := ha_on_T x hxT; linarith
        apply ha_ne
        have h0 : w_a 0 = 0 := congrFun (congrArg WithLp.ofLp hw0) 0
        have h1 : w_a 1 = 0 := congrFun (congrArg WithLp.ofLp hw0) 1
        have h2 : w_a 2 = 0 := congrFun (congrArg WithLp.ofLp hw0) 2
        dsimp [w_a, vec4Pt] at h0 h1 h2
        exact Prod.ext h0 (Prod.ext h1 h2)
      -- 第一步：取充分小的 η > 0 微扰平面泛函 L'(p) = L0 p + η ⟪homPt3 p, u⟫，保持法向非零且严格分离目标集
      have ha_norm_pos : 0 < a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2 := by
        by_contra! hle
        have hx : a.1 ^ 2 = 0 := by nlinarith [sq_nonneg a.1, sq_nonneg a.2.1, sq_nonneg a.2.2]
        have hy : a.2.1 ^ 2 = 0 := by nlinarith [sq_nonneg a.1, sq_nonneg a.2.1, sq_nonneg a.2.2]
        have hz : a.2.2 ^ 2 = 0 := by nlinarith [sq_nonneg a.1, sq_nonneg a.2.1, sq_nonneg a.2.2]
        exact ha_ne (Prod.ext (sq_eq_zero_iff.mp hx)
          (Prod.ext (sq_eq_zero_iff.mp hy) (sq_eq_zero_iff.mp hz)))
      let M_u : ℝ := 1 + P.sup' (Finset.card_pos.mp (by omega)) (fun p => |⟪homPt3 p, u⟫|)
      have hMu_pos : 0 < M_u := by
        obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
        have := Finset.le_sup' (fun p => |⟪homPt3 p, u⟫|) hp0
        dsimp [M_u]; linarith [abs_nonneg ⟪homPt3 p0, u⟫]
      have h_pt_sdiff_ne : (P \ T).Nonempty := ⟨p4, hp4_sdiff⟩
      let m_L : ℝ := (P \ T).inf' h_pt_sdiff_ne (fun p => |L0 p|)
      have hmL_pos : 0 < m_L := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        obtain ⟨hpP, hp_notT⟩ := Finset.mem_sdiff.mp hp
        exact abs_pos.mpr (hL0_off_T p hpP hp_notT)
      let uNormSq : ℝ := (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2
      let η_a : ℝ := (a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2) / (4 * (|a.1 * u 0 + a.2.1 * u 1 + a.2.2 * u 2| + 1))
      let η : ℝ := min η_a (m_L / (2 * M_u))
      have hη_pos : 0 < η := lt_min (div_pos ha_norm_pos (by positivity)) (div_pos hmL_pos (by positivity))
      let a' : Pt3 := (a.1 + η * u 0, a.2.1 + η * u 1, a.2.2 + η * u 2)
      let b' : ℝ := b + η * u 3
      have ha'_norm_pos : 0 < a'.1 ^ 2 + a'.2.1 ^ 2 + a'.2.2 ^ 2 := by
        have hη_lea : η ≤ η_a := min_le_left _ _
        have hden : 0 < 4 * (|a.1 * u 0 + a.2.1 * u 1 + a.2.2 * u 2| + 1) := by positivity
        have hmul : η * (4 * (|a.1 * u 0 + a.2.1 * u 1 + a.2.2 * u 2| + 1)) ≤
            a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2 := (le_div_iff₀ hden).mp hη_lea
        have h_exp : a'.1 ^ 2 + a'.2.1 ^ 2 + a'.2.2 ^ 2 =
            (a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2) + 2 * η * (a.1 * u 0 + a.2.1 * u 1 + a.2.2 * u 2) +
            η ^ 2 * uNormSq := by dsimp [a', uNormSq]; ring
        have hu_nn : 0 ≤ η ^ 2 * uNormSq := by dsimp [uNormSq]; positivity
        have habs := neg_abs_le (a.1 * u 0 + a.2.1 * u 1 + a.2.2 * u 2)
        nlinarith [abs_nonneg (a.1 * u 0 + a.2.1 * u 1 + a.2.2 * u 2)]
      let E_goal := P.filter (fun p => L0 p < 0) ∪ S_sub
      let L' (p : Pt3) : ℝ := a'.1 * p.1 + a'.2.1 * p.2.1 + a'.2.2 * p.2.2 + b'
      have hL'_eq (p : Pt3) : L' p = L0 p + η * ⟪homPt3 p, u⟫ := by
        dsimp [L', L0, a', b']
        rw [inner_homPt3_eq]
        ring
      have hL'_sign (p : Pt3) (hpP : p ∈ P) :
          (p ∈ E_goal → L' p < 0) ∧ (p ∉ E_goal → 0 < L' p) := by
        rw [hL'_eq p]
        by_cases hpT : p ∈ T
        · rw [show L0 p = 0 from ha_on_T p hpT, hu_on_T p hpT, zero_add]
          by_cases hpS : p ∈ S_sub
          · have hpE : p ∈ E_goal := Finset.mem_union_right _ hpS
            simp [hpS, hpE]; linarith
          · have hp_notE : p ∉ E_goal := by
              simp only [E_goal, Finset.mem_union, Finset.mem_filter, not_or]
              exact ⟨fun h => by linarith [show L0 p = 0 from ha_on_T p hpT, h.2], hpS⟩
            simp [hpS, hp_notE, hη_pos]
        · have hm_le : m_L ≤ |L0 p| := Finset.inf'_le _ (Finset.mem_sdiff.mpr ⟨hpP, hpT⟩)
          have hu_lt : |⟪homPt3 p, u⟫| < M_u := by
            have := Finset.le_sup' (fun x => |⟪homPt3 x, u⟫|) hpP
            dsimp [M_u]; linarith
          have hη_le2 : η ≤ m_L / (2 * M_u) := min_le_right _ _
          have h_small : η * |⟪homPt3 p, u⟫| < m_L := by
            have h1 : η * |⟪homPt3 p, u⟫| ≤ (m_L / (2 * M_u)) * M_u :=
              mul_le_mul hη_le2 hu_lt.le (abs_nonneg _) (by positivity)
            have h2 : (m_L / (2 * M_u)) * M_u = m_L / 2 := by field_simp [hMu_pos.ne']
            linarith
          by_cases hL_lt : L0 p < 0
          · have hpE : p ∈ E_goal := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpP, hL_lt⟩)
            rw [abs_of_neg hL_lt] at hm_le
            refine ⟨fun _ => ?_, fun hnot => False.elim (hnot hpE)⟩
            nlinarith [le_abs_self ⟪homPt3 p, u⟫]
          · have hL_pos : 0 < L0 p := lt_of_le_of_ne (by linarith) (Ne.symm (hL0_off_T p hpP hpT))
            have hp_notE : p ∉ E_goal := by
              simp only [E_goal, Finset.mem_union, Finset.mem_filter, not_or]
              exact ⟨fun h => by linarith [h.2], fun hs => hpT (hS_sub hs)⟩
            rw [abs_of_pos hL_pos] at hm_le
            refine ⟨fun h => False.elim (hp_notE h), fun _ => ?_⟩
            nlinarith [neg_abs_le ⟪homPt3 p, u⟫]
      -- 第二步：大半径开球 B( -R·a', √(R²‖a'‖² - 2 R b') ) 在 P 上精确实现严格开半空间 L' p < 0！
      let A_sq : ℝ := a'.1 ^ 2 + a'.2.1 ^ 2 + a'.2.2 ^ 2
      let R1 : ℝ := (2 * |b'| + 1) / A_sq
      let R2 : ℝ := P.sup' (Finset.card_pos.mp (by omega))
        (fun p => if p ∈ E_goal then (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 + 1) / (2 * (-L' p)) else 1)
      let R : ℝ := max 1 (max R1 R2)
      have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
      have hrSq_R_pos : 0 < R ^ 2 * A_sq - 2 * R * b' := by
        have hR_ge1 : R1 ≤ R := (le_max_left _ _).trans (le_max_right 1 _)
        have hmul : 2 * |b'| + 1 ≤ R * A_sq := (div_le_iff₀ ha'_norm_pos).mp hR_ge1
        have habs : -|b'| ≤ b' ∧ b' ≤ |b'| := ⟨neg_abs_le b', le_abs_self b'⟩
        nlinarith
      let B_R : ContinuousBall3 ℝ :=
        { cx := -R * a'.1
          cy := -R * a'.2.1
          cz := -R * a'.2.2
          rSq := R ^ 2 * A_sq - 2 * R * b'
          rSq_pos := hrSq_R_pos }
      have hBR_pow (p : Pt3) :
          ballPower B_R p = (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) + 2 * R * L' p := by
        dsimp [B_R, ballPower, A_sq, L']
        ring
      refine ⟨B_R, ?_⟩
      ext p
      simp only [Finset.mem_filter, ball_contains_iff_ballPower_neg, hBR_pow]
      constructor
      · intro ⟨hpP, hneg⟩
        by_contra hp_notE
        have hpos := (hL'_sign p hpP).2 hp_notE
        have hnorm_nn : 0 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by positivity
        nlinarith
      · intro hpE
        have hpP : p ∈ P := by
          rcases Finset.mem_union.mp hpE with h1 | h2
          · exact (Finset.mem_filter.mp h1).1
          · exact hTP (hS_sub h2)
        refine ⟨hpP, ?_⟩
        have hL_neg : L' p < 0 := (hL'_sign p hpP).1 hpE
        have hden : 0 < 2 * (-L' p) := by linarith
        have hR_ge2 : (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 + 1) / (2 * (-L' p)) ≤ R := by
          have hsup := Finset.le_sup'
            (fun x => if x ∈ E_goal then (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 + 1) / (2 * (-L' x)) else 1) hpP
          have hpE_goal : p ∈ E_goal := hpE
          simp only [hpE_goal, ↓reduceIte] at hsup
          exact hsup.trans ((le_max_right R1 R2).trans (le_max_right 1 _))
        have hmul : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 + 1 ≤ R * (2 * (-L' p)) :=
          (div_le_iff₀ hden).mp hR_ge2
        linarith

/-- 有理三维点嵌入实三维空间 `ℚ³ → ℝ³`。 -/
def ratPt3ToReal (q : ℚ × ℚ × ℚ) : Pt3 :=
  ((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ))

private def eval4RatLinear (q : Fin 4 → ℚ × ℚ × ℚ) : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun w i := (q i).1 * w 0 + (q i).2.1 * w 1 + (q i).2.2 * w 2 + w 3
  map_add' x y := by funext i; simp; ring
  map_smul' r x := by funext i; simp; ring

/-- **命题 5.1(2) 有理点集（涵盖 `ℤ³`）二次项对消精确有理见证球构造定理**：
    当样本集 `P_Q ⊂ ℚ³` 的实嵌入处于一般位置时，对任意四面体 `Q_Q ⊆ P_Q`（`|Q_Q| = 4`）与子集 `S_sub_Q ⊆ Q_Q`：
    1. 存在有理外接球心 `c_Q ∈ ℚ³` 与有理外接半径平方 `rSq_Q > 0`；
    2. 非奇异 `4×4` 有理线性方程组 `2⟨δc, q - c_Q⟩ + δρ = ±1` 有有理解 `(dc_Q, drho_Q) ∈ ℚ³ × ℚ`；
    3. 存在正有理阈值 `η₀ > 0`，使得对**一切**有理步长 `0 < η < η₀`，二次项对消微扰球
       `c'(η) = c_Q + η·dc_Q ∈ ℚ³`, `R'²(η) = rSq_Q + η·drho_Q + η²‖dc_Q‖² ∈ ℚ_{>0}`
       在 `P` 上精确切出 `(P ∩ B_Q) ∪ S_sub`！ -/
theorem rational_tetrahedral_ball_perturbation
    (P_Q : Finset (ℚ × ℚ × ℚ)) (h4 : 4 ≤ P_Q.card)
    (hgp : InGeneralPosition3D (P_Q.image ratPt3ToReal))
    (Q_Q S_sub_Q : Finset (ℚ × ℚ × ℚ))
    (hQP : Q_Q ⊆ P_Q) (hQ4 : Q_Q.card = 4) (hS_sub : S_sub_Q ⊆ Q_Q) :
    ∃ (c_Q : ℚ × ℚ × ℚ) (rSq_Q : ℚ) (hr_Q : 0 < (rSq_Q : ℝ))
      (dc_Q : ℚ × ℚ × ℚ) (drho_Q : ℚ) (η0 : ℚ),
      0 < η0 ∧
      let B_Q : ContinuousBall3 ℝ := ⟨c_Q.1, c_Q.2.1, c_Q.2.2, rSq_Q, hr_Q⟩
      (∀ q ∈ Q_Q, ballPower B_Q (ratPt3ToReal q) = 0) ∧
      (∀ q ∈ Q_Q,
        2 * (dc_Q.1 * (q.1 - c_Q.1) + dc_Q.2.1 * (q.2.1 - c_Q.2.1) + dc_Q.2.2 * (q.2.2 - c_Q.2.2)) + drho_Q =
          if q ∈ S_sub_Q then 1 else -1) ∧
      (∀ (η : ℚ), 0 < η → η < η0 →
        ∃ (hr_pert : 0 < ((rSq_Q + η * drho_Q + η ^ 2 * (dc_Q.1 ^ 2 + dc_Q.2.1 ^ 2 + dc_Q.2.2 ^ 2) : ℚ) : ℝ)),
          let B_η : ContinuousBall3 ℝ :=
            { cx := ((c_Q.1 + η * dc_Q.1 : ℚ) : ℝ)
              cy := ((c_Q.2.1 + η * dc_Q.2.1 : ℚ) : ℝ)
              cz := ((c_Q.2.2 + η * dc_Q.2.2 : ℚ) : ℝ)
              rSq := ((rSq_Q + η * drho_Q + η ^ 2 * (dc_Q.1 ^ 2 + dc_Q.2.1 ^ 2 + dc_Q.2.2 ^ 2) : ℚ) : ℝ)
              rSq_pos := hr_pert }
          (P_Q.image ratPt3ToReal).filter B_η.contains =
            (P_Q.image ratPt3ToReal).filter B_Q.contains ∪ S_sub_Q.image ratPt3ToReal) := by
  obtain ⟨hnfc, hn5c⟩ := hgp
  have hrat_inj : Function.Injective ratPt3ToReal := by
    intro a b heq
    have h1 : (a.1 : ℝ) = (b.1 : ℝ) := congrArg Prod.fst heq
    have h2 : (a.2.1 : ℝ) = (b.2.1 : ℝ) := congrArg (fun x => x.2.1) heq
    have h3 : (a.2.2 : ℝ) = (b.2.2 : ℝ) := congrArg (fun x => x.2.2) heq
    exact Prod.ext (by exact_mod_cast h1) (Prod.ext (by exact_mod_cast h2) (by exact_mod_cast h3))
  let P := P_Q.image ratPt3ToReal
  let Q := Q_Q.image ratPt3ToReal
  have hQ_sub_P : Q ⊆ P := Finset.image_subset_image hQP
  have hQ_card4 : Q.card = 4 := by rw [Finset.card_image_of_injective _ hrat_inj, hQ4]
  let qEquiv : Fin 4 ≃ ↥Q_Q := (Fintype.equivFinOfCardEq (by simp [hQ4])).symm
  let L_Q := eval4RatLinear (fun i => (qEquiv i).1)
  -- 1. 由 ℝ 上的 NoFourCoplanar 直接导出 ℚ 上 4×4 求值映射单射且满射！
  have hLQ_inj : Function.Injective L_Q := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    let wR : Space4 := WithLp.toLp 2 (fun j => (w j : ℝ))
    have hwR0 : wR = 0 := hnfc Q hQ_sub_P hQ_card4 wR fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      let idx : Fin 4 := qEquiv.symm ⟨q, hq⟩
      have hidx : (qEquiv idx).1 = q := by simp [idx]
      have h0 : L_Q w idx = 0 := congrFun hw idx
      dsimp [L_Q, eval4RatLinear] at h0
      rw [hidx] at h0
      rw [inner_homPt3_eq]
      dsimp [wR, ratPt3ToReal]
      exact_mod_cast h0
    funext j
    have hj : (w j : ℝ) = 0 := congrFun (congrArg WithLp.ofLp hwR0) j
    exact_mod_cast hj
  have hLQ_surj : Function.Surjective L_Q := by
    let eQ (j : Fin 4) : Fin 4 → ℚ := fun i => if i = j then 1 else 0
    have h_li : LinearIndependent ℚ (fun j => L_Q (eQ j)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmap : L_Q (∑ j : Fin 4, c j • eQ j) = 0 := by simpa [map_sum, map_smul] using hc
      have hzero : ∑ j : Fin 4, c j • eQ j = 0 := hLQ_inj (by simpa using hmap)
      intro i
      have hi := congrFun hzero i
      simpa [eQ] using hi
    have hrk_span : Module.finrank ℚ (Submodule.span ℚ (Set.range fun j => L_Q (eQ j))) = 4 := by
      simpa using finrank_span_eq_card h_li
    have hspan_top : Submodule.span ℚ (Set.range fun j => L_Q (eQ j)) = ⊤ := by
      apply Submodule.eq_of_le_of_finrank_eq le_top
      rw [hrk_span, finrank_top, Module.finrank_pi (R := ℚ), Fintype.card_fin]
    intro y
    have hy : y ∈ Submodule.span ℚ (Set.range fun j => L_Q (eQ j)) := by
      rw [hspan_top]; trivial
    have h_le : Submodule.span ℚ (Set.range fun j => L_Q (eQ j)) ≤ LinearMap.range L_Q := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨eQ j, rfl⟩
    exact h_le hy
  -- 2. 用 L_Q 满射同时解出有理外接球 (c_Q, rSq_Q) 与有理扰动方向 (dc_Q, drho_Q)
  obtain ⟨w_circ, hw_circ⟩ := hLQ_surj
    (fun i => -(((qEquiv i).1.1) ^ 2 + ((qEquiv i).1.2.1) ^ 2 + ((qEquiv i).1.2.2) ^ 2))
  let c_Q : ℚ × ℚ × ℚ := (-w_circ 0 / 2, -w_circ 1 / 2, -w_circ 2 / 2)
  let rSq_Q : ℚ := c_Q.1 ^ 2 + c_Q.2.1 ^ 2 + c_Q.2.2 ^ 2 - w_circ 3
  have h_circ_on_Q (q : ℚ × ℚ × ℚ) (hq : q ∈ Q_Q) :
      (q.1 - c_Q.1) ^ 2 + (q.2.1 - c_Q.2.1) ^ 2 + (q.2.2 - c_Q.2.2) ^ 2 - rSq_Q = 0 := by
    let idx : Fin 4 := qEquiv.symm ⟨q, hq⟩
    have hidx : (qEquiv idx).1 = q := by simp [idx]
    have h0 := congrFun hw_circ idx
    dsimp [L_Q, eval4RatLinear] at h0
    rw [hidx] at h0
    dsimp [c_Q, rSq_Q]
    linarith
  have hr_Q_rat : 0 < rSq_Q := by
    obtain ⟨q1, hq1, q2, hq2, hne⟩ := Finset.one_lt_card.mp (show 1 < Q_Q.card by omega)
    have h1 := h_circ_on_Q q1 hq1
    have h2 := h_circ_on_Q q2 hq2
    by_contra! hr_le
    have hq1_c : q1 = c_Q := by
      have hx : (q1.1 - c_Q.1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (q1.1 - c_Q.1), sq_nonneg (q1.2.1 - c_Q.2.1), sq_nonneg (q1.2.2 - c_Q.2.2)]
      have hy : (q1.2.1 - c_Q.2.1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (q1.1 - c_Q.1), sq_nonneg (q1.2.1 - c_Q.2.1), sq_nonneg (q1.2.2 - c_Q.2.2)]
      have hz : (q1.2.2 - c_Q.2.2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (q1.1 - c_Q.1), sq_nonneg (q1.2.1 - c_Q.2.1), sq_nonneg (q1.2.2 - c_Q.2.2)]
      exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hx))
        (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hy)) (sub_eq_zero.mp (sq_eq_zero_iff.mp hz)))
    have hq2_c : q2 = c_Q := by
      have hx : (q2.1 - c_Q.1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (q2.1 - c_Q.1), sq_nonneg (q2.2.1 - c_Q.2.1), sq_nonneg (q2.2.2 - c_Q.2.2)]
      have hy : (q2.2.1 - c_Q.2.1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (q2.1 - c_Q.1), sq_nonneg (q2.2.1 - c_Q.2.1), sq_nonneg (q2.2.2 - c_Q.2.2)]
      have hz : (q2.2.2 - c_Q.2.2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (q2.1 - c_Q.1), sq_nonneg (q2.2.1 - c_Q.2.1), sq_nonneg (q2.2.2 - c_Q.2.2)]
      exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hx))
        (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hy)) (sub_eq_zero.mp (sq_eq_zero_iff.mp hz)))
    exact hne (hq1_c.trans hq2_c.symm)
  have hr_Q_real : 0 < (rSq_Q : ℝ) := by exact_mod_cast hr_Q_rat
  let B_Q : ContinuousBall3 ℝ := ⟨c_Q.1, c_Q.2.1, c_Q.2.2, rSq_Q, hr_Q_real⟩
  have hBQ_on_Q (q : ℚ × ℚ × ℚ) (hq : q ∈ Q_Q) : ballPower B_Q (ratPt3ToReal q) = 0 := by
    dsimp [B_Q, ballPower, ratPt3ToReal]
    exact_mod_cast h_circ_on_Q q hq
  obtain ⟨u_Q, hu_Q⟩ := hLQ_surj
    (fun i => if (qEquiv i).1 ∈ S_sub_Q then (1 : ℚ) else -1)
  let dc_Q : ℚ × ℚ × ℚ := (u_Q 0 / 2, u_Q 1 / 2, u_Q 2 / 2)
  let drho_Q : ℚ := u_Q 3 + 2 * (dc_Q.1 * c_Q.1 + dc_Q.2.1 * c_Q.2.1 + dc_Q.2.2 * c_Q.2.2)
  have h_sys_on_Q (q : ℚ × ℚ × ℚ) (hq : q ∈ Q_Q) :
      2 * (dc_Q.1 * (q.1 - c_Q.1) + dc_Q.2.1 * (q.2.1 - c_Q.2.1) + dc_Q.2.2 * (q.2.2 - c_Q.2.2)) + drho_Q =
        if q ∈ S_sub_Q then 1 else -1 := by
    let idx : Fin 4 := qEquiv.symm ⟨q, hq⟩
    have hidx : (qEquiv idx).1 = q := by simp [idx]
    have h0 := congrFun hu_Q idx
    dsimp [L_Q, eval4RatLinear] at h0
    rw [hidx] at h0
    have h_alg :
        2 * (dc_Q.1 * (q.1 - c_Q.1) + dc_Q.2.1 * (q.2.1 - c_Q.2.1) + dc_Q.2.2 * (q.2.2 - c_Q.2.2)) + drho_Q =
        q.1 * u_Q 0 + q.2.1 * u_Q 1 + q.2.2 * u_Q 2 + u_Q 3 := by
      dsimp [dc_Q, drho_Q]; ring
    rw [h_alg, h0]
  -- 3. 构造正有理步长上界 η0 ∈ ℚ_{>0}
  let powQ (p : ℚ × ℚ × ℚ) : ℚ :=
    (p.1 - c_Q.1) ^ 2 + (p.2.1 - c_Q.2.1) ^ 2 + (p.2.2 - c_Q.2.2) ^ 2 - rSq_Q
  let linQ (p : ℚ × ℚ × ℚ) : ℚ :=
    2 * (dc_Q.1 * (p.1 - c_Q.1) + dc_Q.2.1 * (p.2.1 - c_Q.2.1) + dc_Q.2.2 * (p.2.2 - c_Q.2.2)) + drho_Q
  have hpowQ_off (p : ℚ × ℚ × ℚ) (hpP : p ∈ P_Q) (hp_notQ : p ∉ Q_Q) : powQ p ≠ 0 := by
    intro hp0
    have hp_real_P : ratPt3ToReal p ∈ P := Finset.mem_image.mpr ⟨p, hpP, rfl⟩
    have hp_real_notQ : ratPt3ToReal p ∉ Q := fun hmem => by
      obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hmem
      exact hp_notQ (hrat_inj heq ▸ hq)
    have h5_sub : insert (ratPt3ToReal p) Q ⊆ P := Finset.insert_subset_iff.mpr ⟨hp_real_P, hQ_sub_P⟩
    have h5_card : (insert (ratPt3ToReal p) Q).card = 5 := by
      rw [Finset.card_insert_of_notMem hp_real_notQ, hQ_card4]
    refine hn5c (insert (ratPt3ToReal p) Q) h5_sub h5_card ⟨B_Q, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxQ
    · dsimp [B_Q, ballPower, ratPt3ToReal]; exact_mod_cast hp0
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hxQ
      exact hBQ_on_Q q hq
  let M_linQ : ℚ := 1 + P_Q.sup' (Finset.card_pos.mp (by omega)) (fun p => |linQ p|)
  have hM_linQ_pos : 0 < M_linQ := by
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (show 0 < P_Q.card by omega)
    have := Finset.le_sup' (fun p => |linQ p|) hp0
    dsimp [M_linQ]; linarith [abs_nonneg (linQ p0)]
  have hex_mQ : ∃ mQ : ℚ, 0 < mQ ∧ ∀ p ∈ P_Q \ Q_Q, mQ ≤ |powQ p| := by
    by_cases hne : (P_Q \ Q_Q).Nonempty
    · refine ⟨(P_Q \ Q_Q).inf' hne (fun p => |powQ p|), ?_, fun p hp => Finset.inf'_le _ hp⟩
      rw [Finset.lt_inf'_iff]
      intro p hp
      obtain ⟨hpP, hp_notQ⟩ := Finset.mem_sdiff.mp hp
      exact abs_pos.mpr (hpowQ_off p hpP hp_notQ)
    · exact ⟨1, by norm_num, fun p hp => False.elim (hne ⟨p, hp⟩)⟩
  obtain ⟨mQ, hmQ_pos, hmQ_le⟩ := hex_mQ
  let η0 : ℚ := min (rSq_Q / (2 * (|drho_Q| + 1))) (mQ / (2 * M_linQ))
  have hη0_pos : 0 < η0 := lt_min (div_pos hr_Q_rat (by positivity)) (div_pos hmQ_pos (by positivity))
  refine ⟨c_Q, rSq_Q, hr_Q_real, dc_Q, drho_Q, η0, hη0_pos, hBQ_on_Q, h_sys_on_Q, ?_⟩
  intro η hη_pos hη_lt
  have hr_pert_rat : 0 < rSq_Q + η * drho_Q + η ^ 2 * (dc_Q.1 ^ 2 + dc_Q.2.1 ^ 2 + dc_Q.2.2 ^ 2) := by
    have h1 : η < rSq_Q / (2 * (|drho_Q| + 1)) := lt_of_lt_of_le hη_lt (min_le_left _ _)
    have hden : (0 : ℚ) < 2 * (|drho_Q| + 1) := by positivity
    have hmul : η * (2 * (|drho_Q| + 1)) < rSq_Q := (lt_div_iff₀ hden).mp h1
    have hdc_nn : (0 : ℚ) ≤ η ^ 2 * (dc_Q.1 ^ 2 + dc_Q.2.1 ^ 2 + dc_Q.2.2 ^ 2) := by positivity
    nlinarith [neg_abs_le drho_Q, abs_nonneg drho_Q]
  have hr_pert_real :
      0 < ((rSq_Q + η * drho_Q + η ^ 2 * (dc_Q.1 ^ 2 + dc_Q.2.1 ^ 2 + dc_Q.2.2 ^ 2) : ℚ) : ℝ) := by
    exact_mod_cast hr_pert_rat
  refine ⟨hr_pert_real, ?_⟩
  intro B_η
  have hBη_pow (p : ℚ × ℚ × ℚ) :
      ballPower B_η (ratPt3ToReal p) = ((powQ p - η * linQ p : ℚ) : ℝ) := by
    dsimp [B_η, ballPower, ratPt3ToReal, powQ, linQ]
    push_cast
    ring
  have hBQ_pow_rat (p : ℚ × ℚ × ℚ) :
      ballPower B_Q (ratPt3ToReal p) = (powQ p : ℝ) := by
    dsimp [B_Q, ballPower, ratPt3ToReal, powQ]
    push_cast
    ring
  ext x
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, ball_contains_iff_ballPower_neg]
  constructor
  · rintro ⟨⟨p, hpP, rfl⟩, hneg⟩
    rw [hBη_pow p] at hneg
    have hneg_q : powQ p - η * linQ p < 0 := by exact_mod_cast hneg
    by_cases hpQ : p ∈ Q_Q
    · right
      have hp0 : powQ p = 0 := h_circ_on_Q p hpQ
      have hsys := h_sys_on_Q p hpQ
      change linQ p = _ at hsys
      rw [hp0, hsys] at hneg_q
      have hpS : p ∈ S_sub_Q := by
        by_contra hnot
        simp [hnot] at hneg_q
        linarith
      exact ⟨p, hpS, rfl⟩
    · left
      refine ⟨⟨p, hpP, rfl⟩, ?_⟩
      rw [hBQ_pow_rat p]
      have h_abs : mQ ≤ |powQ p| := hmQ_le p (Finset.mem_sdiff.mpr ⟨hpP, hpQ⟩)
      have h_lin : |linQ p| < M_linQ := by
        have := Finset.le_sup' (fun z => |linQ z|) hpP
        dsimp [M_linQ]; linarith
      have hη_lt2 : η < mQ / (2 * M_linQ) := lt_of_lt_of_le hη_lt (min_le_right _ _)
      have h_small : η * |linQ p| < mQ := by
        have h1 : η * |linQ p| ≤ (mQ / (2 * M_linQ)) * M_linQ :=
          mul_le_mul hη_lt2.le h_lin.le (abs_nonneg _) (by positivity)
        have h2 : (mQ / (2 * M_linQ)) * M_linQ = mQ / 2 := by field_simp [hM_linQ_pos.ne']
        linarith
      have hpow_neg : powQ p < 0 := by
        by_contra! hge0
        rw [abs_of_nonneg hge0] at h_abs
        nlinarith [le_abs_self (linQ p)]
      exact_mod_cast hpow_neg
  · rintro (⟨⟨p, hpP, rfl⟩, hneg⟩ | ⟨p, hpS, rfl⟩)
    · refine ⟨⟨p, hpP, rfl⟩, ?_⟩
      rw [hBQ_pow_rat p] at hneg
      have hpow_neg : powQ p < 0 := by exact_mod_cast hneg
      have hp_notQ : p ∉ Q_Q := fun hq => by linarith [h_circ_on_Q p hq]
      have h_abs : mQ ≤ |powQ p| := hmQ_le p (Finset.mem_sdiff.mpr ⟨hpP, hp_notQ⟩)
      rw [abs_of_neg hpow_neg] at h_abs
      have h_lin : |linQ p| < M_linQ := by
        have := Finset.le_sup' (fun z => |linQ z|) hpP
        dsimp [M_linQ]; linarith
      have hη_lt2 : η < mQ / (2 * M_linQ) := lt_of_lt_of_le hη_lt (min_le_right _ _)
      have h_small : η * |linQ p| < mQ := by
        have h1 : η * |linQ p| ≤ (mQ / (2 * M_linQ)) * M_linQ :=
          mul_le_mul hη_lt2.le h_lin.le (abs_nonneg _) (by positivity)
        have h2 : (mQ / (2 * M_linQ)) * M_linQ = mQ / 2 := by field_simp [hM_linQ_pos.ne']
        linarith
      rw [hBη_pow p]
      have h_res : powQ p - η * linQ p < 0 := by nlinarith [neg_abs_le (linQ p)]
      exact_mod_cast h_res
    · have hpQ : p ∈ Q_Q := hS_sub hpS
      refine ⟨⟨p, hQP hpQ, rfl⟩, ?_⟩
      rw [hBη_pow p]
      have hp0 : powQ p = 0 := h_circ_on_Q p hpQ
      have hsys := h_sys_on_Q p hpQ
      change linQ p = _ at hsys
      have h_res : powQ p - η * linQ p < 0 := by
        rw [hp0, hsys]; simp [hpS, hη_pos]
      exact_mod_cast h_res

end
end EpsNets3D
