/-
  矩形、轴平行开椭圆和三维有界开球的共同前缀构造及有限概率证明。
  double_log_with_multiplesF 在任意线性有序域上给出互异点见证与任意整数倍的样本规模。
  实数全尺度插值、自然对数以及 Filter.liminf 在 analysis 子工程中证明。
-/
module

public import EpsNets3D.SaddleAndCantor
public import EpsNets3D.RealSpaceAndR3Universal
public import EpsNets3D.GaussianAndSeparations

@[expose] public section

namespace EpsNets3D

attribute [local instance] Classical.propDecidable

/-! ### 1. Part A：大基数 `q`-元康托尔前缀条带与单一三维点集有界开球同时实现定理 -/

/-- 基数 `B` 下的高位优先（MSB）纯整数编码：`∑_{s=0}^{m-1} row(s) * B^{m-1-s}` -/
def intCode (B : Int) (row : Nat → Nat) : Nat → Int
  | 0 => 0
  | k + 1 => intCode B row k * B + (row k : Int)

/-- 缩放 `4 * n` 倍的子串编码：从位置 `start` 起连续读取 `len` 位 -/
def evalSliceInt (n B : Int) (row : Nat → Nat) (start : Nat) : Nat → Int
  | 0 => 0
  | len + 1 => evalSliceInt n B row start len * B + (row (start + len) : Int) * (4 * n)

theorem evalSliceInt_eq_mul_intCode (n B : Int) (row : Nat → Nat) (m : Nat) :
    evalSliceInt n B row 0 m = (4 * n) * intCode B row m := by
  induction m with
  | zero => simp [evalSliceInt, intCode]
  | succ k ih =>
    simp only [evalSliceInt, intCode, Nat.zero_add]
    rw [ih]
    grind

theorem evalSliceInt_split (n B : Int) (row : Nat → Nat) (m : Nat) :
    ∀ rem : Nat,
      evalSliceInt n B row 0 (m + rem) =
        evalSliceInt n B row 0 m * (B ^ rem) + evalSliceInt n B row m rem := by
  intro rem
  induction rem with
  | zero => simp [evalSliceInt]
  | succ r ih =>
    have h_add : m + (r + 1) = (m + r) + 1 := by omega
    rw [h_add]
    simp only [evalSliceInt, Int.pow_succ]
    rw [ih]
    grind

theorem evalSliceInt_congr (n B : Int) (r1 r2 : Nat → Nat) (start len : Nat)
    (h_eq : ∀ k < len, r1 (start + k) = r2 (start + k)) :
    evalSliceInt n B r1 start len = evalSliceInt n B r2 start len := by
  induction len with
  | zero => rfl
  | succ k ih =>
    simp only [evalSliceInt]
    rw [ih (fun j hj => h_eq j (by omega)), h_eq k (by omega)]

/-- 基数 `B ≥ 2` 时，`{0..B-1}^m` 上的 `intCode B` 严格单射 -/
theorem intCode_inj_on_prefix (B : Int) (hB : 2 ≤ B) (r1 r2 : Nat → Nat) :
    ∀ (m : Nat),
      (∀ s < m, (r1 s : Int) < B) →
      (∀ s < m, (r2 s : Int) < B) →
      intCode B r1 m = intCode B r2 m →
      ∀ s < m, r1 s = r2 s := by
  intro m
  induction m with
  | zero => intro _ _ _ _ hs; omega
  | succ k ih =>
    intro h1 h2 heq
    simp only [intCode] at heq
    have hd1 : (r1 k : Int) < B := h1 k (by omega)
    have hd2 : (r2 k : Int) < B := h2 k (by omega)
    have hc_eq : intCode B r1 k = intCode B r2 k := by
      by_cases hlt : intCode B r1 k < intCode B r2 k
      · exfalso
        have hdiff : 1 ≤ intCode B r2 k - intCode B r1 k := by omega
        have hmul : 1 * B ≤ (intCode B r2 k - intCode B r1 k) * B :=
          Int.mul_le_mul_of_nonneg_right hdiff (by omega)
        have hsub : (intCode B r2 k - intCode B r1 k) * B = (r1 k : Int) - (r2 k : Int) := by grind
        omega
      · by_cases hgt : intCode B r2 k < intCode B r1 k
        · exfalso
          have hdiff : 1 ≤ intCode B r1 k - intCode B r2 k := by omega
          have hmul : 1 * B ≤ (intCode B r1 k - intCode B r2 k) * B :=
            Int.mul_le_mul_of_nonneg_right hdiff (by omega)
          have hsub : (intCode B r1 k - intCode B r2 k) * B = (r2 k : Int) - (r1 k : Int) := by grind
          omega
        · omega
    have hrk : r1 k = r2 k := by rw [hc_eq] at heq; omega
    intro s hs
    by_cases hsk : s = k
    · subst hsk; exact hrk
    · exact ih (fun j hj => h1 j (by omega)) (fun j hj => h2 j (by omega)) hc_eq s (by omega)

theorem int_pow_ge_one (B : Int) (hB : 1 ≤ B) : ∀ k : Nat, 1 ≤ B ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    have ih := int_pow_ge_one B hB k
    have hm : 1 * 1 ≤ (B ^ k) * B := Int.mul_le_mul ih hB (by omega) (by omega)
    omega

theorem int_pow_mono_exp (B : Int) (hB : 1 ≤ B) {a b : Nat} (hab : a ≤ b) : B ^ a ≤ B ^ b := by
  induction hab with
  | refl => omega
  | @step k _ ih =>
    rw [Int.pow_succ]
    have _hk1 := int_pow_ge_one B hB k
    have hm : (B ^ k) * 1 ≤ (B ^ k) * B := Int.mul_le_mul_of_nonneg_left hB (by omega)
    omega

/-- `B = 4 * q * n + 2` 时，任何合法 `len` 位子串的值严格落在 `[0, B^len - 1]` 内 -/
theorem evalSliceInt_bounds (q n : Int) (hq : 2 ≤ q) (hn : 2 ≤ n)
    (row : Nat → Nat) (start len : Nat)
    (h_valid : ∀ k < len, (row (start + k) : Int) < q) :
    let B := 4 * q * n + 2
    0 ≤ evalSliceInt n B row start len ∧ evalSliceInt n B row start len ≤ B ^ len - 1 := by
  intro B
  have h4qn : 16 ≤ 4 * q * n := by
    have h1 : 4 ≤ q * n := by have := Int.mul_le_mul hq hn (by omega) (by omega); omega
    grind
  have _hB_ge : 18 ≤ B := by dsimp [B]; omega
  induction len with
  | zero => simp [evalSliceInt]
  | succ k ih =>
    obtain ⟨ih_lo, ih_hi⟩ := ih (fun j hj => h_valid j (by omega))
    have hdk : (row (start + k) : Int) ≤ q - 1 := by have := h_valid k (by omega); omega
    simp only [evalSliceInt, Int.pow_succ]
    have _h_lo1 : 0 ≤ evalSliceInt n B row start k * B := Int.mul_nonneg ih_lo (by omega)
    have _h_lo2 : 0 ≤ (row (start + k) : Int) * (4 * n) := Int.mul_nonneg (by omega) (by omega)
    have _h_hi1 : evalSliceInt n B row start k * B ≤ (B ^ k - 1) * B :=
      Int.mul_le_mul_of_nonneg_right ih_hi (by omega)
    have _h_hi2 : (row (start + k) : Int) * (4 * n) ≤ (q - 1) * (4 * n) :=
      Int.mul_le_mul_of_nonneg_right hdk (by omega)
    have _h_gap : (B ^ k - 1) * B + (q - 1) * (4 * n) = B ^ k * B - 4 * n - 2 := by
      dsimp [B]; grind
    exact ⟨by omega, by omega⟩

/-- 前缀精确二分引理：匹配前缀时 `0 ≤ X - A0 ≤ W`，失配前缀时 `4 * n * W < |2 * X - (2 * A0 + W)|` -/
theorem evalSliceInt_prefix_dichotomy (q n T m : Nat)
    (hq : 2 ≤ q) (hn : 2 ≤ n) (_hm1 : 1 ≤ m) (hmT : m ≤ T)
    (row pref : Nat → Nat)
    (h_row : ∀ s < T, row s < q)
    (h_pref : ∀ s < m, pref s < q) :
    let nI : Int := (n : Int)
    let B : Int := 4 * (q : Int) * nI + 2
    let W : Int := B ^ (T - m)
    let A0 : Int := evalSliceInt nI B pref 0 m * W
    let X : Int := evalSliceInt nI B row 0 T
    ((0 ≤ X - A0 ∧ X - A0 ≤ W) ∨ (4 * nI * W < absInt (2 * X - (2 * A0 + W)))) ∧
    ((0 ≤ X - A0 ∧ X - A0 ≤ W) ↔ (∀ s < m, row s = pref s)) := by
  let nI : Int := (n : Int)
  let qI : Int := (q : Int)
  let B : Int := 4 * qI * nI + 2
  have h4qn : 16 ≤ 4 * qI * nI := by
    have h1 : 4 ≤ qI * nI := by
      have := Int.mul_le_mul (show 2 ≤ qI by omega) (show 2 ≤ nI by omega) (by omega) (by omega); omega
    grind
  have hB2 : 2 ≤ B := by dsimp [B]; omega
  have _hqB : qI < B := by
    have : qI * 1 ≤ qI * (4 * nI) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    dsimp [B]; grind
  let W : Int := B ^ (T - m)
  have hW1 : 1 ≤ W := int_pow_ge_one B (by omega) (T - m)
  let A0 : Int := evalSliceInt nI B pref 0 m * W
  let X : Int := evalSliceInt nI B row 0 T
  have hT_eq : T = m + (T - m) := by omega
  have hX_split : X = evalSliceInt nI B row 0 m * W + evalSliceInt nI B row m (T - m) := by
    dsimp [X, W]; conv => lhs; rw [hT_eq]
    exact evalSliceInt_split nI B row m (T - m)
  obtain ⟨hsuf_lo, hsuf_hi⟩ := evalSliceInt_bounds qI nI (by omega) (by omega) row m (T - m)
    (fun k hk => by have := h_row (m + k) (by omega); omega)
  dsimp only at hsuf_lo hsuf_hi ⊢
  change (0 ≤ evalSliceInt nI B row m (T - m)) at hsuf_lo
  change (evalSliceInt nI B row m (T - m) ≤ W - 1) at hsuf_hi
  by_cases h_match : ∀ s < m, row s = pref s
  · have h_eq_pref : evalSliceInt nI B row 0 m = evalSliceInt nI B pref 0 m :=
      evalSliceInt_congr nI B row pref 0 m (fun k hk => by simp [h_match k hk])
    have _h_diff : X - A0 = evalSliceInt nI B row m (T - m) := by
      dsimp [A0]; rw [hX_split, h_eq_pref]; omega
    have h_in : 0 ≤ X - A0 ∧ X - A0 ≤ W := by omega
    exact ⟨Or.inl h_in, ⟨fun _ => h_match, fun _ => h_in⟩⟩
  · have _hc_ne : intCode B row m ≠ intCode B pref m := fun hc_eq =>
      h_match (intCode_inj_on_prefix B hB2 row pref m
        (fun s hs => by have := h_row s (by omega); omega)
        (fun s hs => by have := h_pref s hs; omega) hc_eq)
    have he1 := evalSliceInt_eq_mul_intCode nI B row m
    have he2 := evalSliceInt_eq_mul_intCode nI B pref m
    have h_2W_le_4nW : 2 * W ≤ 4 * nI * W := by
      have : 2 * W ≤ (4 * nI) * W := Int.mul_le_mul_of_nonneg_right (by dsimp [nI]; omega) (by omega)
      omega
    have h_lin_gt : ∀ (w m4 dxa : Int), 1 ≤ w → 2 * w ≤ m4 → m4 ≤ dxa →
        0 ≤ 2 * dxa - w ∧ m4 < 2 * dxa - w := by
      intros; omega
    have h_lin_lt : ∀ (w m4 dxa : Int), 1 ≤ w → 2 * w ≤ m4 → dxa ≤ -m4 + (w - 1) →
        ¬ (0 ≤ 2 * dxa - w) ∧ m4 < -(2 * dxa - w) := by
      intros; omega
    have h_far : 4 * nI * W < absInt (2 * X - (2 * A0 + W)) := by
      have h_lin_id : 2 * X - (2 * A0 + W) = 2 * (X - A0) - W := by grind
      rw [h_lin_id]
      unfold absInt
      by_cases h_gt : intCode B pref m < intCode B row m
      · have h_c_ge1 : 1 ≤ intCode B row m - intCode B pref m := by omega
        have h_p_ge : 4 * nI * 1 ≤ (4 * nI) * (intCode B row m - intCode B pref m) :=
          Int.mul_le_mul_of_nonneg_left h_c_ge1 (by dsimp [nI]; omega)
        have h_w_ge : (4 * nI) * W ≤ (evalSliceInt nI B row 0 m - evalSliceInt nI B pref 0 m) * W := by
          have : 4 * nI ≤ evalSliceInt nI B row 0 m - evalSliceInt nI B pref 0 m := by rw [he1, he2]; grind
          exact Int.mul_le_mul_of_nonneg_right this (by omega)
        have h_x_a0 : 4 * nI * W ≤ X - A0 := by
          have h_sub : X - A0 = (evalSliceInt nI B row 0 m - evalSliceInt nI B pref 0 m) * W +
                                evalSliceInt nI B row m (T - m) := by dsimp [A0]; rw [hX_split]; grind
          omega
        obtain ⟨h_pos, h_strict⟩ := h_lin_gt W (4 * nI * W) (X - A0) hW1 h_2W_le_4nW h_x_a0
        simp only [h_pos, ↓reduceIte]; exact h_strict
      · have _h_lt : intCode B row m < intCode B pref m := by omega
        have h_c_ge1 : 1 ≤ intCode B pref m - intCode B row m := by omega
        have h_p_ge : 4 * nI * 1 ≤ (4 * nI) * (intCode B pref m - intCode B row m) :=
          Int.mul_le_mul_of_nonneg_left h_c_ge1 (by dsimp [nI]; omega)
        have h_w_ge : (4 * nI) * W ≤ (evalSliceInt nI B pref 0 m - evalSliceInt nI B row 0 m) * W := by
          have : 4 * nI ≤ evalSliceInt nI B pref 0 m - evalSliceInt nI B row 0 m := by rw [he1, he2]; grind
          exact Int.mul_le_mul_of_nonneg_right this (by omega)
        have h_a0_x : X - A0 ≤ -(4 * nI * W) + (W - 1) := by
          have h_sub : A0 - X = (evalSliceInt nI B pref 0 m - evalSliceInt nI B row 0 m) * W -
                                evalSliceInt nI B row m (T - m) := by dsimp [A0]; rw [hX_split]; grind
          omega
        obtain ⟨h_neg, h_strict⟩ := h_lin_lt W (4 * nI * W) (X - A0) hW1 h_2W_le_4nW h_a0_x
        simp only [h_neg, ↓reduceIte]; exact h_strict
    have h_contra_pos : ∀ (w m4 x a0 : Int), 1 ≤ w → 2 * w ≤ m4 → 0 ≤ x - a0 → x - a0 ≤ w →
        m4 < 2 * x - (2 * a0 + w) → False := by intros; omega
    have h_contra_neg : ∀ (w m4 x a0 : Int), 1 ≤ w → 2 * w ≤ m4 → 0 ≤ x - a0 → x - a0 ≤ w →
        m4 < -(2 * x - (2 * a0 + w)) → False := by intros; omega
    refine ⟨Or.inr h_far, ⟨fun ⟨h_in_lo, h_in_hi⟩ => False.elim ?_, fun h_m => False.elim (h_match h_m)⟩⟩
    unfold absInt at h_far
    by_cases hs : 0 ≤ 2 * X - (2 * A0 + W)
    · simp only [hs, ↓reduceIte] at h_far
      exact h_contra_pos W (4 * nI * W) X A0 hW1 h_2W_le_4nW h_in_lo h_in_hi h_far
    · simp only [hs, ↓reduceIte] at h_far
      exact h_contra_neg W (4 * nI * W) X A0 hW1 h_2W_le_4nW h_in_lo h_in_hi h_far

/-- 连续域 `F` 上的共同鞍面三维球代数恒等式（纯 `F` 顶层引理，零 `Fin` 变量） -/
theorem saddle_ball_dist_sub_rSq_id {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (x y cx cy A2 B2 K H : F)
    (_hK : (0 : F) < K) (_hH : (0 : F) < H) (_h_sum : A2 + B2 = K) :
    let aF := B2 / K
    let cF := A2 / K
    let bx := 2 * aF * cx
    let byF := 2 * cF * cy
    let bz := H * (cF - aF) / 2
    let rSq := bx * bx + byF * byF + bz * bz - 2 * aF * (cx * cx) - 2 * cF * (cy * cy) + (2 * A2 * B2 - 1) / K
    let z := (x * x - y * y) / H
    (x - bx) * (x - bx) + (y - byF) * (y - byF) + (z - bz) * (z - bz) - rSq =
      (2 * (B2 * ((x - cx) * (x - cx)) + A2 * ((y - cy) * (y - cy)) - A2 * B2) + 1) / K + z * z := by
  have _h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  dsimp only
  grind

/-- 鞍面微扰符号保持纯域引理 -/
theorem saddle_perturbation_sign_F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (fF dF K H : F)
    (hK : (0 : F) < K) (hH : (0 : F) < H)
    (_h_small : (dF * dF) * K < H * H) :
    (fF ≤ -1 → fF / K + (dF / H) * (dF / H) < 0) ∧
    (1 ≤ fF → (0 : F) < fF / K + (dF / H) * (dF / H)) := by
  have _h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hH2 : (0 : F) < H * H := mul_pos_F hH hH
  have hKH2 : (0 : F) < K * (H * H) := mul_pos_F hK hH2
  refine ⟨?_, ?_⟩
  · intro _hf_neg
    apply lt_of_mul_lt_mul_right_pos_F hKH2
    have h_id : (fF / K + (dF / H) * (dF / H)) * (K * (H * H)) = fF * (H * H) + (dF * dF) * K := by grind
    have h_zero : (0 : F) * (K * (H * H)) = 0 := by grind
    rw [h_id, h_zero]
    have _hp := mul_nonneg_F (show (0 : F) ≤ -1 - fF by grind) (show (0 : F) ≤ H * H by grind)
    grind
  · intro _hf_pos
    have _h_fK : (0 : F) < fF / K := div_pos_F (by grind) hK
    have _h_sq : (0 : F) ≤ (dF / H) * (dF / H) := sq_nonneg_F (dF / H)
    grind

/-- 给定四条严格边界的有界轴平行开矩形。 -/
structure AxisBox (F : Type) [LT F] where
  xl : F
  xh : F
  yl : F
  yh : F
  hx : xl < xh
  hy : yl < yh

def AxisBox.contains {F : Type} [LT F] (A : AxisBox F) (p : F × F) : Prop :=
  A.xl < p.1 ∧ p.1 < A.xh ∧ A.yl < p.2 ∧ p.2 < A.yh

private theorem zCast_strict_iff {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (a b : Int) : (zCast a : F) < zCast b ↔ a < b := by
  constructor
  · intro h; exact Classical.byContradiction fun hn => by
      have hle := zCast_le_of_le (F:=F) (show b ≤ a by omega); grind
  · exact zCast_lt_of_lt

/-- **定理 32.2b Part A（单一三维点集同时精确实现全部 `q`-元康托尔前缀条带定理）** -/
theorem all_qary_strips_realized_by_3d_ballsF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q n T : Nat) (hq : 2 ≤ q) (hn : 2 ≤ n) (_hT : 1 ≤ T)
    (D : Nat → Nat → Nat) (hD : ∀ i < n, ∀ s < T, D i s < q) :
    ∃ (P2 : Fin n → F × F) (P3 : Fin n → F × F × F),
      (∀ i j, P2 i = P2 j → i = j) ∧ (∀ i j, P3 i = P3 j → i = j) ∧
      ∀ (m : Nat) (pref : Nat → Nat) (v z : Nat),
        1 ≤ m → m ≤ T → (∀ s < m, pref s < q) → 1 ≤ v → v ≤ z → z ≤ n →
        (∃ E : AxisBox F,
          ∀ i : Fin n, E.contains (P2 i) ↔ ((∀ s < m, D i.1 s = pref s) ∧ (v ≤ i.1 + 1 ∧ i.1 + 1 ≤ z))) ∧
        (∃ E : ContinuousAxisEllipse2 F,
          ∀ i : Fin n, E.contains (P2 i) ↔ ((∀ s < m, D i.1 s = pref s) ∧ (v ≤ i.1 + 1 ∧ i.1 + 1 ≤ z))) ∧
        (∃ B : ContinuousBall3 F,
          ∀ i : Fin n, B.contains (P3 i) ↔ ((∀ s < m, D i.1 s = pref s) ∧ (v ≤ i.1 + 1 ∧ i.1 + 1 ≤ z))) := by
  have _h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  let nI : Int := (n : Int)
  let qI : Int := (q : Int)
  let B_base : Int := 4 * qI * nI + 2
  have h4qn : 16 ≤ 4 * qI * nI := by
    have h1 : 4 ≤ qI * nI := by
      have := Int.mul_le_mul (show 2 ≤ qI by omega) (show 2 ≤ nI by omega) (by omega) (by omega); omega
    grind
  have hB1 : 1 ≤ B_base := by dsimp [B_base]; omega
  have hBT1 : 1 ≤ B_base ^ T := int_pow_ge_one B_base hB1 T
  let BT : Int := B_base ^ T
  let Kmax : Int := 17 * nI * nI * (BT * BT) + 2
  let Mxy : Int := 4 * (BT * BT) + 4 * nI * nI + 2
  let H : Int := Kmax * Mxy
  have _hKmax_pos : 2 ≤ Kmax := by
    have : 0 ≤ 17 * nI * nI * (BT * BT) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (sq_nonneg_int BT)
    dsimp [Kmax]; omega
  have _hMxy_pos : 2 ≤ Mxy := by
    have _h1' : 0 ≤ 4 * (BT * BT) := Int.mul_nonneg (by omega) (sq_nonneg_int BT)
    have _h2' : 0 ≤ 4 * nI * nI := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    dsimp [Mxy]; omega
  have hH_pos : 0 < H := Int.mul_pos (by omega) (by omega)
  let HF : F := zCast H
  have hHF_pos : (0 : F) < HF := zCast_pos_of_pos hH_pos
  let x2Of (i : Fin n) : Int := 2 * evalSliceInt nI B_base (D i.1) 0 T
  let y2Of (i : Fin n) : Int := 2 * ((i.1 : Int) + 1)
  let P2 : Fin n → F × F := fun i => (zCast (x2Of i), zCast (y2Of i))
  let P3 : Fin n → F × F × F := fun i =>
    let x2 := x2Of i; let y2 := y2Of i
    (zCast x2, zCast y2, zCast (x2 * x2 - y2 * y2) / HF)
  have hY (i j : Fin n) (h : (zCast (y2Of i) : F) = zCast (y2Of j)) : i = j := by
    apply Fin.ext
    by_cases hlt : i.val < j.val
    · have ht := zCast_lt_of_lt (F := F) (show y2Of i < y2Of j by dsimp [y2Of]; omega)
      grind
    · by_cases hgt : j.val < i.val
      · have ht := zCast_lt_of_lt (F := F) (show y2Of j < y2Of i by dsimp [y2Of]; omega)
        grind
      · omega
  refine ⟨P2, P3, fun i j h => hY i j (congrArg Prod.snd h),
    fun i j h => hY i j (congrArg (fun z => z.2.1) h), ?_⟩
  intro m pref v z hm1 hmT h_pref hv1 hvz hzn
  let W : Int := B_base ^ (T - m)
  have hW1 : 1 ≤ W := int_pow_ge_one B_base hB1 (T - m)
  have hW_le_BT : W ≤ BT := int_pow_mono_exp B_base hB1 (by omega : T - m ≤ T)
  let A0 : Int := evalSliceInt nI B_base pref 0 m * W
  let cx2 : Int := 2 * A0 + W
  let cy2 : Int := (v : Int) + (z : Int)
  let ax2 : Int := 4 * nI * W
  let by2 : Int := (z : Int) - (v : Int) + 1
  have hax_pos : 0 < ax2 := Int.mul_pos (by omega) (by omega)
  have hby_pos : 0 < by2 := by dsimp [by2]; omega
  let A2 : Int := ax2 * ax2
  let B2 : Int := by2 * by2
  let K : Int := A2 + B2
  have hA2_pos : 1 ≤ A2 := by have := Int.mul_le_mul hax_pos hax_pos (by omega) (by omega); omega
  have hB2_pos : 1 ≤ B2 := by have := Int.mul_le_mul hby_pos hby_pos (by omega) (by omega); omega
  have hK_pos : 0 < K := by dsimp [K]; omega
  have _hK_lt_Kmax : K < Kmax := by
    have hax_le : ax2 ≤ 4 * nI * BT := Int.mul_le_mul_of_nonneg_left hW_le_BT (by omega)
    have _hA2_le : A2 ≤ (4 * nI * BT) * (4 * nI * BT) :=
      Int.mul_le_mul hax_le hax_le (by omega) (by omega)
    have hby_le : by2 ≤ nI := by dsimp [by2, nI]; omega
    have _hB2_le : B2 ≤ nI * nI := Int.mul_le_mul hby_le hby_le (by omega) (by omega)
    have hBT2_ge1 : 1 ≤ BT * BT := Int.mul_le_mul hBT1 hBT1 (by omega) (by omega)
    have _hn2_le : nI * nI * 1 ≤ (nI * nI) * (BT * BT) :=
      Int.mul_le_mul_of_nonneg_left hBT2_ge1 (sq_nonneg_int nI)
    dsimp [K, Kmax]; grind
  have h_quartic_bound : ∀ x y : Int, 0 ≤ x → x ≤ 2 * BT → 0 ≤ y → y ≤ 2 * nI →
      ((x * x - y * y) * (x * x - y * y)) * K < H * H := by
    intro x y hx0 hx_hi hy0 hy_hi
    have _hx2 : x * x ≤ 4 * (BT * BT) := by
      have := Int.mul_le_mul hx_hi hx_hi hx0 (by omega); grind
    have _hy2 : y * y ≤ 4 * nI * nI := by
      have := Int.mul_le_mul hy_hi hy_hi hy0 (by omega); grind
    have _hx2_0 : 0 ≤ x * x := sq_nonneg_int x
    have _hy2_0 : 0 ≤ y * y := sq_nonneg_int y
    have h_abs_lt : (x * x - y * y) * (x * x - y * y) ≤ (Mxy - 1) * (Mxy - 1) := by
      have _h_lo : -(Mxy - 1) ≤ x * x - y * y := by dsimp [Mxy]; omega
      have _h_hi : x * x - y * y ≤ Mxy - 1 := by dsimp [Mxy]; omega
      have _hp := Int.mul_nonneg (show 0 ≤ (Mxy - 1) - (x * x - y * y) by omega)
                                 (show 0 ≤ (Mxy - 1) + (x * x - y * y) by omega)
      grind
    have hM2_lt : (Mxy - 1) * (Mxy - 1) < Mxy * Mxy := by
      have : (Mxy - 1) * (Mxy - 1) = Mxy * Mxy - (2 * Mxy - 1) := by grind
      omega
    have hK_lt_sq : K ≤ Kmax * Kmax := by
      have _hk1 : Kmax * 1 ≤ Kmax * Kmax := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have _hp1 : ((x * x - y * y) * (x * x - y * y)) * K ≤ ((Mxy - 1) * (Mxy - 1)) * (Kmax * Kmax) :=
      Int.mul_le_mul h_abs_lt hK_lt_sq (by omega) (sq_nonneg_int (Mxy - 1))
    have _hp2 : ((Mxy - 1) * (Mxy - 1)) * (Kmax * Kmax) < (Mxy * Mxy) * (Kmax * Kmax) :=
      Int.mul_lt_mul_of_pos_right hM2_lt (Int.mul_pos (by omega) (by omega))
    have _hH2_eq : (Mxy * Mxy) * (Kmax * Kmax) = H * H := by dsimp [H]; grind
    omega
  let E2 : ContinuousAxisEllipse2 F :=
    { al := zCast B2
      bt := zCast A2
      cx := zCast cx2
      cy := zCast cy2
      rSq := zCast (A2 * B2)
      al_pos := zCast_pos_of_pos (by omega)
      bt_pos := zCast_pos_of_pos (by omega)
      rSq_pos := zCast_pos_of_pos (Int.mul_pos (by omega) (by omega)) }
  have hE2_ok : ∀ i : Fin n,
      E2.contains (P2 i) ↔ ((∀ s < m, D i.1 s = pref s) ∧ (v ≤ i.1 + 1 ∧ i.1 + 1 ≤ z)) := by
    intro i
    obtain ⟨h_dich, h_pref_iff⟩ := evalSliceInt_prefix_dichotomy q n T m hq hn hm1 hmT (D i.1) pref
      (fun s hs => hD i.1 i.2 s hs) h_pref
    have h_strip := cantor_strip_ellipse_iff nI W A0
      (evalSliceInt nI B_base (D i.1) 0 T) ((i.1 : Int) + 1) (v : Int) (z : Int)
      (by dsimp [nI]; omega) hW1 (by omega) (by omega) (by dsimp [nI]; omega) h_dich
    dsimp only at h_strip
    unfold ContinuousAxisEllipse2.contains
    dsimp only [E2, P2, x2Of, y2Of, cx2, cy2, A2, B2, ax2, by2]
    let eI : Int := evalSliceInt nI B_base (D i.1) 0 T
    let iI : Int := (i.1 : Int)
    let lhsI : Int :=
      (2 * eI - (2 * A0 + W)) * (2 * eI - (2 * A0 + W)) * (((z : Int) - (v : Int) + 1) * ((z : Int) - (v : Int) + 1)) +
      (2 * (iI + 1) - ((v : Int) + (z : Int))) * (2 * (iI + 1) - ((v : Int) + (z : Int))) *
      ((4 * nI * W) * (4 * nI * W))
    let rhsI : Int := ((4 * nI * W) * (4 * nI * W)) * (((z : Int) - (v : Int) + 1) * ((z : Int) - (v : Int) + 1))
    have h_cast_eq :
        zCast (((z : Int) - (v : Int) + 1) * ((z : Int) - (v : Int) + 1)) *
          ((zCast (2 * eI) - zCast (2 * A0 + W)) * (zCast (2 * eI) - zCast (2 * A0 + W))) +
        zCast ((4 * nI * W) * (4 * nI * W)) *
          ((zCast (2 * (iI + 1)) - zCast ((v : Int) + (z : Int))) *
           (zCast (2 * (iI + 1)) - zCast ((v : Int) + (z : Int)))) =
        (zCast lhsI : F) := by
      have h_gen : ∀ a b c d e f : Int,
          (zCast (c * c) : F) * ((zCast (2 * a) - zCast b) * (zCast (2 * a) - zCast b)) +
          zCast (f * f) * ((zCast (2 * (d + 1)) - zCast e) * (zCast (2 * (d + 1)) - zCast e)) =
          zCast ((2 * a - b) * (2 * a - b) * (c * c) + (2 * (d + 1) - e) * (2 * (d + 1) - e) * (f * f)) := by
        intros; unfold zCast; grind
      exact h_gen eI (2 * A0 + W) ((z : Int) - (v : Int) + 1) iI ((v : Int) + (z : Int)) (4 * nI * W)
    rw [h_cast_eq]
    have h_int_lt_iff : ((zCast lhsI : F) < zCast rhsI) ↔ (lhsI < rhsI) := by
      constructor
      · intro hltF
        exact Classical.byContradiction fun hge => by
          have hleF := zCast_le_of_le (F := F) (show rhsI ≤ lhsI by omega)
          have h_not : ¬ ((zCast lhsI : F) < zCast rhsI) := by
            clear hD h_pref h_dich h_pref_iff h_strip h_quartic_bound hltF h_cast_eq
            exact fun h1 => by
              have : ∀ a b : F, b ≤ a → a < b → False := fun a b hba hab => by grind
              exact this _ _ hleF h1
          exact h_not hltF
      · exact zCast_lt_of_lt
    rw [h_int_lt_iff]
    change (lhsI < rhsI) ↔ _ at h_strip ⊢
    rw [h_strip, h_pref_iff]
    have hy_iff : ((v : Int) ≤ (i.1 : Int) + 1 ∧ (i.1 : Int) + 1 ≤ (z : Int)) ↔ (v ≤ i.1 + 1 ∧ i.1 + 1 ≤ z) := by omega
    rw [hy_iff]
  let KF : F := zCast K
  have hKF_pos : (0 : F) < KF := zCast_pos_of_pos hK_pos
  let A2F : F := zCast A2
  let B2F : F := zCast B2
  have hAB_K : A2F + B2F = KF := by
    dsimp [A2F, B2F, KF, K]; clear hD h_pref h_quartic_bound hE2_ok; unfold zCast; grind
  let aF : F := B2F / KF
  let cF : F := A2F / KF
  let bx : F := 2 * aF * zCast cx2
  let byF : F := 2 * cF * zCast cy2
  let bz : F := HF * (cF - aF) / 2
  let rSq : F := bx * bx + byF * byF + bz * bz - 2 * aF * (zCast cx2 * zCast cx2) -
                 2 * cF * (zCast cy2 * zCast cy2) + (2 * A2F * B2F - 1) / KF
  have hrSq_pos : (0 : F) < rSq := by
    obtain ⟨h_p_lo, h_p_hi⟩ := evalSliceInt_bounds qI nI (by omega) (by omega) pref 0 m
      (fun k hk => by rw [Nat.zero_add]; exact Int.ofNat_lt.mpr (h_pref k hk))
    have _hA0_lo : 0 ≤ A0 := Int.mul_nonneg h_p_lo (by omega)
    have _hA0_hi : A0 ≤ BT - W := by
      have _hm1' : evalSliceInt nI B_base pref 0 m * W ≤ (B_base ^ m - 1) * W :=
        Int.mul_le_mul_of_nonneg_right h_p_hi (by omega)
      have _hm2' : B_base ^ m * W = BT := by
        dsimp [W, BT]; rw [← Int.pow_add]
        have : m + (T - m) = T := by omega
        rw [this]
      dsimp [A0]; grind
    have hcx_bounds : 0 ≤ cx2 ∧ cx2 ≤ 2 * BT := by dsimp [cx2]; omega
    have hcy_bounds : 0 ≤ cy2 ∧ cy2 ≤ 2 * nI := by dsimp [cy2, nI]; omega
    have h_center_q := h_quartic_bound cx2 cy2 hcx_bounds.1 hcx_bounds.2 hcy_bounds.1 hcy_bounds.2
    have h_center_qF :
        (zCast (cx2 * cx2 - cy2 * cy2) * zCast (cx2 * cx2 - cy2 * cy2)) * KF < HF * HF := by
      have hlt := zCast_lt_of_lt (F := F) h_center_q
      dsimp [KF, HF]; clear hD h_pref h_quartic_bound hE2_ok; unfold zCast at hlt ⊢; grind
    have h_id_c := saddle_ball_dist_sub_rSq_id (zCast cx2) (zCast cy2) (zCast cx2) (zCast cy2)
      A2F B2F KF HF hKF_pos hHF_pos hAB_K
    dsimp only at h_id_c
    have h_f_le : (2 * (B2F * ((zCast cx2 - zCast cx2) * (zCast cx2 - zCast cx2)) +
                        A2F * ((zCast cy2 - zCast cy2) * (zCast cy2 - zCast cy2)) - A2F * B2F) + 1) ≤ -1 := by
      have _hAB1 : (1 : F) ≤ A2F * B2F := by
        have := zCast_le_of_le (F := F) (show 1 ≤ A2 * B2 by
          have := Int.mul_le_mul hA2_pos hB2_pos (by omega) (by omega); omega)
        dsimp [A2F, B2F]; clear hD h_pref h_quartic_bound hE2_ok; unfold zCast at this ⊢; grind
      clear hD h_pref h_quartic_bound hE2_ok; grind
    have _h_rhs_neg := (saddle_perturbation_sign_F _ (zCast (cx2 * cx2 - cy2 * cy2)) KF HF hKF_pos hHF_pos h_center_qF).1 h_f_le
    have h_zc_eq : ((zCast cx2 * zCast cx2 - zCast cy2 * zCast cy2) / HF) = zCast (cx2 * cx2 - cy2 * cy2) / HF := by
      clear hD h_pref h_quartic_bound hE2_ok; unfold zCast; grind
    rw [h_zc_eq] at h_id_c
    have s1 := sq_nonneg_F (zCast cx2 - bx)
    have s2 := sq_nonneg_F (zCast cy2 - byF)
    have s3 := sq_nonneg_F (zCast (cx2 * cx2 - cy2 * cy2) / HF - bz)
    dsimp only [rSq, bx, byF, bz, aF, cF] at s1 s2 s3 ⊢
    clear hD h_pref h_quartic_bound hE2_ok; grind
  let B3 : ContinuousBall3 F := { cx := bx, cy := byF, cz := bz, rSq := rSq, rSq_pos := hrSq_pos }
  have hBox : ∃ R : AxisBox F, ∀ i : Fin n, R.contains (P2 i) ↔
      ((∀ j < m, D i.val j = pref j) ∧ (v ≤ i.val+1 ∧ i.val+1 ≤ z)) := by
    refine ⟨⟨zCast (2*A0-1), zCast (2*(A0+W)+1), zCast (2*(v:Int)-1), zCast (2*(z:Int)+1),
      zCast_lt_of_lt (by omega), zCast_lt_of_lt (by omega)⟩, ?_⟩
    intro i
    have hprefix := (evalSliceInt_prefix_dichotomy q n T m hq hn hm1 hmT (D i.val) pref
      (fun j hj => hD i.val i.isLt j hj) h_pref).2
    let X := evalSliceInt nI B_base (D i.val) 0 T
    change (0 ≤ X-A0 ∧ X-A0 ≤ W) ↔ _ at hprefix
    change (zCast (2*A0-1) < (zCast (2*X) : F) ∧ zCast (2*X) < zCast (2*(A0+W)+1) ∧
      zCast (2*(v:Int)-1) < (zCast (2*((i.val:Int)+1)) : F) ∧ zCast (2*((i.val:Int)+1)) < zCast (2*(z:Int)+1)) ↔ _
    simp only [zCast_strict_iff]; rw [← hprefix]; omega
  refine ⟨hBox, ⟨E2, hE2_ok⟩, ⟨B3, fun i => ?_⟩⟩
  rw [← hE2_ok i]
  obtain ⟨hXi_lo, hXi_hi⟩ := evalSliceInt_bounds qI nI (by omega) (by omega) (D i.1) 0 T
    (fun k hk => by rw [Nat.zero_add]; exact Int.ofNat_lt.mpr (hD i.1 i.2 k hk))
  change 0 ≤ evalSliceInt nI B_base (D i.1) 0 T at hXi_lo
  change evalSliceInt nI B_base (D i.1) 0 T ≤ BT - 1 at hXi_hi
  -- 将 i 投影为纯整数 x2, y2 后立即清除 Fin n 变量 i，避免 grind 触发 Fin 递归！
  let x2 : Int := x2Of i
  let y2 : Int := y2Of i
  have hP2i : P2 i = (zCast x2, zCast y2) := rfl
  have hP3i : P3 i = (zCast x2, zCast y2, zCast (x2 * x2 - y2 * y2) / HF) := rfl
  rw [hP2i, hP3i]
  have hx2_b : 0 ≤ x2 ∧ x2 ≤ 2 * BT := by dsimp [x2, x2Of]; omega
  have hy2_b : 0 ≤ y2 ∧ y2 ≤ 2 * nI := by have := i.2; dsimp [y2, y2Of, nI]; omega
  clear hP2i hP3i hXi_lo hXi_hi hE2_ok hD h_pref
  generalize hx_gen : x2 = xI at hx2_b ⊢
  generalize hy_gen : y2 = yI at hy2_b ⊢
  clear x2 y2 hx_gen hy_gen i
  have h_pt_q := h_quartic_bound xI yI hx2_b.1 hx2_b.2 hy2_b.1 hy2_b.2
  clear h_quartic_bound
  have h_pt_qF : (zCast (xI * xI - yI * yI) * zCast (xI * xI - yI * yI)) * KF < HF * HF := by
    have hlt := zCast_lt_of_lt (F := F) h_pt_q
    dsimp [KF, HF]; unfold zCast at hlt ⊢; grind
  let ellDiffI : Int := B2 * ((xI - cx2) * (xI - cx2)) + A2 * ((yI - cy2) * (yI - cy2)) - A2 * B2
  let fInt : Int := 2 * ellDiffI + 1
  have h_id_pt := saddle_ball_dist_sub_rSq_id (zCast xI) (zCast yI) (zCast cx2) (zCast cy2)
    A2F B2F KF HF hKF_pos hHF_pos hAB_K
  dsimp only at h_id_pt
  have h_zp_eq : (zCast xI * zCast xI - zCast yI * zCast yI) / HF = zCast (xI * xI - yI * yI) / HF := by
    unfold zCast; grind
  have h_f_eq : 2 * (B2F * ((zCast xI - zCast cx2) * (zCast xI - zCast cx2)) +
                     A2F * ((zCast yI - zCast cy2) * (zCast yI - zCast cy2)) - A2F * B2F) + 1 = zCast fInt := by
    dsimp [fInt, ellDiffI, A2F, B2F]; unfold zCast; grind
  rw [h_zp_eq, h_f_eq] at h_id_pt
  obtain ⟨h_neg_case, h_pos_case⟩ :=
    saddle_perturbation_sign_F (zCast fInt) (zCast (xI * xI - yI * yI)) KF HF hKF_pos hHF_pos h_pt_qF
  have hE2_iff_int : E2.contains (zCast xI, zCast yI) ↔ ellDiffI < 0 := by
    unfold ContinuousAxisEllipse2.contains
    dsimp only [E2, ellDiffI]
    have _h_sub_cast :
        (zCast (F := F) B2 * ((zCast xI - zCast cx2) * (zCast xI - zCast cx2)) +
         zCast A2 * ((zCast yI - zCast cy2) * (zCast yI - zCast cy2))) - zCast (A2 * B2) = zCast ellDiffI := by
      dsimp [ellDiffI]; unfold zCast; grind
    constructor
    · intro hlt
      exact Classical.byContradiction fun hge => by
        have h0le := zCast_le_of_le (F := F) (show 0 ≤ ellDiffI by omega)
        rw [zCast_zero] at h0le; grind
    · intro hltI
      have hlt0 := zCast_lt_of_lt (F := F) hltI
      rw [zCast_zero] at hlt0; grind
  rw [hE2_iff_int]
  unfold ContinuousBall3.contains
  dsimp only [B3]
  constructor
  · intro h_ball_in
    exact Classical.byContradiction fun h_not_lt => by
      have hf1 : 1 ≤ fInt := by dsimp [fInt]; omega
      have hf1F : (1 : F) ≤ zCast fInt := by
        have := zCast_le_of_le (F := F) hf1; rw [zCast_one] at this; exact this
      have _h_gt0 := h_pos_case hf1F
      dsimp only [rSq, bx, byF, bz, aF, cF] at h_ball_in; grind
  · intro h_ell_lt
    have hfm1 : fInt ≤ -1 := by dsimp [fInt]; omega
    have hfm1F : (zCast fInt : F) ≤ -1 := by
      have := zCast_le_of_le (F := F) hfm1
      have hm1 : (zCast (-1) : F) = -1 := by unfold zCast; grind
      rw [hm1] at this; exact this
    have _h_lt0 := h_neg_case hfm1F
    dsimp only [rSq, bx, byF, bz, aF, cF]; grind

/-! ### 2. Part B（一）：有序域 `F` 上的初等乘积界、割线 Jensen、Bernoulli 与有理调和数引理 -/

theorem div_le_of_le_mul_pos_F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {a b c : F} (hc : (0 : F) < c) (h : a ≤ b * c) : a / c ≤ b := by
  have _h_cancel : (a / c) * c = a := by grind
  exact Classical.byContradiction fun h_not => by
    have h_gt : b < a / c := by grind
    have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h_gt hc
    grind

def powF {F : Type} [Lean.Grind.Field F] (x : F) : Nat → F
  | 0 => 1
  | k + 1 => x * powF x k

theorem powF_nonneg {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {x : F} (hx : (0 : F) ≤ x) : ∀ k : Nat, (0 : F) ≤ powF x k
  | 0 => by have := Lean.Grind.OrderedRing.zero_lt_one (R := F); simp [powF]; grind
  | k + 1 => mul_nonneg_F hx (powF_nonneg hx k)

theorem powF_pos {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {x : F} (hx : (0 : F) < x) : ∀ k : Nat, (0 : F) < powF x k
  | 0 => Lean.Grind.OrderedRing.zero_lt_one
  | k + 1 => mul_pos_F hx (powF_pos hx k)

theorem powF_add {F : Type} [Lean.Grind.Field F] (x : F) :
    ∀ a b : Nat, powF x (a + b) = powF x a * powF x b
  | 0, b => by simp [powF]; grind
  | a + 1, b => by
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this]; simp only [powF, powF_add x a b]; grind

theorem powF_mul {F : Type} [Lean.Grind.Field F] (x : F) (a : Nat) :
    ∀ b : Nat, powF x (a * b) = powF (powF x a) b
  | 0 => by simp [powF]
  | b + 1 => by
    have : a * (b + 1) = a + a * b := by grind
    rw [this, powF_add, powF_mul x a b]; rfl

theorem powF_mono {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {x y : F} (hx : (0 : F) ≤ x) (hxy : x ≤ y) : ∀ k : Nat, powF x k ≤ powF y k
  | 0 => by simp [powF]
  | k + 1 => by
    simp only [powF]
    have _ih := powF_mono hx hxy k
    have hx_k := powF_nonneg hx k
    have hy : (0 : F) ≤ y := by grind
    have _p1 := mul_nonneg_F (show (0 : F) ≤ y - x by grind) hx_k
    have _p2 := mul_nonneg_F hy (show (0 : F) ≤ powF y k - powF x k by grind)
    grind

/-- **Bernoulli 不等式**：`0 ≤ x ≤ 1` 时 `1 - k * x ≤ (1 - x)^k` -/
theorem bernoulli_one_subF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (x : F) (hx0 : (0 : F) ≤ x) (hx1 : x ≤ 1) :
    ∀ k : Nat, 1 - zCast (k : Int) * x ≤ powF (1 - x) k
  | 0 => by simp [powF]; grind
  | k + 1 => by
    simp only [powF]
    have _ih := bernoulli_one_subF x hx0 hx1 k
    have h_step : (zCast ((k + 1 : Nat) : Int) : F) = zCast (k : Int) + 1 := by unfold zCast; grind
    rw [h_step]
    have _p1 := mul_nonneg_F (show (0 : F) ≤ 1 - x by grind)
                             (show (0 : F) ≤ powF (1 - x) k - (1 - zCast (k : Int) * x) by grind)
    have hk0 : (0 : F) ≤ zCast (k : Int) := zCast_nonneg_of_nonneg (by omega)
    have _p2 := mul_nonneg_F hk0 (sq_nonneg_F x)
    grind

/-- 正项 Bernoulli：`0 ≤ x` 时 `1 + k * x ≤ (1 + x)^k` -/
theorem bernoulli_one_addF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (x : F) (hx0 : (0 : F) ≤ x) :
    ∀ k : Nat, 1 + zCast (k : Int) * x ≤ powF (1 + x) k
  | 0 => by simp [powF]; grind
  | k + 1 => by
    simp only [powF]
    have _ih := bernoulli_one_addF x hx0 k
    have h_step : (zCast ((k + 1 : Nat) : Int) : F) = zCast (k : Int) + 1 := by unfold zCast; grind
    rw [h_step]
    have hk0 : (0 : F) ≤ zCast (k : Int) := zCast_nonneg_of_nonneg (by omega)
    have _p1 := mul_nonneg_F (show (0 : F) ≤ 1 + x by grind)
                             (show (0 : F) ≤ powF (1 + x) k - (1 + zCast (k : Int) * x) by grind)
    have _p2 := mul_nonneg_F hk0 (sq_nonneg_F x)
    grind

/-- **离散割线 Jensen 不等式**：对 `0 < u < 1` 与 `K, h : Nat`，恒有 `u^K * (1 - (1 - u) * (h - K)) ≤ u^h` -/
theorem powF_secant_jensen {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (u : F) (hu0 : (0 : F) < u) (hu1 : u < 1) (K h : Nat) :
    powF u K * (1 - (1 - u) * (zCast (h : Int) - zCast (K : Int))) ≤ powF u h := by
  by_cases h_ge : K ≤ h
  · let d := h - K
    have hd_eq : h = K + d := by omega
    rw [hd_eq, powF_add]
    have h_bern := bernoulli_one_subF (1 - u) (by grind) (by grind) d
    have h_one_sub : 1 - (1 - u) = u := by grind
    rw [h_one_sub] at h_bern
    have h_cast_d : (zCast (d : Int) : F) = zCast ((K + d : Nat) : Int) - zCast (K : Int) := by
      dsimp [d]; unfold zCast; grind
    rw [h_cast_d] at h_bern
    have _huK := powF_pos hu0 K
    have _hp := mul_nonneg_F (show (0 : F) ≤ powF u K by grind)
      (show (0 : F) ≤ powF u d - (1 - (1 - u) * (zCast ((K + d : Nat) : Int) - zCast (K : Int))) by grind)
    grind
  · let d := K - h
    have hd_eq : K = h + d := by omega
    rw [hd_eq, powF_add]
    have hu_inv : (0 : F) ≤ (1 - u) / u := by have := div_pos_F (show (0 : F) < 1 - u by grind) hu0; grind
    have h_bern := bernoulli_one_addF ((1 - u) / u) hu_inv d
    have h_inv_add : 1 + (1 - u) / u = 1 / u := by grind
    rw [h_inv_add] at h_bern
    have h_prod1 : powF u d * powF (1 / u) d = 1 := by
      induction d with
      | zero => simp [powF]; grind
      | succ m ih =>
        simp only [powF]
        have : (u * powF u m) * ((1 / u) * powF (1 / u) m) = (u * (1 / u)) * (powF u m * powF (1 / u) m) := by grind
        rw [this, ih]; grind
    have _hud_pos := powF_pos hu0 d
    have _hp1 := mul_nonneg_F (show (0 : F) ≤ powF u d by grind)
      (show (0 : F) ≤ powF (1 / u) d - (1 + zCast (d : Int) * ((1 - u) / u)) by grind)
    have _h_slope_le : zCast (d : Int) * (1 - u) ≤ zCast (d : Int) * ((1 - u) / u) := by
      have hd0 : (0 : F) ≤ zCast (d : Int) := zCast_nonneg_of_nonneg (by omega)
      have _h_diff : (1 - u) / u - (1 - u) = ((1 - u) * (1 - u)) / u := by grind
      have _h_q_pos := div_pos_F (mul_pos_F (show (0 : F) < 1 - u by grind) (show (0 : F) < 1 - u by grind)) hu0
      have := mul_nonneg_F hd0 (show (0 : F) ≤ (1 - u) / u - (1 - u) by grind)
      grind
    have _hp2 := mul_nonneg_F (show (0 : F) ≤ powF u d by grind)
      (show (0 : F) ≤ zCast (d : Int) * ((1 - u) / u) - zCast (d : Int) * (1 - u) by grind)
    have _h_ud_le1 : powF u d * (1 + zCast (d : Int) * (1 - u)) ≤ 1 := by grind
    have h_cast_d : (zCast (h : Int) : F) - zCast ((h + d : Nat) : Int) = -(zCast (d : Int)) := by
      have hi : ((h + d : Nat) : Int) = (h : Int) + (d : Int) := by omega
      rw [hi]; unfold zCast; grind
    rw [h_cast_d]
    have _huh_pos := powF_pos hu0 h
    have _hp3 := mul_nonneg_F (show (0 : F) ≤ powF u h by grind)
      (show (0 : F) ≤ 1 - powF u d * (1 + zCast (d : Int) * (1 - u)) by grind)
    grind

def sumListF {F : Type} [Lean.Grind.Field F] : List F → F
  | [] => 0
  | x :: xs => x + sumListF xs

def prodOneSubListF {F : Type} [Lean.Grind.Field F] : List F → F
  | [] => 1
  | x :: xs => (1 - x) * prodOneSubListF xs

theorem prod_one_sub_mul_one_add_sum_le_oneF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (xs : List F) (h_bounds : ∀ x ∈ xs, (0 : F) ≤ x ∧ x ≤ 1) :
    (0 : F) ≤ sumListF xs ∧ (0 : F) ≤ prodOneSubListF xs ∧
    (1 + sumListF xs) * prodOneSubListF xs ≤ 1 := by
  induction xs with
  | nil =>
    have := Lean.Grind.OrderedRing.zero_lt_one (R := F)
    simp [sumListF, prodOneSubListF]; grind
  | cons x rest ih =>
    have hx := h_bounds x (List.mem_cons_self ..)
    obtain ⟨_ih_s, ih_p, _ih_le⟩ := ih (fun y hy => h_bounds y (List.mem_cons_of_mem x hy))
    simp only [sumListF, prodOneSubListF]
    refine ⟨by grind, mul_nonneg_F (by grind) ih_p, ?_⟩
    have _h_quad : (1 + (x + sumListF rest)) * (1 - x) ≤ 1 + sumListF rest := by
      have _hp := mul_nonneg_F hx.1 (show (0 : F) ≤ sumListF rest + x by grind)
      grind
    have _hp1 := mul_nonneg_F (show (0 : F) ≤ (1 + sumListF rest) - (1 + (x + sumListF rest)) * (1 - x) by grind) ih_p
    grind

theorem prod_one_sub_le_pow_halfF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] :
    ∀ (k : Nat) (xs : List F),
      (∀ x ∈ xs, (0 : F) ≤ x ∧ x ≤ (1 : F) / 2) →
      ((3 : F) / 2) * zCast (k : Int) ≤ sumListF xs →
      prodOneSubListF xs ≤ powF ((1 : F) / 2) k := by
  have _h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  intro k
  induction k with
  | zero =>
    intro xs h_b _
    simp only [powF]
    have h_b1 : ∀ x ∈ xs, (0 : F) ≤ x ∧ x ≤ 1 := fun x hx => ⟨(h_b x hx).1, by have := (h_b x hx).2; grind⟩
    obtain ⟨hs0, hp0, _h_le1⟩ := prod_one_sub_mul_one_add_sum_le_oneF xs h_b1
    have _hp := mul_nonneg_F hs0 hp0
    grind
  | succ k' ih =>
    have h_split : ∀ (ys : List F),
        (∀ x ∈ ys, (0 : F) ≤ x ∧ x ≤ (1 : F) / 2) →
        (1 : F) ≤ sumListF ys →
        ∃ pref suf : List F,
          prodOneSubListF ys = prodOneSubListF pref * prodOneSubListF suf ∧
          sumListF ys = sumListF pref + sumListF suf ∧
          (∀ x ∈ pref, (0 : F) ≤ x ∧ x ≤ 1) ∧
          (∀ x ∈ suf, (0 : F) ≤ x ∧ x ≤ (1 : F) / 2) ∧
          (1 : F) ≤ sumListF pref ∧ sumListF pref ≤ (3 : F) / 2 := by
      intro ys
      induction ys with
      | nil => intro _ h1; simp [sumListF] at h1; grind
      | cons y rs ihy =>
        intro hy_b hy_s
        have hy0 := hy_b y (List.mem_cons_self ..)
        have hrs_b : ∀ x ∈ rs, (0 : F) ≤ x ∧ x ≤ (1 : F) / 2 := fun x hx => hy_b x (List.mem_cons_of_mem y hx)
        by_cases h_rs1 : (1 : F) ≤ sumListF rs
        · obtain ⟨pref, suf, hp_eq, hs_eq, hpb, hsb, hp_lo, hp_hi⟩ := ihy hrs_b h_rs1
          refine ⟨pref, y :: suf, ?_, ?_, hpb, ?_, hp_lo, hp_hi⟩
          · simp only [prodOneSubListF, hp_eq]; grind
          · simp only [sumListF, hs_eq]; grind
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | h_in
            · exact hy0
            · exact hsb x h_in
        · refine ⟨y :: rs, [], ?_, ?_, ?_, ?_, hy_s, ?_⟩
          · simp [prodOneSubListF]; grind
          · simp [sumListF]; grind
          · intro x hx; exact ⟨(hy_b x hx).1, by have := (hy_b x hx).2; grind⟩
          · intro _ hx; nomatch hx
          · simp only [sumListF] at hy_s ⊢; grind
    intro xs h_b h_sum
    have h_k_cast : (zCast ((k' + 1 : Nat) : Int) : F) = zCast (k' : Int) + 1 := by unfold zCast; grind
    rw [h_k_cast] at h_sum
    have _hk0 : (0 : F) ≤ zCast (k' : Int) := zCast_nonneg_of_nonneg (by omega)
    have h_xs_ge1 : (1 : F) ≤ sumListF xs := by grind
    obtain ⟨pref, suf, hp_eq, _hs_eq, hpb, hsb, _hp_lo, _hp_hi⟩ := h_split xs h_b h_xs_ge1
    have h_suf_sum : ((3 : F) / 2) * zCast (k' : Int) ≤ sumListF suf := by grind
    have _ih_suf := ih suf hsb h_suf_sum
    obtain ⟨_, h_pref_p0, _h_pref_le1⟩ := prod_one_sub_mul_one_add_sum_le_oneF pref hpb
    have _h_pref_half : prodOneSubListF pref ≤ (1 : F) / 2 := by
      have _hp := mul_nonneg_F (show (0 : F) ≤ sumListF pref - 1 by grind) h_pref_p0
      grind
    have h_suf_b1 : ∀ x ∈ suf, (0 : F) ≤ x ∧ x ≤ 1 := fun x hx => ⟨(hsb x hx).1, by have := (hsb x hx).2; grind⟩
    have h_suf_p0 := (prod_one_sub_mul_one_add_sum_le_oneF suf h_suf_b1).2.1
    rw [hp_eq]
    simp only [powF]
    have _p1 := mul_nonneg_F (show (0 : F) ≤ (1 : F) / 2 - prodOneSubListF pref by grind) h_suf_p0
    have _p2 := mul_nonneg_F (show (0 : F) ≤ (1 : F) / 2 by grind)
                             (show (0 : F) ≤ powF ((1 : F) / 2) k' - prodOneSubListF suf by grind)
    grind

def harmonicF {F : Type} [Lean.Grind.Field F] : Nat → F
  | 0 => 0
  | m + 1 => harmonicF m + 1 / zCast ((m : Int) + 1)

theorem harmonicF_diff_le {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (a : Nat) (ha : 1 ≤ a) :
    ∀ d : Nat, harmonicF (F := F) (a + d) - harmonicF a ≤ zCast (d : Int) / zCast (a : Int) := by
  have _h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have haF : (0 : F) < zCast (a : Int) := zCast_pos_of_pos (by omega)
  intro d
  induction d with
  | zero => simp; grind
  | succ d' ih =>
    have h_add : a + (d' + 1) = (a + d') + 1 := by omega
    rw [h_add]
    simp only [harmonicF]
    have h_denom_pos : (0 : F) < zCast (((a + d' : Nat) : Int) + 1) := zCast_pos_of_pos (by omega)
    have _h_denom_ge : (zCast (a : Int) : F) ≤ zCast (((a + d' : Nat) : Int) + 1) := zCast_le_of_le (by omega)
    have _h_inv_le : (1 : F) / zCast (((a + d' : Nat) : Int) + 1) ≤ 1 / zCast (a : Int) := by
      exact Classical.byContradiction fun _h_gt => by
        have h_prod := mul_pos_F haF h_denom_pos
        have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right
          (show (1 : F) / zCast (a : Int) < 1 / zCast (((a + d' : Nat) : Int) + 1) by grind) h_prod
        have e1 : ((1 : F) / zCast (a : Int)) * (zCast (a : Int) * zCast (((a + d' : Nat) : Int) + 1)) =
                  zCast (((a + d' : Nat) : Int) + 1) := by grind
        have e2 : ((1 : F) / zCast (((a + d' : Nat) : Int) + 1)) * (zCast (a : Int) * zCast (((a + d' : Nat) : Int) + 1)) =
                  zCast (a : Int) := by grind
        rw [e1, e2] at hm; grind
    have h_d_step : (zCast ((d' + 1 : Nat) : Int) : F) / zCast (a : Int) =
                    zCast (d' : Int) / zCast (a : Int) + 1 / zCast (a : Int) := by
      have hi : ((d' + 1 : Nat) : Int) = (d' : Int) + 1 := by omega
      rw [hi]; unfold zCast; grind
    rw [h_d_step]; grind

def bSeq (p : Nat) : Nat → Nat
  | 0 => p * p
  | m + 1 => bSeq p m + (bSeq p m + p - 1) / p

theorem bSeq_ge_p_sq (p : Nat) : ∀ m : Nat, p * p ≤ bSeq p m
  | 0 => Nat.le_refl _
  | m + 1 => Nat.le_trans (bSeq_ge_p_sq p m) (Nat.le_add_right _ _)

/-- `bSeq p m` 的双向核心估计：下界指数增长 `p² * ((p+1)/p)^m`，上界调和数增量 `((p+1)/p²) * m` -/
theorem bSeq_growth_and_harmonicF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (p : Nat) (hp : 2 ≤ p) :
    ∀ m : Nat,
      zCast ((p * p : Nat) : Int) * powF (zCast ((p + 1 : Nat) : Int) / zCast (p : Int)) m ≤
        (zCast (bSeq p m : Int) : F) ∧
      harmonicF (F := F) (bSeq p m) - harmonicF (p * p) ≤
        (zCast ((p + 1 : Nat) : Int) / zCast ((p * p : Nat) : Int)) * zCast (m : Int) := by
  have _h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hpF : (0 : F) < zCast (p : Int) := zCast_pos_of_pos (by omega)
  have hp2F : (0 : F) < zCast ((p * p : Nat) : Int) := zCast_pos_of_pos (by
    have : 4 ≤ p * p := Nat.mul_le_mul hp hp; omega)
  intro m
  induction m with
  | zero =>
    simp only [bSeq, powF]
    exact ⟨by grind, by unfold zCast; grind⟩
  | succ m' ih =>
    obtain ⟨ih_lo, ih_hi⟩ := ih
    let bm := bSeq p m'
    let step := (bm + p - 1) / p
    have hbm_ge : p * p ≤ bm := bSeq_ge_p_sq p m'
    have hbm_ge1 : 1 ≤ bm := by have : 4 ≤ p * p := Nat.mul_le_mul hp hp; omega
    -- 1. 指数下界：p * step ≥ bm => (p + 1) * bm ≤ p * (bm + step)
    have h_p_step_lo : bm ≤ p * step := by
      dsimp [step]
      have h_mod := Nat.div_add_mod (bm + p - 1) p
      have h_rem : (bm + p - 1) % p < p := Nat.mod_lt _ (by omega)
      omega
    have h_next_lo_nat : (p + 1) * bm ≤ p * (bm + step) := by
      have e1 : (p + 1) * bm = p * bm + bm := Nat.succ_mul p bm
      have e2 : p * (bm + step) = p * bm + p * step := Nat.mul_add p bm step
      omega
    have h_next_loF : (zCast (F := F) ((p + 1 : Nat) : Int) / zCast (p : Int)) * zCast (bm : Int) ≤
        zCast ((bm + step : Nat) : Int) := by
      have hF := zCast_le_of_le (F := F) (Int.ofNat_le.mpr h_next_lo_nat)
      have h_mul : (zCast (F := F) ((p + 1 : Nat) : Int) * zCast (bm : Int)) ≤
          zCast ((bm + step : Nat) : Int) * zCast (p : Int) := by
        unfold zCast at hF ⊢; grind
      have h_div := div_le_of_le_mul_pos_F hpF h_mul
      grind
    have h_ratio_pos : (0 : F) < zCast ((p + 1 : Nat) : Int) / zCast (p : Int) :=
      div_pos_F (zCast_pos_of_pos (by omega)) hpF
    have h_lo_comb :
        zCast (F := F) ((p * p : Nat) : Int) * powF (zCast ((p + 1 : Nat) : Int) / zCast (p : Int)) (m' + 1) ≤
        zCast (bSeq p (m' + 1) : Int) := by
      change zCast (F := F) ((p * p : Nat) : Int) *
               ((zCast ((p + 1 : Nat) : Int) / zCast (p : Int)) *
                powF (zCast ((p + 1 : Nat) : Int) / zCast (p : Int)) m') ≤
             zCast ((bm + step : Nat) : Int)
      have _hp_step := mul_nonneg_F (show (0 : F) ≤ zCast ((p + 1 : Nat) : Int) / zCast (p : Int) by grind)
        (show (0 : F) ≤ zCast (bm : Int) -
          zCast ((p * p : Nat) : Int) * powF (zCast ((p + 1 : Nat) : Int) / zCast (p : Int)) m' by grind)
      grind
    -- 2. 调和数上界：p * p * step ≤ (p + 1) * bm => step / bm ≤ (p + 1) / p²！
    have h_p_step_hi : p * step ≤ bm + p - 1 := by
      dsimp [step]
      have h_mod := Nat.div_add_mod (bm + p - 1) p
      omega
    have h_p2_step_hi : (p * p) * step ≤ (p + 1) * bm := by
      have h1 : p * (p * step) ≤ p * (bm + p - 1) := Nat.mul_le_mul_left p h_p_step_hi
      have h2 : p * (p * step) = (p * p) * step := (Nat.mul_assoc p p step).symm
      have h3 : p * (p - 1) ≤ p * p := Nat.mul_le_mul_left p (by omega)
      have h4 : p * (bm + p - 1) = p * bm + p * (p - 1) := by
        have : bm + p - 1 = bm + (p - 1) := by omega
        rw [this, Nat.mul_add]
      have h5 : (p + 1) * bm = p * bm + bm := Nat.succ_mul p bm
      omega
    have hbmF : (0 : F) < zCast (bm : Int) := zCast_pos_of_pos (by omega)
    have h_step_div_le : zCast (F := F) (step : Int) / zCast (bm : Int) ≤
        zCast ((p + 1 : Nat) : Int) / zCast ((p * p : Nat) : Int) := by
      have hF := zCast_le_of_le (F := F) (Int.ofNat_le.mpr h_p2_step_hi)
      have h_cast : zCast (F := F) (step : Int) * zCast ((p * p : Nat) : Int) ≤
          zCast ((p + 1 : Nat) : Int) * zCast (bm : Int) := by
        unfold zCast at hF ⊢; grind
      have hd := le_div_of_mul_le_pos_F hp2F h_cast
      have h_mul : zCast (F := F) (step : Int) ≤
          (zCast ((p + 1 : Nat) : Int) / zCast ((p * p : Nat) : Int)) * zCast (bm : Int) := by
        grind
      exact div_le_of_le_mul_pos_F hbmF h_mul
    have h_hdiff := harmonicF_diff_le (F := F) bm hbm_ge1 step
    have h_m_cast : (zCast ((m' + 1 : Nat) : Int) : F) = zCast (m' : Int) + 1 := by unfold zCast; grind
    refine ⟨h_lo_comb, ?_⟩
    change harmonicF (F := F) (bm + step) - harmonicF (p * p) ≤ _
    rw [h_m_cast]
    grind

/-! ### 3. Part B（二）：有限概率空间 `{0..q-1}^k` 期望算子、不交坐标分解、Chebyshev 与条件分块归约 -/

def sumRangeF {F : Type} [Lean.Grind.Field F] : Nat → (Nat → F) → F
  | 0, _ => 0
  | d + 1, g => sumRangeF d g + g d

def setCoord (v : Nat → Nat) (k d : Nat) : Nat → Nat :=
  fun idx => if idx = k then d else v idx

def avgSpaceF {F : Type} [Lean.Grind.Field F] (q : Nat) : Nat → ((Nat → Nat) → F) → F
  | 0, f => f (fun _ => 0)
  | k + 1, f =>
    avgSpaceF q k (fun v => sumRangeF q (fun d => f (setCoord v k d)) / zCast (q : Int))

theorem sumRangeF_const {F : Type} [Lean.Grind.Field F] (q : Nat) (c : F) :
    sumRangeF q (fun _ => c) = zCast (q : Int) * c := by
  induction q with
  | zero => simp [sumRangeF]; grind
  | succ d ih =>
    simp only [sumRangeF, ih]
    have : (zCast ((d + 1 : Nat) : Int) : F) = zCast (d : Int) + 1 := by unfold zCast; grind
    rw [this]; grind

theorem sumRangeF_add {F : Type} [Lean.Grind.Field F] (q : Nat) (g1 g2 : Nat → F) :
    sumRangeF q (fun d => g1 d + g2 d) = sumRangeF q g1 + sumRangeF q g2 := by
  induction q with
  | zero => simp [sumRangeF]; grind
  | succ d ih => simp only [sumRangeF, ih]; grind

theorem sumRangeF_mul_left {F : Type} [Lean.Grind.Field F] (q : Nat) (c : F) (g : Nat → F) :
    sumRangeF q (fun d => c * g d) = c * sumRangeF q g := by
  induction q with
  | zero => simp [sumRangeF]; grind
  | succ d ih => simp only [sumRangeF, ih]; grind

theorem sumRangeF_mul_right {F : Type} [Lean.Grind.Field F] (q : Nat) (g : Nat → F) (c : F) :
    sumRangeF q (fun d => g d * c) = sumRangeF q g * c := by
  induction q with
  | zero => simp [sumRangeF]; grind
  | succ d ih => simp only [sumRangeF, ih]; grind

theorem sumRangeF_congr {F : Type} [Lean.Grind.Field F] (q : Nat) (g1 g2 : Nat → F)
    (h : ∀ d < q, g1 d = g2 d) : sumRangeF q g1 = sumRangeF q g2 := by
  induction q with
  | zero => rfl
  | succ d ih =>
    simp only [sumRangeF, ih (fun j hj => h j (by omega)), h d (by omega)]

theorem sumRangeF_mono {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q : Nat) (g1 g2 : Nat → F) (h : ∀ d < q, g1 d ≤ g2 d) :
    sumRangeF q g1 ≤ sumRangeF q g2 := by
  induction q with
  | zero => simp [sumRangeF]
  | succ d ih =>
    simp only [sumRangeF]
    have _ih_d := ih (fun j hj => h j (by omega))
    have _hd := h d (by omega)
    grind

theorem avgSpaceF_const {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q : Nat) (hq : 1 ≤ q) : ∀ (k : Nat) (c : F), avgSpaceF q k (fun _ => c) = c
  | 0, _ => rfl
  | k + 1, c => by
    have hqF : (0 : F) < zCast (q : Int) := zCast_pos_of_pos (by omega)
    simp only [avgSpaceF, sumRangeF_const]
    have h_div : (zCast (q : Int) * c) / zCast (q : Int) = c := by grind
    simp only [h_div]
    exact avgSpaceF_const q hq k c

theorem avgSpaceF_congr_zero_outside {F : Type} [Lean.Grind.Field F] (q : Nat) :
    ∀ (k : Nat) (f1 f2 : (Nat → Nat) → F),
      (∀ v, (∀ i < k, v i < q) → (∀ i, k ≤ i → v i = 0) → f1 v = f2 v) →
      avgSpaceF q k f1 = avgSpaceF q k f2
  | 0, f1, f2, h => h (fun _ => 0) (fun _ hi => by omega) (fun _ _ => rfl)
  | k + 1, f1, f2, h => by
    simp only [avgSpaceF]
    apply avgSpaceF_congr_zero_outside q k
    intro v hv hz
    have h_sum : sumRangeF q (fun d => f1 (setCoord v k d)) = sumRangeF q (fun d => f2 (setCoord v k d)) := by
      apply sumRangeF_congr
      intro d hd
      apply h
      · intro i hi; unfold setCoord
        by_cases hik : i = k
        · subst hik; simp [hd]
        · simp [hik, hv i (by omega)]
      · intro i hi; unfold setCoord
        have hik : i ≠ k := by omega
        simp [hik, hz i (by omega)]
    rw [h_sum]

theorem avgSpaceF_congr {F : Type} [Lean.Grind.Field F] (q : Nat)
    (k : Nat) (f1 f2 : (Nat → Nat) → F)
    (h : ∀ v, (∀ i < k, v i < q) → f1 v = f2 v) :
    avgSpaceF q k f1 = avgSpaceF q k f2 :=
  avgSpaceF_congr_zero_outside q k f1 f2 (fun v hv _ => h v hv)

theorem avgSpaceF_add {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q : Nat) (hq : 1 ≤ q) :
    ∀ (k : Nat) (f1 f2 : (Nat → Nat) → F),
      avgSpaceF q k (fun v => f1 v + f2 v) = avgSpaceF q k f1 + avgSpaceF q k f2
  | 0, _, _ => rfl
  | k + 1, f1, f2 => by
    have hqF : (0 : F) < zCast (q : Int) := zCast_pos_of_pos (by omega)
    simp only [avgSpaceF, sumRangeF_add]
    have h_eq : (fun v => (sumRangeF q (fun d => f1 (setCoord v k d)) +
                           sumRangeF q (fun d => f2 (setCoord v k d))) / zCast (q : Int)) =
                (fun v => sumRangeF q (fun d => f1 (setCoord v k d)) / zCast (q : Int) +
                          sumRangeF q (fun d => f2 (setCoord v k d)) / zCast (q : Int)) := by
      funext v; grind
    rw [h_eq, avgSpaceF_add q hq k]

theorem avgSpaceF_mul_const {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q : Nat) (hq : 1 ≤ q) :
    ∀ (k : Nat) (c : F) (f : (Nat → Nat) → F),
      avgSpaceF q k (fun v => c * f v) = c * avgSpaceF q k f
  | 0, _, _ => rfl
  | k + 1, c, f => by
    have hqF : (0 : F) < zCast (q : Int) := zCast_pos_of_pos (by omega)
    simp only [avgSpaceF, sumRangeF_mul_left]
    have h_eq : (fun v => (c * sumRangeF q (fun d => f (setCoord v k d))) / zCast (q : Int)) =
                (fun v => c * (sumRangeF q (fun d => f (setCoord v k d)) / zCast (q : Int))) := by
      funext v; grind
    rw [h_eq, avgSpaceF_mul_const q hq k]

theorem avgSpaceF_mono {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q : Nat) (hq : 1 ≤ q) :
    ∀ (k : Nat) (f1 f2 : (Nat → Nat) → F),
      (∀ v, (∀ i < k, v i < q) → f1 v ≤ f2 v) →
      avgSpaceF q k f1 ≤ avgSpaceF q k f2
  | 0, f1, f2, h => h (fun _ => 0) (fun _ hi => by omega)
  | k + 1, f1, f2, h => by
    have hqF : (0 : F) < zCast (q : Int) := zCast_pos_of_pos (by omega)
    simp only [avgSpaceF]
    apply avgSpaceF_mono q hq k
    intro v hv
    have h_s : sumRangeF q (fun d => f1 (setCoord v k d)) ≤ sumRangeF q (fun d => f2 (setCoord v k d)) := by
      apply sumRangeF_mono
      intro d hd
      apply h
      intro i hi
      unfold setCoord
      by_cases hik : i = k
      · subst hik; simp [hd]
      · simp [hik, hv i (by omega)]
    apply div_le_of_le_mul_pos_F hqF
    have h_cancel : (sumRangeF q (fun d => f2 (setCoord v k d)) / zCast (q : Int)) * zCast (q : Int) =
                    sumRangeF q (fun d => f2 (setCoord v k d)) := by grind
    rw [h_cancel]; exact h_s

/-- **有限空间期望鸽巢存在性定理**：若 `avgSpaceF q k f < c`，必存在合法向量 `v ∈ {0..q-1}^k` 使 `f v < c`！ -/
theorem avgSpaceF_exists_lt {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q : Nat) (hq : 1 ≤ q) (k : Nat) (f : (Nat → Nat) → F) (c : F)
    (hlt : avgSpaceF q k f < c) :
    ∃ v : Nat → Nat, (∀ i < k, v i < q) ∧ f v < c := by
  exact Classical.byContradiction fun h_none => by
    have h_ge : ∀ v, (∀ i < k, v i < q) → c ≤ f v := fun v hv =>
      Classical.byContradiction fun h_not => h_none ⟨v, hv, by grind⟩
    have h_avg := avgSpaceF_mono q hq k (fun _ => c) f h_ge
    rw [avgSpaceF_const q hq k c] at h_avg
    grind

/-- **不交坐标独立分解主定理**：若 `Phi` 仅依赖 `inU i = false` 的坐标，`Psi` 仅依赖 `inU i = true` 的坐标，
    则 `E[Phi * Psi] = E[Phi] * E[Psi]`！ -/
theorem avgSpaceF_factor_disjoint {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q : Nat) (hq : 1 ≤ q) (inU : Nat → Bool) :
    ∀ (k : Nat) (Phi Psi : (Nat → Nat) → F),
      (∀ v1 v2, (∀ i < k, inU i = false → v1 i = v2 i) → Phi v1 = Phi v2) →
      (∀ v1 v2, (∀ i < k, inU i = true → v1 i = v2 i) → Psi v1 = Psi v2) →
      avgSpaceF q k (fun v => Phi v * Psi v) = avgSpaceF q k Phi * avgSpaceF q k Psi
  | 0, _, _, _, _ => rfl
  | k + 1, Phi, Psi, hPhi, hPsi => by
    have hqF : (0 : F) < zCast (q : Int) := zCast_pos_of_pos (by omega)
    simp only [avgSpaceF]
    cases h_uk : inU k
    · -- inU k = false：Psi 不依赖第 k 维！
      have hPsi_const : ∀ v d, Psi (setCoord v k d) = Psi v := fun v d =>
        hPsi _ _ (fun i hi h_tr => by
          have hik : i ≠ k := fun heq => by subst heq; rw [h_uk] at h_tr; nomatch h_tr
          simp [setCoord, hik])
      have hPsi_step : (fun v => sumRangeF q (fun d => Psi (setCoord v k d)) / zCast (q : Int)) = Psi := by
        funext v
        have : (fun d => Psi (setCoord v k d)) = (fun _ => Psi v) := funext (hPsi_const v)
        rw [this, sumRangeF_const]; grind
      have hProd_step :
          (fun v => sumRangeF q (fun d => Phi (setCoord v k d) * Psi (setCoord v k d)) / zCast (q : Int)) =
          (fun v => (sumRangeF q (fun d => Phi (setCoord v k d)) / zCast (q : Int)) * Psi v) := by
        funext v
        have : (fun d => Phi (setCoord v k d) * Psi (setCoord v k d)) =
               (fun d => Phi (setCoord v k d) * Psi v) := funext fun d => by rw [hPsi_const]
        rw [this, sumRangeF_mul_right]; grind
      rw [hPsi_step, hProd_step]
      apply avgSpaceF_factor_disjoint q hq inU k
      · intro v1 v2 hv
        have : (fun d => Phi (setCoord v1 k d)) = (fun d => Phi (setCoord v2 k d)) := funext fun d =>
          hPhi _ _ (fun i hi h_fa => by
            unfold setCoord
            by_cases hik : i = k
            · simp [hik]
            · simp [hik, hv i (by omega) h_fa])
        rw [this]
      · exact fun v1 v2 hv => hPsi v1 v2 (fun i hi h_tr => by
          have hik : i ≠ k := fun heq => by subst heq; rw [h_uk] at h_tr; nomatch h_tr
          exact hv i (by omega) h_tr)
    · -- inU k = true：Phi 不依赖第 k 维！
      have hPhi_const : ∀ v d, Phi (setCoord v k d) = Phi v := fun v d =>
        hPhi _ _ (fun i hi h_fa => by
          have hik : i ≠ k := fun heq => by subst heq; rw [h_uk] at h_fa; nomatch h_fa
          simp [setCoord, hik])
      have hPhi_step : (fun v => sumRangeF q (fun d => Phi (setCoord v k d)) / zCast (q : Int)) = Phi := by
        funext v
        have : (fun d => Phi (setCoord v k d)) = (fun _ => Phi v) := funext (hPhi_const v)
        rw [this, sumRangeF_const]; grind
      have hProd_step :
          (fun v => sumRangeF q (fun d => Phi (setCoord v k d) * Psi (setCoord v k d)) / zCast (q : Int)) =
          (fun v => Phi v * (sumRangeF q (fun d => Psi (setCoord v k d)) / zCast (q : Int))) := by
        funext v
        have : (fun d => Phi (setCoord v k d) * Psi (setCoord v k d)) =
               (fun d => Phi v * Psi (setCoord v k d)) := funext fun d => by rw [hPhi_const]
        rw [this, sumRangeF_mul_left]; grind
      rw [hPhi_step, hProd_step]
      apply avgSpaceF_factor_disjoint q hq inU k
      · exact fun v1 v2 hv => hPhi v1 v2 (fun i hi h_fa => by
          have hik : i ≠ k := fun heq => by subst heq; rw [h_uk] at h_fa; nomatch h_fa
          exact hv i (by omega) h_fa)
      · intro v1 v2 hv
        have : (fun d => Psi (setCoord v1 k d)) = (fun d => Psi (setCoord v2 k d)) := funext fun d =>
          hPsi _ _ (fun i hi h_tr => by
            unfold setCoord
            by_cases hik : i = k
            · simp [hik]
            · simp [hik, hv i (by omega) h_tr])
        rw [this]

/-- 跨层条件期望塔分解引理 -/
def appendVec (m : Nat) (past row : Nat → Nat) : Nat → Nat :=
  fun idx => if idx < m then past idx else row (idx - m)

theorem avgSpaceF_append {F : Type} [Lean.Grind.Field F] (q m : Nat) :
    ∀ (n : Nat) (f : (Nat → Nat) → F),
      avgSpaceF q (m + n) f =
        avgSpaceF q m (fun past => avgSpaceF q n (fun row => f (appendVec m past row)))
  | 0, f => by
    simp only [Nat.add_zero, avgSpaceF]
    apply avgSpaceF_congr_zero_outside
    intro past _ hz
    have h_eq : appendVec m past (fun _ => 0) = past := by
      funext idx; unfold appendVec
      by_cases hlt : idx < m
      · simp [hlt]
      · simp [hlt, hz idx (by omega)]
    rw [h_eq]
  | k + 1, f => by
    have h_step : m + (k + 1) = (m + k) + 1 := by omega
    rw [h_step]
    simp only [avgSpaceF]
    rw [avgSpaceF_append q m k]
    apply avgSpaceF_congr
    intro past _
    apply avgSpaceF_congr
    intro row _
    have h_s : sumRangeF q (fun d => f (setCoord (appendVec m past row) (m + k) d)) =
               sumRangeF q (fun d => f (appendVec m past (setCoord row k d))) := by
      apply sumRangeF_congr
      intro d _
      have h_v : setCoord (appendVec m past row) (m + k) d = appendVec m past (setCoord row k d) := by
        funext idx
        unfold setCoord appendVec
        by_cases hlt : idx < m
        · have hne : idx ≠ m + k := by omega
          simp [hlt, hne]
        · have heq_iff : (idx = m + k) ↔ (idx - m = k) := by omega
          by_cases hik : idx = m + k
          · have hnot_mk : ¬ (m + k < m) := by omega
            simp [hik, hnot_mk]
          · have hik' : idx - m ≠ k := fun h => hik (heq_iff.mpr h)
            simp [hlt, hik, hik']
      rw [h_v]
    rw [h_s]

/-- 单坐标边缘期望引理：`i < n` 时 `avgSpaceF q n (fun v => g (v i)) = sumRangeF q g / q` -/
theorem avgSpaceF_coord {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q : Nat) (hq : 1 ≤ q) :
    ∀ (n : Nat) (i : Nat), i < n → ∀ (g : Nat → F),
      avgSpaceF q n (fun v => g (v i)) = sumRangeF q g / zCast (q : Int)
  | 0, _, hi, _ => by omega
  | k + 1, i, hi, g => by
    have hqF : (0 : F) < zCast (q : Int) := zCast_pos_of_pos (by omega)
    simp only [avgSpaceF]
    by_cases hik : i = k
    · rw [← hik]
      have h_eq : (fun v => sumRangeF q (fun d => g (setCoord v i d i)) / zCast (q : Int)) =
                  (fun _ => sumRangeF q g / zCast (q : Int)) := by
        funext v; simp [setCoord]
      rw [h_eq, avgSpaceF_const q hq i]
    · have h_eq : (fun v => sumRangeF q (fun d => g (setCoord v k d i)) / zCast (q : Int)) =
                  (fun v => g (v i)) := by
        funext v
        have : (fun d => g (setCoord v k d i)) = (fun _ => g (v i)) := funext fun _ => by simp [setCoord, hik]
        rw [this, sumRangeF_const]; grind
      rw [h_eq]
      exact avgSpaceF_coord q hq k i (by omega) g

/-- 单点中心化零指示变量 `Zi q i v = (if v i = 0 then q else 0) - 1` 的一阶矩 `0`、二阶矩 `q - 1` 与存活矩 `(q - 1)/q` -/
def ziF {F : Type} [Lean.Grind.Field F] (q i : Nat) (v : Nat → Nat) : F :=
  (if v i = 0 then zCast (q : Int) else 0) - 1

theorem sumRangeF_if_zero {F : Type} [Lean.Grind.Field F] (q : Nat) (hq : 1 ≤ q) (a b : F) :
    sumRangeF q (fun d => if d = 0 then a else b) = a + zCast ((q - 1 : Nat) : Int) * b := by
  cases q with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero => simp [sumRangeF]; grind
    | succ m' ih =>
      have ih' := ih (by omega)
      change sumRangeF (m' + 1) (fun d => if d = 0 then a else b) + (if m' + 1 = 0 then a else b) = _
      simp only [Nat.succ_ne_zero, ↓reduceIte, ih']
      have : (zCast ((m' + 1 : Nat) : Int) : F) = zCast (m' : Int) + 1 := by unfold zCast; grind
      rw [this]; grind

theorem ziF_moments {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q n i : Nat) (hq : 2 ≤ q) (hi : i < n) :
    avgSpaceF (F := F) q n (ziF q i) = 0 ∧
    avgSpaceF (F := F) q n (fun v => ziF q i v * ziF q i v) = zCast (q : Int) - 1 ∧
    avgSpaceF (F := F) q n (fun v => if v i = 0 then (0 : F) else 1) = (zCast (q : Int) - 1) / zCast (q : Int) := by
  have hq1 : 1 ≤ q := by omega
  have hqF : (0 : F) < zCast (q : Int) := zCast_pos_of_pos (by omega)
  have hqm1 : (zCast ((q - 1 : Nat) : Int) : F) = zCast (q : Int) - 1 := by
    have : ((q - 1 : Nat) : Int) = (q : Int) - 1 := by omega
    rw [this]; unfold zCast; grind
  refine ⟨?_, ?_, ?_⟩
  · unfold ziF
    rw [avgSpaceF_coord q hq1 n i hi (fun d => (if d = 0 then zCast (q : Int) else 0) - 1)]
    have h_fn : (fun d => (if d = 0 then (zCast (q : Int) : F) else 0) - 1) =
                (fun d => if d = 0 then zCast (q : Int) - 1 else -1) := by funext d; split <;> grind
    rw [h_fn, sumRangeF_if_zero q hq1, hqm1]; grind
  · unfold ziF
    rw [avgSpaceF_coord q hq1 n i hi (fun d => ((if d = 0 then zCast (q : Int) else 0) - 1) *
                                                ((if d = 0 then zCast (q : Int) else 0) - 1))]
    have h_fn : (fun d => ((if d = 0 then (zCast (q : Int) : F) else 0) - 1) *
                          ((if d = 0 then zCast (q : Int) else 0) - 1)) =
                (fun d => if d = 0 then (zCast (q : Int) - 1) * (zCast (q : Int) - 1) else 1) := by
      funext d; split <;> grind
    rw [h_fn, sumRangeF_if_zero q hq1, hqm1]; grind
  · rw [avgSpaceF_coord q hq1 n i hi (fun d => if d = 0 then (0 : F) else 1)]
    rw [sumRangeF_if_zero q hq1, hqm1]; grind

/-- 有界无重下标列表及其零计数二阶矩、Chebyshev 半概率与非零存活概率定理 -/
inductive UniqueBounded (n : Nat) : List Nat → Prop
  | nil : UniqueBounded n []
  | cons {x : Nat} {xs : List Nat} : x < n → (∀ y ∈ xs, y ≠ x) → UniqueBounded n xs → UniqueBounded n (x :: xs)

def countZerosList (A : List Nat) (v : Nat → Nat) : Nat :=
  match A with
  | [] => 0
  | i :: rest => (if v i = 0 then 1 else 0) + countZerosList rest v

def sumZiList {F : Type} [Lean.Grind.Field F] (q : Nat) (A : List Nat) (v : Nat → Nat) : F :=
  match A with
  | [] => 0
  | i :: rest => ziF q i v + sumZiList q rest v

def noZeroListF {F : Type} [Lean.Grind.Field F] (B : List Nat) (v : Nat → Nat) : F :=
  match B with
  | [] => 1
  | i :: rest => (if v i = 0 then 0 else 1) * noZeroListF rest v

theorem sumZiList_eq_centered {F : Type} [Lean.Grind.Field F] (q : Nat) (A : List Nat) (v : Nat → Nat) :
    sumZiList (F := F) q A v = zCast (q : Int) * zCast (countZerosList A v : Int) - zCast (A.length : Int) := by
  induction A with
  | nil => simp [sumZiList, countZerosList]; grind
  | cons i rest ih =>
    simp only [sumZiList, countZerosList, List.length_cons, ih, ziF]
    have h_len : (zCast ((rest.length + 1 : Nat) : Int) : F) = zCast (rest.length : Int) + 1 := by
      unfold zCast; grind
    rw [h_len]
    by_cases h0 : v i = 0
    · simp only [h0, ↓reduceIte]
      have hc : (zCast ((1 + countZerosList rest v : Nat) : Int) : F) = 1 + zCast (countZerosList rest v : Int) := by
        unfold zCast; grind
      rw [hc]; grind
    · simp only [h0, ↓reduceIte, Nat.zero_add]; grind

theorem sumZiList_indep_of_not_mem {F : Type} [Lean.Grind.Field F] (q : Nat) (A : List Nat)
    (v1 v2 : Nat → Nat) (h_agree : ∀ y ∈ A, v1 y = v2 y) :
    sumZiList (F := F) q A v1 = sumZiList q A v2 := by
  induction A with
  | nil => rfl
  | cons i rest ih =>
    simp only [sumZiList, ziF, h_agree i (List.mem_cons_self ..),
      ih (fun y hy => h_agree y (List.mem_cons_of_mem i hy))]

theorem noZeroListF_indep {F : Type} [Lean.Grind.Field F] (B : List Nat)
    (v1 v2 : Nat → Nat) (h_agree : ∀ y ∈ B, v1 y = v2 y) :
    noZeroListF (F := F) B v1 = noZeroListF B v2 := by
  induction B with
  | nil => rfl
  | cons i rest ih =>
    simp only [noZeroListF, h_agree i (List.mem_cons_self ..),
      ih (fun y hy => h_agree y (List.mem_cons_of_mem i hy))]

theorem uniqueBounded_mem_lt {n : Nat} {L : List Nat} (hL : UniqueBounded n L) : ∀ z ∈ L, z < n := by
  induction hL with
  | nil => intro _ hz; nomatch hz
  | @cons a as ha _ _ iha =>
    intro z hz; rcases List.mem_cons.mp hz with rfl | h_in
    · exact ha
    · exact iha z h_in

/-- **任意无重 `L`-元子集上的精确方差恒等式**：`E[(q * Z_A - |A|)²] = |A| * (q - 1)`！ -/
theorem sumZiList_second_momentF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q n : Nat) (hq : 2 ≤ q) {A : List Nat} (hA : UniqueBounded n A) :
    avgSpaceF (F := F) q n (fun v => sumZiList q A v * sumZiList q A v) =
      zCast (A.length : Int) * (zCast (q : Int) - 1) := by
  have hq1 : 1 ≤ q := by omega
  induction hA with
  | nil =>
    simp only [sumZiList, List.length_nil]
    have : (fun _ : Nat → Nat => (0 : F) * 0) = (fun _ => 0) := funext fun _ => by grind
    rw [this, avgSpaceF_const q hq1 n 0]; unfold zCast; grind
  | @cons x xs hx h_not_in hxs ih =>
    simp only [sumZiList, List.length_cons]
    have h_expand : (fun v => (ziF (F := F) q x v + sumZiList q xs v) * (ziF q x v + sumZiList q xs v)) =
                    (fun v => ziF q x v * ziF q x v +
                              (2 * (sumZiList q xs v * ziF q x v) + sumZiList q xs v * sumZiList q xs v)) := by
      funext v; grind
    rw [h_expand, avgSpaceF_add q hq1 n, avgSpaceF_add q hq1 n, avgSpaceF_mul_const q hq1 n]
    obtain ⟨hm1, hm2, _⟩ := ziF_moments (F := F) q n x hq hx
    have h_cross : avgSpaceF (F := F) q n (fun v => sumZiList q xs v * ziF q x v) = 0 := by
      have hf := avgSpaceF_factor_disjoint (F := F) q hq1 (fun idx => decide (idx = x)) n
        (sumZiList q xs) (ziF q x)
        (fun v1 v2 hv => sumZiList_indep_of_not_mem q xs v1 v2 (fun y hy =>
          hv y (uniqueBounded_mem_lt hxs y hy) (decide_eq_false (h_not_in y hy))))
        (fun v1 v2 hv => by
          have h_eq : v1 x = v2 x := hv x hx (decide_eq_true rfl)
          simp [ziF, h_eq])
      rw [hf, hm1]; grind
    rw [hm2, h_cross, ih]
    have h_len : (zCast ((xs.length + 1 : Nat) : Int) : F) = zCast (xs.length : Int) + 1 := by unfold zCast; grind
    rw [h_len]; grind

/-- **Chebyshev 半概率下界定理**：当 `|A| = L`, `q * r < L` 且 `2 * L * (q - 1) ≤ (L - q * r)²` 时，
    `E[1_{countZerosList A ≥ r}] ≥ 1 / 2`！ -/
def hasRZerosF {F : Type} [Lean.Grind.Field F] (A : List Nat) (r : Nat) (v : Nat → Nat) : F :=
  if r ≤ countZerosList A v then 1 else 0

theorem chebyshev_half_probF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q n L r : Nat) (hq : 2 ≤ q) {A : List Nat} (hA : UniqueBounded n A) (hL : A.length = L)
    (h_qr : q * r < L) (h_cheb : 2 * L * (q - 1) ≤ (L - q * r) * (L - q * r)) :
    (1 : F) / 2 ≤ avgSpaceF q n (hasRZerosF A r) := by
  have _h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hq1 : 1 ≤ q := by omega
  let gap := L - q * r
  have h_gap_pos : 0 < gap := by dsimp [gap]; omega
  let gapSqF : F := zCast ((gap * gap : Nat) : Int)
  have h_gapSq_pos : (0 : F) < gapSqF := zCast_pos_of_pos (by
    have : 1 ≤ gap * gap := Nat.mul_le_mul h_gap_pos h_gap_pos; omega)
  -- 逐点不等式：(1 - hasRZerosF A r v) * gap² ≤ (sumZiList q A v)²！
  have h_pt : ∀ v, (∀ i < n, v i < q) →
      (1 - hasRZerosF (F := F) A r v) * gapSqF ≤ sumZiList q A v * sumZiList q A v := by
    intro v _
    unfold hasRZerosF
    by_cases h_ge : r ≤ countZerosList A v
    · simp only [h_ge, ↓reduceIte]
      have h_sq := sq_nonneg_F (sumZiList (F := F) q A v)
      grind
    · simp only [h_ge, ↓reduceIte]
      rw [sumZiList_eq_centered, hL]
      have h_z_lt : q * countZerosList A v ≤ q * r := Nat.mul_le_mul_left q (by omega)
      have h_diff_ge : (gap : Int) ≤ (L : Int) - (q : Int) * (countZerosList A v : Int) := by
        dsimp [gap]; omega
      have h_sq_int : ((gap * gap : Nat) : Int) ≤
          ((q : Int) * (countZerosList A v : Int) - (L : Int)) *
          ((q : Int) * (countZerosList A v : Int) - (L : Int)) := by
        have hp := Int.mul_le_mul h_diff_ge h_diff_ge (by omega) (by omega)
        grind
      have h_sqF := zCast_le_of_le (F := F) h_sq_int
      dsimp [gapSqF]
      unfold zCast at h_sqF ⊢; grind
  have h_exp_le := avgSpaceF_mono q hq1 n _ _ h_pt
  rw [sumZiList_second_momentF q n hq hA, hL] at h_exp_le
  -- 左端线性展开：E[(1 - X) * gapSqF] = gapSqF * (1 - E[X])！
  have h_lhs_eq : avgSpaceF q n (fun v => (1 - hasRZerosF (F := F) A r v) * gapSqF) =
                  gapSqF - gapSqF * avgSpaceF q n (hasRZerosF A r) := by
    have h_fn : (fun v => (1 - hasRZerosF (F := F) A r v) * gapSqF) =
                (fun v => gapSqF + (-gapSqF) * hasRZerosF A r v) := funext fun _ => by grind
    rw [h_fn, avgSpaceF_add q hq1 n, avgSpaceF_const q hq1 n, avgSpaceF_mul_const q hq1 n]; grind
  rw [h_lhs_eq] at h_exp_le
  have h_chebF : 2 * (zCast (L : Int) * (zCast (q : Int) - 1)) ≤ gapSqF := by
    have h_int : 2 * ((L : Int) * ((q : Int) - 1)) ≤ ((gap * gap : Nat) : Int) := by
      have h0 := Int.ofNat_le.mpr h_cheb
      have hl : ((2 * L * (q - 1) : Nat) : Int) = 2 * ((L : Int) * ((q - 1 : Nat) : Int)) := by simp; grind
      have hqm1 : ((q - 1 : Nat) : Int) = (q : Int) - 1 := by omega
      dsimp [gap]; rw [hl, hqm1] at h0; exact h0
    have hF := zCast_le_of_le (F := F) h_int
    dsimp [gapSqF]; unfold zCast at hF ⊢; grind
  exact Classical.byContradiction fun h_lt => by
    have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left
      (show avgSpaceF q n (hasRZerosF (F := F) A r) < (1 : F) / 2 by grind) h_gapSq_pos
    grind

/-- **非零存活精确概率定理**：`E[noZeroListF B] = ((q - 1) / q)^|B|` -/
theorem noZeroListF_probF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q n : Nat) (hq : 2 ≤ q) {B : List Nat} (hB : UniqueBounded n B) :
    avgSpaceF (F := F) q n (noZeroListF B) =
      powF ((zCast (q : Int) - 1) / zCast (q : Int)) B.length := by
  have hq1 : 1 ≤ q := by omega
  induction hB with
  | nil =>
    simp only [noZeroListF, List.length_nil, powF]
    exact avgSpaceF_const q hq1 n 1
  | @cons x xs hx h_not_in hxs ih =>
    simp only [noZeroListF, List.length_cons, powF]
    have hf := avgSpaceF_factor_disjoint (F := F) q hq1 (fun idx => decide (idx = x)) n
      (noZeroListF xs) (fun v => if v x = 0 then (0 : F) else 1)
      (fun v1 v2 hv => noZeroListF_indep xs v1 v2 (fun y hy =>
        hv y (uniqueBounded_mem_lt hxs y hy) (decide_eq_false (h_not_in y hy))))
      (fun v1 v2 hv => by simp [hv x hx (decide_eq_true rfl)])
    have h_comm : (fun v => (if v x = 0 then (0 : F) else 1) * noZeroListF xs v) =
                  (fun v => noZeroListF xs v * (if v x = 0 then (0 : F) else 1)) := funext fun _ => by grind
    rw [h_comm, hf, ih, (ziF_moments (F := F) q n x hq hx).2.2]; grind

/-! ### 4. Part B（三）：非网点分桶连续切块算法 `chopAllBuckets` 与多组独立失败概率上界 -/

def rangeFrom : Nat → Nat → List Nat
  | _, 0 => []
  | s, k + 1 => s :: rangeFrom (s + 1) k

theorem mem_rangeFrom_iff (s k x : Nat) : x ∈ rangeFrom s k ↔ (s ≤ x ∧ x < s + k) := by
  induction k generalizing s with
  | zero => simp [rangeFrom]
  | succ k' ih =>
    simp only [rangeFrom, List.mem_cons, ih (s + 1)]
    omega

theorem mem_rangeFrom0_iff (n x : Nat) : x ∈ rangeFrom 0 n ↔ x < n := by
  rw [mem_rangeFrom_iff]; omega

def SortedLt : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ SortedLt xs

theorem sortedLt_rangeFrom (s k : Nat) : SortedLt (rangeFrom s k) := by
  induction k generalizing s with
  | zero => simp [rangeFrom, SortedLt]
  | succ k' ih =>
    simp only [rangeFrom, SortedLt]
    refine ⟨fun y hy => ?_, ih (s + 1)⟩
    have := (mem_rangeFrom_iff (s + 1) k' y).mp hy
    omega

theorem sortedLt_filter (p : Nat → Bool) {xs : List Nat} (h : SortedLt xs) : SortedLt (xs.filter p) := by
  induction xs with
  | nil => simp [SortedLt]
  | cons x rest ih =>
    obtain ⟨h_lt, h_rest⟩ := h
    simp only [List.filter]
    cases p x
    · exact ih h_rest
    · refine ⟨fun y hy => h_lt y (List.mem_filter.mp hy).1, ih h_rest⟩

theorem uniqueBounded_of_sortedLt (n : Nat) {xs : List Nat} (hs : SortedLt xs) (hb : ∀ x ∈ xs, x < n) :
    UniqueBounded n xs := by
  induction xs with
  | nil => exact UniqueBounded.nil
  | cons x rest ih =>
    obtain ⟨h_lt, h_rest⟩ := hs
    refine UniqueBounded.cons (hb x (List.mem_cons_self ..)) (fun y hy => ?_)
      (ih h_rest (fun y hy => hb y (List.mem_cons_of_mem x hy)))
    have := h_lt y hy; omega

theorem sortedLt_append_bounds {a b c : List Nat} (h : SortedLt (a ++ b ++ c)) :
    (∀ x ∈ a, ∀ y ∈ b, x < y) ∧ (∀ x ∈ b, ∀ y ∈ c, x < y) ∧ SortedLt b := by
  have h_split2 : ∀ {u w : List Nat}, SortedLt (u ++ w) → (∀ x ∈ u, ∀ y ∈ w, x < y) ∧ SortedLt w := by
    intro u
    induction u with
    | nil => intro w hw; exact ⟨(fun _ hx => nomatch hx), hw⟩
    | cons x us ih =>
      intro w hw
      simp only [List.cons_append, SortedLt] at hw
      obtain ⟨hx_all, hus_w⟩ := hw
      obtain ⟨ih_lt, ih_w⟩ := ih hus_w
      refine ⟨fun z hz y hy => ?_, ih_w⟩
      rcases List.mem_cons.mp hz with rfl | h_in
      · exact hx_all y (List.mem_append_right us hy)
      · exact ih_lt z h_in y hy
  rw [List.append_assoc] at h
  obtain ⟨h_a_bc, h_bc⟩ := h_split2 h
  obtain ⟨h_b_c, _⟩ := h_split2 h_bc
  have h_b_sorted : ∀ {u w : List Nat}, SortedLt (u ++ w) → SortedLt u := by
    intro u; induction u with
    | nil => intros; trivial
    | cons x us ih =>
      intro w hw; simp only [List.cons_append, SortedLt] at hw ⊢
      exact ⟨fun y hy => hw.1 y (List.mem_append_left w hy), ih hw.2⟩
  exact ⟨fun x hx y hy => h_a_bc x hx y (List.mem_append_left c hy), h_b_c, h_b_sorted h_bc⟩

/-- 从严格递增列表 `xs` 头部切出恰含 `k` 个非网点的最短前缀 `pref`：`xs = pref ++ suf` -/
def splitPrefixL (isNet : Nat → Bool) : Nat → List Nat → Option (List Nat × List Nat)
  | 0, xs => some ([], xs)
  | _ + 1, [] => none
  | k + 1, x :: xs =>
    let step := if isNet x then splitPrefixL isNet (k + 1) xs else splitPrefixL isNet k xs
    match step with
    | none => none
    | some (pref, suf) => some (x :: pref, suf)

theorem splitPrefixL_some_spec (isNet : Nat → Bool) :
    ∀ (k : Nat) (xs pref suf : List Nat),
      splitPrefixL isNet k xs = some (pref, suf) →
      pref ++ suf = xs ∧ (pref.filter (fun i => !isNet i)).length = k := by
  intro k xs
  induction xs generalizing k with
  | nil =>
    intro pref suf h
    cases k with
    | zero =>
      simp only [splitPrefixL] at h
      injection h with hp_eq
      injection hp_eq with hp hs
      subst hp; subst hs; simp
    | succ _ => simp [splitPrefixL] at h
  | cons x rest ih =>
    intro pref suf h
    cases k with
    | zero =>
      simp only [splitPrefixL] at h
      injection h with hp_eq
      injection hp_eq with hp hs
      subst hp; subst hs; simp
    | succ k' =>
      unfold splitPrefixL at h
      by_cases hx : isNet x = true
      · simp only [hx, ↓reduceIte] at h
        cases h_rec : splitPrefixL isNet (k' + 1) rest with
        | none => rw [h_rec] at h; nomatch h
        | some pair =>
          rw [h_rec] at h
          obtain ⟨p1, s1⟩ := pair
          injection h with hp_eq
          injection hp_eq with hp hs
          subst hp; subst hs
          obtain ⟨h_app, h_cnt⟩ := ih (k' + 1) p1 s1 h_rec
          simp [List.filter, hx, h_app, h_cnt]
      · have hxf : isNet x = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte] at h
        cases h_rec : splitPrefixL isNet k' rest with
        | none => rw [h_rec] at h; nomatch h
        | some pair =>
          rw [h_rec] at h
          obtain ⟨p1, s1⟩ := pair
          injection h with hp_eq
          injection hp_eq with hp hs
          subst hp; subst hs
          obtain ⟨h_app, h_cnt⟩ := ih k' p1 s1 h_rec
          simp [List.filter, hxf, h_app, h_cnt]

theorem splitPrefixL_none_lt (isNet : Nat → Bool) :
    ∀ (k : Nat) (xs : List Nat),
      splitPrefixL isNet k xs = none →
      (xs.filter (fun i => !isNet i)).length < k := by
  intro k
  induction k with
  | zero => intro xs h; simp [splitPrefixL] at h
  | succ k' ih =>
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons x rest ihr =>
      intro h
      unfold splitPrefixL at h
      by_cases hx : isNet x = true
      · simp only [hx, ↓reduceIte] at h
        cases h_rec : splitPrefixL isNet (k' + 1) rest with
        | none =>
          have h_lt := ihr h_rec
          simp [List.filter, hx, h_lt]
        | some pair => rw [h_rec] at h; nomatch h
      · have hxf : isNet x = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte] at h
        cases h_rec : splitPrefixL isNet k' rest with
        | none =>
          have h_lt := ih rest h_rec
          simp [List.filter, hxf]; omega
        | some pair => rw [h_rec] at h; nomatch h

def chopSingleBucket (isNet : Nat → Bool) (L : Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | fuel + 1, xs =>
    match splitPrefixL isNet L xs with
    | none => []
    | some (pref, suf) => pref :: chopSingleBucket isNet L fuel suf

/-- 单桶切块的四大核心性质：每块是 `xs` 的连续非空子段且含恰 `L` 个非网点、块间两两严格有序不交、
    网点总数 `≤` 桶内网点数、非网点覆盖余项 `< L`！ -/
def PairwiseDisjointLists : List (List Nat) → Prop
  | [] => True
  | c :: cs => (∀ d ∈ cs, ∀ x ∈ c, ∀ y ∈ d, x ≠ y) ∧ PairwiseDisjointLists cs

def sumNetLengths (isNet : Nat → Bool) : List (List Nat) → Nat
  | [] => 0
  | c :: cs => (c.filter isNet).length + sumNetLengths isNet cs

theorem filter_append_len {α : Type} (p : α → Bool) (a b : List α) :
    ((a ++ b).filter p).length = (a.filter p).length + (b.filter p).length := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.filter]
    cases hpx : p x <;> simp <;> omega

theorem chopSingleBucket_spec (isNet : Nat → Bool) (L : Nat) (hL : 1 ≤ L) :
    ∀ (fuel : Nat) (xs : List Nat),
      xs.length ≤ fuel →
      SortedLt xs →
      let chunks := chopSingleBucket isNet L fuel xs
      (∀ c ∈ chunks, (∃ bef aft, bef ++ c ++ aft = xs) ∧ (c.filter (fun i => !isNet i)).length = L) ∧
      (∀ c ∈ chunks, ∀ x ∈ c, x ∈ xs) ∧
      PairwiseDisjointLists chunks ∧
      sumNetLengths isNet chunks ≤ (xs.filter isNet).length ∧
      (xs.filter (fun i => !isNet i)).length < L * (chunks.length + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs h_len _
    cases xs with
    | nil =>
      simp [chopSingleBucket, PairwiseDisjointLists, sumNetLengths]
      omega
    | cons _ _ => simp at h_len
  | succ fuel' ih =>
    intro xs h_len h_sort
    dsimp only [chopSingleBucket]
    cases h_sp : splitPrefixL isNet L xs with
    | none =>
      have h_rem := splitPrefixL_none_lt isNet L xs h_sp
      simp only [List.length_nil, Nat.zero_add, Nat.mul_one]
      refine ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), trivial, by simp [sumNetLengths], h_rem⟩
    | some pair =>
      obtain ⟨pref, suf⟩ := pair
      dsimp only
      obtain ⟨h_app, h_pref_non⟩ := splitPrefixL_some_spec isNet L xs pref suf h_sp
      have h_pref_pos : 0 < pref.length := by
        cases pref with
        | nil => simp at h_pref_non; omega
        | cons _ _ => simp
      have h_xs_len : pref.length + suf.length = xs.length := by rw [← List.length_append, h_app]
      have h_suf_fuel : suf.length ≤ fuel' := by omega
      have h_app3 : ([] : List Nat) ++ pref ++ suf = xs := by simp [h_app]
      have h_sort_all : SortedLt ([] ++ pref ++ suf) := by rw [h_app3]; exact h_sort
      obtain ⟨_, h_pref_lt_suf, _⟩ := sortedLt_append_bounds h_sort_all
      have h_suf_sort : SortedLt suf := by
        have h2 : SortedLt (pref ++ suf ++ []) := by simp [h_app, h_sort]
        exact (sortedLt_append_bounds (a := pref) (b := suf) (c := []) h2).2.2
      have ih_res := ih suf h_suf_fuel h_suf_sort
      dsimp only at ih_res
      obtain ⟨ih_seg, ih_mem, ih_disj, ih_net, ih_cnt⟩ := ih_res
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | h_tail
        · exact ⟨⟨[], suf, h_app3⟩, h_pref_non⟩
        · obtain ⟨⟨bef, aft, h_ba⟩, h_cL⟩ := ih_seg c h_tail
          refine ⟨⟨pref ++ bef, aft, ?_⟩, h_cL⟩
          rw [List.append_assoc pref bef, List.append_assoc pref (bef ++ c), h_ba, h_app]
      · intro c hc x hx
        rcases List.mem_cons.mp hc with rfl | h_tail
        · rw [← h_app]; exact List.mem_append_left suf hx
        · rw [← h_app]; exact List.mem_append_right pref (ih_mem c h_tail x hx)
      · simp only [PairwiseDisjointLists]
        refine ⟨fun d hd x hx y hy => ?_, ih_disj⟩
        have hy_suf := ih_mem d hd y hy
        have := h_pref_lt_suf x hx y hy_suf
        omega
      · simp only [sumNetLengths]
        have h_net_split : (xs.filter isNet).length = (pref.filter isNet).length + (suf.filter isNet).length := by
          rw [← h_app, filter_append_len]
        omega
      · simp only [List.length_cons]
        have h_non_split : (xs.filter (fun i => !isNet i)).length =
            L + (suf.filter (fun i => !isNet i)).length := by
          rw [← h_app, filter_append_len, h_pref_non]
        have h_mul : L * ((chopSingleBucket isNet L fuel' suf).length + 1) + L =
                     L * ((chopSingleBucket isNet L fuel' suf).length + 1 + 1) := by grind
        omega

/-- 跨 `b = 0..numBuckets-1` 拼接全部前缀桶的切块 -/
def chopBucketsUpTo (n L : Nat) (bucketOf : Nat → Nat) (isNet : Nat → Bool) : Nat → List (List Nat)
  | 0 => []
  | b + 1 =>
    let xs := (rangeFrom 0 n).filter (fun i => decide (bucketOf i = b))
    chopBucketsUpTo n L bucketOf isNet b ++ chopSingleBucket isNet L n xs

theorem pairwiseDisjoint_append {l1 l2 : List (List Nat)}
    (h1 : PairwiseDisjointLists l1) (h2 : PairwiseDisjointLists l2)
    (h_cross : ∀ c1 ∈ l1, ∀ c2 ∈ l2, ∀ x ∈ c1, ∀ y ∈ c2, x ≠ y) :
    PairwiseDisjointLists (l1 ++ l2) := by
  induction l1 with
  | nil => exact h2
  | cons c cs ih =>
    obtain ⟨hc_cs, hcs⟩ := h1
    simp only [List.cons_append, PairwiseDisjointLists]
    refine ⟨fun d hd x hx y hy => ?_, ih hcs (fun c1 hc1 => h_cross c1 (List.mem_cons_of_mem c hc1))⟩
    rcases List.mem_append.mp hd with hd1 | hd2
    · exact hc_cs d hd1 x hx y hy
    · exact h_cross c (List.mem_cons_self ..) d hd2 x hx y hy

theorem sumNetLengths_append (isNet : Nat → Bool) (l1 l2 : List (List Nat)) :
    sumNetLengths isNet (l1 ++ l2) = sumNetLengths isNet l1 + sumNetLengths isNet l2 := by
  induction l1 with
  | nil => simp [sumNetLengths]
  | cons c cs ih => simp only [List.cons_append, sumNetLengths, ih]; omega

theorem bucket_partition_counts (n : Nat) (bucketOf : Nat → Nat) (p : Nat → Bool) :
    ∀ B : Nat,
      ((rangeFrom 0 n).filter (fun i => decide (bucketOf i < B) && p i)).length =
      match B with
      | 0 => 0
      | b + 1 =>
        ((rangeFrom 0 n).filter (fun i => decide (bucketOf i < b) && p i)).length +
        (((rangeFrom 0 n).filter (fun i => decide (bucketOf i = b))).filter p).length := by
  intro B
  cases B with
  | zero =>
    have : ((rangeFrom 0 n).filter (fun i => decide (bucketOf i < 0) && p i)) = [] := by
      simp
    rw [this]; rfl
  | succ b =>
    -- 对任意列表 xs 证明 `< b + 1` 的过滤长度等于 `< b` 加 `= b`！
    have h_gen : ∀ xs : List Nat,
        (xs.filter (fun i => decide (bucketOf i < b + 1) && p i)).length =
        (xs.filter (fun i => decide (bucketOf i < b) && p i)).length +
        ((xs.filter (fun i => decide (bucketOf i = b))).filter p).length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x rs ih =>
        have h_fc : ∀ (q : Nat → Bool) (y : Nat) (ys : List Nat),
            ((y :: ys).filter q).length = (if q y then 1 else 0) + (ys.filter q).length := by
          intro q y ys; simp only [List.filter]; cases q y <;> simp only [List.length_cons, ↓reduceIte, Bool.false_eq_true] <;> omega
        rw [h_fc _ x rs, h_fc _ x rs]
        by_cases heq : bucketOf x = b
        · have hlt : ¬ (bucketOf x < b) := by omega
          have hlt1 : bucketOf x < b + 1 := by omega
          have h_eq_f : (x :: rs).filter (fun i => decide (bucketOf i = b)) =
                        x :: rs.filter (fun i => decide (bucketOf i = b)) := by
            simp only [List.filter, decide_eq_true heq]
          rw [h_eq_f, h_fc p x]
          simp only [decide_eq_true hlt1, decide_eq_false hlt, Bool.true_and, Bool.false_and]
          cases p x <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        · have h_ne_f : (x :: rs).filter (fun i => decide (bucketOf i = b)) =
                        rs.filter (fun i => decide (bucketOf i = b)) := by
            simp only [List.filter, decide_eq_false heq]
          rw [h_ne_f]
          by_cases hlt : bucketOf x < b
          · have hlt1 : bucketOf x < b + 1 := by omega
            simp only [decide_eq_true hlt, decide_eq_true hlt1, Bool.true_and]
            cases p x <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
          · have hnot1 : ¬ (bucketOf x < b + 1) := by omega
            simp only [decide_eq_false hlt, decide_eq_false hnot1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            omega
    exact h_gen (rangeFrom 0 n)

theorem filter_len_le (xs : List Nat) (p : Nat → Bool) : (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x rs ih => simp only [List.filter]; cases p x <;> simp <;> omega

theorem rangeFrom_length (s k : Nat) : (rangeFrom s k).length = k := by
  induction k generalizing s with
  | zero => rfl
  | succ k' ih => simp [rangeFrom, ih (s + 1)]

theorem filter_partition_len (xs : List Nat) (p : Nat → Bool) :
    (xs.filter p).length + (xs.filter (fun i => !p i)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rs ih => simp only [List.filter]; cases p x <;> simp <;> omega

/-- **全桶切块汇总定理**：对 `numBuckets` 个桶（`∀ i < n, bucketOf i < numBuckets`）与 `1 ≤ L`，
    `chunks = chopBucketsUpTo n L bucketOf isNet numBuckets` 满足：
    1. 每块 `c ∈ chunks` 均属于某个单桶 `b < numBuckets`，严格递增（故 `UniqueBounded n`）、非空（首元 `v0`、末元 `z0`），
       含恰 `L` 个非网点，且 **`{i < n | bucketOf i = b ∧ v0 ≤ i ∧ i ≤ z0} ⊆ c`**（区间完整捕获性质！）；
    2. 块与块之间两两完全不交 `PairwiseDisjointLists chunks`；
    3. 全部块内网点数之和 `sumNetLengths isNet chunks ≤ ((rangeFrom 0 n).filter isNet).length`；
    4. 块数下界：`n - ((rangeFrom 0 n).filter isNet).length ≤ L * (chunks.length + numBuckets)`！ -/
theorem chopBucketsUpTo_full_spec (n L : Nat) (hL : 1 ≤ L)
    (bucketOf : Nat → Nat) (isNet : Nat → Bool) :
    ∀ (B : Nat),
      let chunks := chopBucketsUpTo n L bucketOf isNet B
      (∀ c ∈ chunks,
        UniqueBounded n (c.filter (fun i => !isNet i)) ∧
        UniqueBounded n (c.filter isNet) ∧
        (c.filter (fun i => !isNet i)).length = L ∧
        (∃ b < B, ∃ v0 z0 : Nat,
          v0 ≤ z0 ∧ z0 < n ∧
          (∀ x ∈ c, bucketOf x = b ∧ v0 ≤ x ∧ x ≤ z0) ∧
          (∀ i < n, bucketOf i = b → v0 ≤ i → i ≤ z0 → i ∈ c))) ∧
      (∀ c ∈ chunks, ∀ x ∈ c, bucketOf x < B ∧ x < n) ∧
      PairwiseDisjointLists chunks ∧
      sumNetLengths isNet chunks ≤ ((rangeFrom 0 n).filter (fun i => decide (bucketOf i < B) && isNet i)).length ∧
      ((rangeFrom 0 n).filter (fun i => decide (bucketOf i < B) && !isNet i)).length ≤ L * (chunks.length + B) := by
  intro B
  induction B with
  | zero =>
    simp [chopBucketsUpTo, PairwiseDisjointLists, sumNetLengths]
  | succ b ih =>
    dsimp only at ih
    obtain ⟨ih_c, ih_mem, ih_disj, ih_net, ih_non⟩ := ih
    let xs := (rangeFrom 0 n).filter (fun i => decide (bucketOf i = b))
    have hxs_len : xs.length ≤ n := by
      have := filter_len_le (rangeFrom 0 n) (fun i => decide (bucketOf i = b))
      rw [rangeFrom_length] at this; exact this
    have hxs_sort : SortedLt xs := sortedLt_filter _ (sortedLt_rangeFrom 0 n)
    have h_sp := chopSingleBucket_spec isNet L hL n xs hxs_len hxs_sort
    dsimp only at h_sp
    obtain ⟨hs_seg, hs_mem, hs_disj, hs_net, hs_non⟩ := h_sp
    let prev := chopBucketsUpTo n L bucketOf isNet b
    let cur := chopSingleBucket isNet L n xs
    dsimp only [chopBucketsUpTo]
    change _ ∧ _ ∧ PairwiseDisjointLists (prev ++ cur) ∧ _ ∧ _
    have h_cur_info : ∀ c ∈ cur, ∀ x ∈ c, bucketOf x = b ∧ x < n := by
      intro c hc x hx
      have h_in_xs := hs_mem c hc x hx
      simp only [xs, List.mem_filter, mem_rangeFrom0_iff, decide_eq_true_eq] at h_in_xs
      exact ⟨h_in_xs.2, h_in_xs.1⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc_prev | hc_cur
      · obtain ⟨u1, u2, hL_c, ⟨b0, hb0, v0, z0, hvz, hzn, h_in_c, h_cov⟩⟩ := ih_c c hc_prev
        exact ⟨u1, u2, hL_c, ⟨b0, by omega, v0, z0, hvz, hzn, h_in_c, h_cov⟩⟩
      · obtain ⟨⟨bef, aft, h_ba⟩, h_c_L⟩ := hs_seg c hc_cur
        have h_sort_ba : SortedLt (bef ++ c ++ aft) := by rw [h_ba]; exact hxs_sort
        obtain ⟨h_bef_c, h_c_aft, hc_sort⟩ := sortedLt_append_bounds h_sort_ba
        have hc_lt_n : ∀ x ∈ c, x < n := fun x hx => (h_cur_info c hc_cur x hx).2
        have u_non : UniqueBounded n (c.filter (fun i => !isNet i)) :=
          uniqueBounded_of_sortedLt n (sortedLt_filter _ hc_sort) (fun x hx => hc_lt_n x (List.mem_filter.mp hx).1)
        have u_net : UniqueBounded n (c.filter isNet) :=
          uniqueBounded_of_sortedLt n (sortedLt_filter _ hc_sort) (fun x hx => hc_lt_n x (List.mem_filter.mp hx).1)
        -- c 非空（因为 (c.filter (!isNet)).length = L ≥ 1），提取首元 v0 与末元 z0！
        have hc_ne : c ≠ [] := fun h_nil => by subst h_nil; simp at h_c_L; omega
        -- 证非空严格递增列表必有首元 v0 ∈ c 与末元 z0 ∈ c 使 ∀ x ∈ c, v0 ≤ x ∧ x ≤ z0！
        have h_min_max : ∀ {ys : List Nat}, ys ≠ [] → SortedLt ys →
            ∃ v0 z0 : Nat, v0 ∈ ys ∧ z0 ∈ ys ∧ v0 ≤ z0 ∧ ∀ x ∈ ys, v0 ≤ x ∧ x ≤ z0 := by
          intro ys
          induction ys with
          | nil => intro h; exact False.elim (h rfl)
          | cons y rs ihr =>
            intro _ hy_s
            obtain ⟨hy_lt, hrs_s⟩ := hy_s
            cases rs with
            | nil =>
              refine ⟨y, y, List.mem_cons_self .., List.mem_cons_self .., Nat.le_refl y, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | h_in
              · exact ⟨Nat.le_refl x, Nat.le_refl x⟩
              · nomatch h_in
            | cons r2 rs' =>
              obtain ⟨v1, z1, hv1, hz1, hvz1, h_all1⟩ := ihr (by simp) hrs_s
              have hy_v1 : y < v1 := hy_lt v1 hv1
              refine ⟨y, z1, List.mem_cons_self .., List.mem_cons_of_mem y hz1, by omega, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | h_in
              · exact ⟨Nat.le_refl x, by omega⟩
              · have := h_all1 x h_in; exact ⟨by omega, this.2⟩
        obtain ⟨v0, z0, hv0_in, hz0_in, hvz0, hc_bounds⟩ := h_min_max hc_ne hc_sort
        refine ⟨u_non, u_net, h_c_L, ⟨b, by omega, v0, z0, hvz0, hc_lt_n z0 hz0_in, ?_, ?_⟩⟩
        · intro x hx
          exact ⟨(h_cur_info c hc_cur x hx).1, (hc_bounds x hx).1, (hc_bounds x hx).2⟩
        · intro i hi_lt hi_b hi_lo hi_hi
          have hi_xs : i ∈ xs := by
            simp only [xs, List.mem_filter, mem_rangeFrom0_iff, decide_eq_true_eq]
            exact ⟨hi_lt, hi_b⟩
          rw [← h_ba] at hi_xs
          rcases List.mem_append.mp hi_xs with h_bc | h_aft
          · rcases List.mem_append.mp h_bc with h_bef | h_in_c
            · have := h_bef_c i h_bef v0 hv0_in; omega
            · exact h_in_c
          · have := h_c_aft z0 hz0_in i h_aft; omega
    · intro c hc x hx
      rcases List.mem_append.mp hc with hc1 | hc2
      · obtain ⟨hb0, hxn⟩ := ih_mem c hc1 x hx; exact ⟨by omega, hxn⟩
      · obtain ⟨hbb, hxn⟩ := h_cur_info c hc2 x hx; exact ⟨by omega, hxn⟩
    · apply pairwiseDisjoint_append ih_disj hs_disj
      intro c1 hc1 c2 hc2 x hx y hy heq
      subst heq
      have h1 := (ih_mem c1 hc1 x hx).1
      have h2 := (h_cur_info c2 hc2 x hy).1
      omega
    · rw [sumNetLengths_append, bucket_partition_counts n bucketOf isNet (b + 1)]
      dsimp only [prev, cur, xs] at ih_net hs_net ⊢
      omega
    · rw [bucket_partition_counts n bucketOf (fun i => !isNet i) (b + 1), List.length_append]
      dsimp only [prev, cur, xs] at ih_non hs_non ⊢
      have : L * (((chopBucketsUpTo n L bucketOf isNet b).length +
                   (chopSingleBucket isNet L n ((rangeFrom 0 n).filter (fun i => decide (bucketOf i = b)))).length) + (b + 1)) =
             L * ((chopBucketsUpTo n L bucketOf isNet b).length + b) +
             L * ((chopSingleBucket isNet L n ((rangeFrom 0 n).filter (fun i => decide (bucketOf i = b)))).length + 1) := by grind
      omega

/-- 多组全失败指示函数：`∏_{c ∈ chunks} (1 - hasRZerosF A_c r * noZeroListF B_c)` -/
def groupFailF {F : Type} [Lean.Grind.Field F] (isNet : Nat → Bool) (r : Nat) (c : List Nat) (v : Nat → Nat) : F :=
  1 - hasRZerosF (c.filter (fun i => !isNet i)) r v * noZeroListF (c.filter isNet) v

def allChunksFailF {F : Type} [Lean.Grind.Field F] (isNet : Nat → Bool) (r : Nat) :
    List (List Nat) → (Nat → Nat) → F
  | [], _ => 1
  | c :: cs, v => groupFailF isNet r c v * allChunksFailF isNet r cs v

theorem groupFailF_indep {F : Type} [Lean.Grind.Field F] (isNet : Nat → Bool) (r : Nat) (c : List Nat)
    (v1 v2 : Nat → Nat) (h : ∀ x ∈ c, v1 x = v2 x) :
    groupFailF (F := F) isNet r c v1 = groupFailF isNet r c v2 := by
  unfold groupFailF hasRZerosF
  have hz_eq : ∀ ys : List Nat, (∀ x ∈ ys, v1 x = v2 x) → countZerosList ys v1 = countZerosList ys v2 := by
    intro ys; induction ys with
    | nil => intros; rfl
    | cons y rs ih =>
      intro hy; simp only [countZerosList, hy y (List.mem_cons_self ..),
        ih (fun z hz => hy z (List.mem_cons_of_mem y hz))]
  rw [hz_eq _ (fun x hx => h x (List.mem_filter.mp hx).1),
      noZeroListF_indep _ v1 v2 (fun x hx => h x (List.mem_filter.mp hx).1)]

theorem allChunksFailF_indep {F : Type} [Lean.Grind.Field F] (isNet : Nat → Bool) (r : Nat) (cs : List (List Nat))
    (v1 v2 : Nat → Nat) (h : ∀ c ∈ cs, ∀ x ∈ c, v1 x = v2 x) :
    allChunksFailF (F := F) isNet r cs v1 = allChunksFailF isNet r cs v2 := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [allChunksFailF,
      groupFailF_indep isNet r c v1 v2 (h c (List.mem_cons_self ..)),
      ih (fun d hd => h d (List.mem_cons_of_mem c hd))]

theorem groupFailF_bounds01 {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (isNet : Nat → Bool) (r : Nat) (c : List Nat) (v : Nat → Nat) :
    (0 : F) ≤ groupFailF isNet r c v ∧ groupFailF (F := F) isNet r c v ≤ 1 := by
  have _h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h_no01 : ∀ ys : List Nat, noZeroListF (F := F) ys v = 0 ∨ noZeroListF (F := F) ys v = 1 := by
    intro ys; induction ys with
    | nil => exact Or.inr rfl
    | cons y rs ih =>
      simp only [noZeroListF]
      rcases ih with h0 | h1
      · rw [h0]; split <;> left <;> grind
      · rw [h1]; split
        · left; grind
        · right; grind
  unfold groupFailF hasRZerosF
  rcases h_no01 (c.filter isNet) with hn0 | hn1
  · rw [hn0]; split <;> exact ⟨by grind, by grind⟩
  · rw [hn1]; split <;> exact ⟨by grind, by grind⟩

theorem allChunksFailF_bounds01 {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (isNet : Nat → Bool) (r : Nat) (cs : List (List Nat)) (v : Nat → Nat) :
    (0 : F) ≤ allChunksFailF isNet r cs v ∧ allChunksFailF (F := F) isNet r cs v ≤ 1 := by
  have _h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  induction cs with
  | nil => simp [allChunksFailF]; grind
  | cons c rest ih =>
    simp only [allChunksFailF]
    obtain ⟨hg0, hg1⟩ := groupFailF_bounds01 (F := F) isNet r c v
    obtain ⟨hr0, hr1⟩ := ih
    refine ⟨mul_nonneg_F hg0 hr0, ?_⟩
    have _p1 := mul_nonneg_F (show (0 : F) ≤ 1 - groupFailF isNet r c v by grind) hr0
    grind

/-- 多组不交切块独立失败期望乘积上界：
    `E[allChunksFailF] ≤ ∏_{c ∈ cs} (1 - (1/2) * ((q-1)/q)^{|c ∩ S|})` -/
theorem avgSpaceF_allChunksFail_le_prod {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q n L r : Nat) (hq : 2 ≤ q) (isNet : Nat → Bool)
    (h_qr : q * r < L) (h_cheb : 2 * L * (q - 1) ≤ (L - q * r) * (L - q * r)) :
    let u : F := (zCast (q : Int) - 1) / zCast (q : Int)
    ∀ (cs : List (List Nat)),
      PairwiseDisjointLists cs →
      (∀ c ∈ cs,
        UniqueBounded n (c.filter (fun i => !isNet i)) ∧
        UniqueBounded n (c.filter isNet) ∧
        (c.filter (fun i => !isNet i)).length = L ∧
        (∀ x ∈ c, x < n)) →
      avgSpaceF q n (allChunksFailF isNet r cs) ≤
        prodOneSubListF (cs.map (fun c => ((1 : F) / 2) * powF u (c.filter isNet).length)) := by
  have _h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hq1 : 1 ≤ q := by omega
  intro u
  have hu_pos : (0 : F) < u := div_pos_F (by have := zCast_lt_of_lt (F := F) (show 1 < (q : Int) by omega); rw [zCast_one] at this; grind)
    (zCast_pos_of_pos (by omega))
  intro cs
  induction cs with
  | nil =>
    intro _ _
    simp only [allChunksFailF, List.map_nil, prodOneSubListF]
    rw [avgSpaceF_const q hq1 n 1]; grind
  | cons c rest ih =>
    intro h_disj h_info
    obtain ⟨hc_rest, hrest_disj⟩ := h_disj
    obtain ⟨hu_non, hu_net, h_lenL, hc_lt⟩ := h_info c (List.mem_cons_self ..)
    have h_rest_info := fun d hd => h_info d (List.mem_cons_of_mem c hd)
    simp only [allChunksFailF, List.map_cons, prodOneSubListF]
    -- 1. 按 inU idx = decide (idx ∈ c) 分解 c 与 rest！
    have hf_outer := avgSpaceF_factor_disjoint (F := F) q hq1 (fun idx => decide (idx ∈ c)) n
      (allChunksFailF isNet r rest) (groupFailF isNet r c)
      (fun v1 v2 hv => allChunksFailF_indep isNet r rest v1 v2 (fun d hd y hy => by
        have hy_lt : y < n := (h_rest_info d hd).2.2.2 y hy
        have hy_not_c : y ∉ c := fun hyc => hc_rest d hd y hyc y hy rfl
        exact hv y hy_lt (decide_eq_false hy_not_c)))
      (fun v1 v2 hv => groupFailF_indep isNet r c v1 v2 (fun x hx =>
        hv x (hc_lt x hx) (decide_eq_true hx)))
    have h_comm : (fun v => groupFailF (F := F) isNet r c v * allChunksFailF isNet r rest v) =
                  (fun v => allChunksFailF isNet r rest v * groupFailF isNet r c v) := funext fun _ => by grind
    rw [h_comm, hf_outer]
    -- 2. 在块 c 内部按 inU = isNet 分解非网点与网点！
    have h_c_exp : avgSpaceF q n (groupFailF isNet r c) ≤ 1 - ((1 : F) / 2) * powF u (c.filter isNet).length := by
      let A := c.filter (fun i => !isNet i)
      let B := c.filter isNet
      have h_lin : (groupFailF (F := F) isNet r c) =
                   (fun v => 1 + (-1) * (hasRZerosF A r v * noZeroListF B v)) := funext fun _ => by
        unfold groupFailF; dsimp [A, B]; grind
      rw [h_lin, avgSpaceF_add q hq1 n, avgSpaceF_const q hq1 n 1, avgSpaceF_mul_const q hq1 n]
      have hf_inner := avgSpaceF_factor_disjoint (F := F) q hq1 isNet n (hasRZerosF A r) (noZeroListF B)
        (fun v1 v2 hv => by
          unfold hasRZerosF
          have hz : ∀ ys : List Nat, (∀ x ∈ ys, v1 x = v2 x) → countZerosList ys v1 = countZerosList ys v2 := by
            intro ys; induction ys with
            | nil => intros; rfl
            | cons y rs ihy =>
              intro hy; simp only [countZerosList, hy y (List.mem_cons_self ..),
                ihy (fun z hz => hy z (List.mem_cons_of_mem y hz))]
          rw [hz A (fun x hx => by
            obtain ⟨hxc, hnx⟩ := List.mem_filter.mp hx
            have hxf : isNet x = false := by cases h_b : isNet x <;> simp_all
            exact hv x (hc_lt x hxc) hxf)])
        (fun v1 v2 hv => noZeroListF_indep B v1 v2 (fun x hx => by
          obtain ⟨hxc, hx_net⟩ := List.mem_filter.mp hx
          exact hv x (hc_lt x hxc) hx_net))
      rw [hf_inner]
      have h_cheb_A := chebyshev_half_probF (F := F) q n L r hq hu_non h_lenL h_qr h_cheb
      have h_prob_B := noZeroListF_probF (F := F) q n hq hu_net
      dsimp [u] at h_prob_B ⊢
      rw [h_prob_B]
      have h_u_pos := powF_pos hu_pos B.length
      have _hp := mul_nonneg_F (show (0 : F) ≤ avgSpaceF q n (hasRZerosF A r) - (1 : F) / 2 by grind)
                               (show (0 : F) ≤ powF u B.length by grind)
      grind
    have h_rest_nonneg : (0 : F) ≤ avgSpaceF q n (allChunksFailF isNet r rest) := by
      have h0 := avgSpaceF_mono q hq1 n (fun _ => (0 : F)) (allChunksFailF isNet r rest)
        (fun v _ => (allChunksFailF_bounds01 isNet r rest v).1)
      rw [avgSpaceF_const q hq1 n 0] at h0; exact h0
    have ih_rest := ih hrest_disj h_rest_info
    have h_1_sub_pos : (0 : F) ≤ 1 - ((1 : F) / 2) * powF u (c.filter isNet).length := by
      have hu1 : u ≤ 1 := by
        dsimp [u]; apply div_le_of_le_mul_pos_F (zCast_pos_of_pos (by omega)); grind
      have h_pow1 : powF u (c.filter isNet).length ≤ 1 := by
        have hm := powF_mono (by grind : (0 : F) ≤ u) hu1 (c.filter isNet).length
        have h1pow : ∀ k, powF (1 : F) k = 1 := by intro k; induction k with | zero => rfl | succ k' ihk => simp [powF, ihk]; grind
        rw [h1pow] at hm; exact hm
      grind
    have _p1 := mul_nonneg_F h_rest_nonneg
      (show (0 : F) ≤ (1 - ((1 : F) / 2) * powF u (c.filter isNet).length) - avgSpaceF q n (groupFailF isNet r c) by grind)
    have _p2 := mul_nonneg_F h_1_sub_pos
      (show (0 : F) ≤ prodOneSubListF (rest.map (fun c => ((1 : F) / 2) * powF u (c.filter isNet).length)) -
                      avgSpaceF q n (allChunksFailF isNet r rest) by grind)
    grind

/-- 割线 Jensen 在块列表上的线性求和下界 -/
theorem sum_pow_secant_jensen_chunksF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (u : F) (hu0 : (0 : F) < u) (hu1 : u < 1) (K : Nat) (isNet : Nat → Bool) :
    ∀ (cs : List (List Nat)),
      powF u K * (zCast (cs.length : Int) -
        (1 - u) * (zCast (sumNetLengths isNet cs : Int) - zCast (cs.length : Int) * zCast (K : Int))) ≤
      sumListF (cs.map (fun c => powF u (c.filter isNet).length)) := by
  intro cs
  induction cs with
  | nil => simp [sumNetLengths, sumListF]; grind
  | cons c rest ih =>
    simp only [List.length_cons, sumNetLengths, List.map_cons, sumListF]
    have h_one := powF_secant_jensen u hu0 hu1 K (c.filter isNet).length
    have h_l_cast : (zCast ((rest.length + 1 : Nat) : Int) : F) = zCast (rest.length : Int) + 1 := by unfold zCast; grind
    have h_s_cast : (zCast (((c.filter isNet).length + sumNetLengths isNet rest : Nat) : Int) : F) =
                    zCast ((c.filter isNet).length : Int) + zCast (sumNetLengths isNet rest : Int) := by unfold zCast; grind
    rw [h_l_cast, h_s_cast]
    grind

/-- **单层条件分块失败概率核心上界**：
    只要 `n ≥ s + L * (M0 + numBuckets)`, `s ≤ M0 * K`, 且 `3 * k0 ≤ M0 * u^K`，
    则单层全块失败期望 **`avgSpaceF q n (allChunksFailF isNet r chunks) ≤ (1 / 2)^k0`**！ -/
theorem single_stage_chunks_fail_boundF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q n L r s M0 K k0 numBuckets : Nat)
    (hq : 2 ≤ q) (hL : 1 ≤ L)
    (h_qr : q * r < L) (h_cheb : 2 * L * (q - 1) ≤ (L - q * r) * (L - q * r))
    (h_n_ge : s + L * (M0 + numBuckets) ≤ n)
    (h_s_le : s ≤ M0 * K)
    (h_k0_bound : 3 * (zCast (k0 : Int) : F) ≤ zCast (M0 : Int) * powF ((zCast (q : Int) - 1) / zCast (q : Int)) K)
    (bucketOf : Nat → Nat) (h_bkt : ∀ i < n, bucketOf i < numBuckets)
    (isNet : Nat → Bool) (h_net_s : ((rangeFrom 0 n).filter isNet).length ≤ s) :
    let chunks := chopBucketsUpTo n L bucketOf isNet numBuckets
    avgSpaceF (F := F) q n (allChunksFailF isNet r chunks) ≤ powF ((1 : F) / 2) k0 := by
  have _h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  let u : F := (zCast (q : Int) - 1) / zCast (q : Int)
  have hqF : (0 : F) < zCast (q : Int) := zCast_pos_of_pos (by omega)
  have hu0 : (0 : F) < u := div_pos_F (by
    have := zCast_lt_of_lt (F := F) (show 1 < (q : Int) by omega); rw [zCast_one] at this; grind) hqF
  have hu1 : u < 1 := by
    dsimp [u]
    apply lt_of_mul_lt_mul_right_pos_F hqF
    have h_mul_q : (((zCast (q : Int) : F) - 1) / zCast (q : Int)) * zCast (q : Int) = zCast (q : Int) - 1 := by grind
    rw [h_mul_q]; grind
  let chunks := chopBucketsUpTo n L bucketOf isNet numBuckets
  have h_full := chopBucketsUpTo_full_spec n L hL bucketOf isNet numBuckets
  dsimp only at h_full
  obtain ⟨hc_props, hc_mem, hc_disj, hc_net_sum, hc_non_cov⟩ := h_full
  -- 过滤谓词 `bucketOf i < numBuckets` 在 `rangeFrom 0 n` 上恒真！
  have h_filt_eq : ∀ p : Nat → Bool,
      (rangeFrom 0 n).filter (fun i => decide (bucketOf i < numBuckets) && p i) = (rangeFrom 0 n).filter p := by
    intro p
    have h_gen : ∀ xs : List Nat, (∀ x ∈ xs, bucketOf x < numBuckets) →
        xs.filter (fun i => decide (bucketOf i < numBuckets) && p i) = xs.filter p := by
      intro xs; induction xs with
      | nil => intros; rfl
      | cons x rs ih =>
        intro hall
        have hx := hall x (List.mem_cons_self ..)
        simp [List.filter, hx, ih (fun y hy => hall y (List.mem_cons_of_mem x hy))]
    exact h_gen (rangeFrom 0 n) (fun x hx => h_bkt x ((mem_rangeFrom0_iff n x).mp hx))
  rw [h_filt_eq isNet] at hc_net_sum
  rw [h_filt_eq (fun i => !isNet i)] at hc_non_cov
  -- 1. 导出 M0 ≤ chunks.length
  have h_part := filter_partition_len (rangeFrom 0 n) isNet
  rw [rangeFrom_length] at h_part
  have h_M_ge : M0 ≤ chunks.length := by
    have h_L_le : L * (M0 + numBuckets) ≤ L * (chunks.length + numBuckets) := by
      dsimp only [chunks]; omega
    exact Classical.byContradiction fun h_lt => by
      have hm : L * (chunks.length + numBuckets + 1) ≤ L * (M0 + numBuckets) :=
        Nat.mul_le_mul_left L (by omega)
      have : L * (chunks.length + numBuckets + 1) = L * (chunks.length + numBuckets) + L := by grind
      omega
  -- 2. 调用独立乘积上界
  have h_prod_le := avgSpaceF_allChunksFail_le_prod (F := F) q n L r hq isNet h_qr h_cheb chunks hc_disj
    (fun c hc => ⟨(hc_props c hc).1, (hc_props c hc).2.1, (hc_props c hc).2.2.1, fun x hx => (hc_mem c hc x hx).2⟩)
  -- 3. 用割线 Jensen 下界证明 (3/2) * k0 ≤ sumListF (...)
  let xsF : List F := chunks.map (fun c => ((1 : F) / 2) * powF u (c.filter isNet).length)
  have h_xs_half : sumListF xsF = ((1 : F) / 2) * sumListF (chunks.map (fun c => powF u (c.filter isNet).length)) := by
    dsimp [xsF]
    induction chunks with
    | nil => simp [sumListF]; grind
    | cons c rs ih => simp only [List.map_cons, sumListF, ih]; grind
  have h_jensen := sum_pow_secant_jensen_chunksF u hu0 hu1 K isNet chunks
  have h_sum_net_le : sumNetLengths isNet chunks ≤ chunks.length * K := by
    have : M0 * K ≤ chunks.length * K := Nat.mul_le_mul_right K h_M_ge
    dsimp only [chunks] at this ⊢; omega
  have h_neg_term : (zCast (sumNetLengths isNet chunks : Int) : F) - zCast (chunks.length : Int) * zCast (K : Int) ≤ 0 := by
    have hF := zCast_le_of_le (F := F) (Int.ofNat_le.mpr h_sum_net_le)
    unfold zCast at hF ⊢; grind
  have h_uK_pos := powF_pos hu0 K
  have h_M_cast : (zCast (M0 : Int) : F) ≤ zCast (chunks.length : Int) := zCast_le_of_le (Int.ofNat_le.mpr h_M_ge)
  have h_sum_ge : ((3 : F) / 2) * zCast (k0 : Int) ≤ sumListF xsF := by
    rw [h_xs_half]
    have _p1 := mul_nonneg_F (show (0 : F) ≤ 1 - u by grind)
      (show (0 : F) ≤ -(zCast (sumNetLengths isNet chunks : Int) - zCast (chunks.length : Int) * zCast (K : Int)) by grind)
    have _p2 := mul_nonneg_F (show (0 : F) ≤ powF u K by grind)
      (show (0 : F) ≤ (zCast (chunks.length : Int) -
        (1 - u) * (zCast (sumNetLengths isNet chunks : Int) - zCast (chunks.length : Int) * zCast (K : Int))) -
        zCast (M0 : Int) by grind)
    grind
  have h_xs_bounds : ∀ x ∈ xsF, (0 : F) ≤ x ∧ x ≤ (1 : F) / 2 := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    have hp0 := powF_nonneg (show (0 : F) ≤ u by grind) (c.filter isNet).length
    have hp1 : powF u (c.filter isNet).length ≤ 1 := by
      have hm := powF_mono (show (0 : F) ≤ u by grind) (show u ≤ 1 by grind) (c.filter isNet).length
      have h1p : ∀ m, powF (1 : F) m = 1 := by intro m; induction m with | zero => rfl | succ m' ihm => simp [powF, ihm]; grind
      rw [h1p] at hm; exact hm
    exact ⟨by grind, by grind⟩
  have h_decay := prod_one_sub_le_pow_halfF k0 xsF h_xs_bounds h_sum_ge
  dsimp only [chunks, xsF, u] at h_prod_le h_decay ⊢
  grind

/-! ### 5. Part B（四）：跨 `T` 层条件归纳、`2^n` 子集并集界与定理 32.2b 完整主定理 -/

def digitAt (n : Nat) (vec : Nat → Nat) (i s : Nat) : Nat :=
  vec (s * n + i)

def prefixBucket (q n : Nat) (vec : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => prefixBucket q n vec i s * q + digitAt n vec i s

theorem prefixBucket_lt (q n : Nat) (hq : 1 ≤ q) (vec : Nat → Nat) (i : Nat) (hi : i < n) :
    ∀ t : Nat, (∀ idx < t * n, vec idx < q) → prefixBucket q n vec i t < q ^ t
  | 0, _ => by simp [prefixBucket]
  | s + 1, hv => by
    simp only [prefixBucket, Nat.pow_succ]
    have ih := prefixBucket_lt q n hq vec i hi s (fun idx hidx => hv idx (by
      have : s * n < (s + 1) * n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega))
    have hd : digitAt n vec i s < q := hv (s * n + i) (by
      have : (s + 1) * n = s * n + n := Nat.succ_mul s n
      omega)
    have hm : prefixBucket q n vec i s * q + q ≤ (q ^ s) * q := by
      have h1 : (prefixBucket q n vec i s + 1) * q ≤ (q ^ s) * q := Nat.mul_le_mul_right q (by omega)
      have h2 : (prefixBucket q n vec i s + 1) * q = prefixBucket q n vec i s * q + q := Nat.succ_mul _ q
      omega
    omega

theorem prefixBucket_eq_iff (q n : Nat) (hq : 2 ≤ q) (vec : Nat → Nat) (i j : Nat) (hi : i < n) (hj : j < n) :
    ∀ t : Nat, (∀ idx < t * n, vec idx < q) →
      (prefixBucket q n vec i t = prefixBucket q n vec j t ↔ ∀ s < t, digitAt n vec i s = digitAt n vec j s)
  | 0, _ => by simp [prefixBucket]
  | s + 1, hv => by
    have hv_s : ∀ idx < s * n, vec idx < q := fun idx hidx => hv idx (by
      have : s * n < (s + 1) * n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega)
    have ih := prefixBucket_eq_iff q n hq vec i j hi hj s hv_s
    have hdi : digitAt n vec i s < q := hv (s * n + i) (by rw [Nat.succ_mul]; omega)
    have hdj : digitAt n vec j s < q := hv (s * n + j) (by rw [Nat.succ_mul]; omega)
    simp only [prefixBucket]
    constructor
    · intro heq
      have h_pb_eq : prefixBucket q n vec i s = prefixBucket q n vec j s := by
        by_cases hlt : prefixBucket q n vec i s < prefixBucket q n vec j s
        · exfalso
          have hm : (prefixBucket q n vec i s + 1) * q ≤ prefixBucket q n vec j s * q :=
            Nat.mul_le_mul_right q (by omega)
          rw [Nat.succ_mul] at hm; omega
        · by_cases hgt : prefixBucket q n vec j s < prefixBucket q n vec i s
          · exfalso
            have hm : (prefixBucket q n vec j s + 1) * q ≤ prefixBucket q n vec i s * q :=
              Nat.mul_le_mul_right q (by omega)
            rw [Nat.succ_mul] at hm; omega
          · omega
      have hd_eq : digitAt n vec i s = digitAt n vec j s := by rw [h_pb_eq] at heq; omega
      intro k hk
      by_cases hks : k = s
      · subst hks; exact hd_eq
      · exact (ih.mp h_pb_eq) k (by omega)
    · intro hall
      rw [ih.mpr (fun k hk => hall k (by omega)), hall s (by omega)]

theorem prefixBucket_appendVec (q n t : Nat) (past row : Nat → Nat) (i : Nat) (hi : i < n) :
    prefixBucket q n (appendVec (t * n) past row) i t = prefixBucket q n past i t := by
  have h_gen : ∀ s : Nat, s ≤ t →
      prefixBucket q n (appendVec (t * n) past row) i s = prefixBucket q n past i s := by
    intro s; induction s with
    | zero => intros; rfl
    | succ s' ih =>
      intro hs
      simp only [prefixBucket, ih (by omega), digitAt, appendVec]
      have h_lt : s' * n + i < t * n := by
        have h1 : (s' + 1) * n ≤ t * n := Nat.mul_le_mul_right n hs
        rw [Nat.succ_mul] at h1; omega
      simp [h_lt]
  exact h_gen t (Nat.le_refl t)

def stageFailF {F : Type} [Lean.Grind.Field F] (q n L r : Nat) (isNet : Nat → Bool) (t : Nat) (vec : Nat → Nat) : F :=
  let chunks := chopBucketsUpTo n L (fun i => prefixBucket q n vec i t) isNet (q ^ t)
  allChunksFailF isNet r chunks (fun i => digitAt n vec i t)

def allStagesFailF {F : Type} [Lean.Grind.Field F] (q n L r : Nat) (isNet : Nat → Bool) :
    Nat → (Nat → Nat) → F
  | 0, _ => 1
  | t + 1, vec => allStagesFailF q n L r isNet t vec * stageFailF q n L r isNet t vec

theorem allStagesFailF_nonneg {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q n L r : Nat) (isNet : Nat → Bool) :
    ∀ (t : Nat) (vec : Nat → Nat), (0 : F) ≤ allStagesFailF q n L r isNet t vec
  | 0, _ => by have := Lean.Grind.OrderedRing.zero_lt_one (R := F); simp [allStagesFailF]; grind
  | t + 1, vec =>
    mul_nonneg_F (allStagesFailF_nonneg q n L r isNet t vec)
      (allChunksFailF_bounds01 isNet r _ _).1

theorem allStagesFailF_appendVec {F : Type} [Lean.Grind.Field F]
    (q n L r : Nat) (isNet : Nat → Bool) :
    ∀ (t m : Nat), t * n ≤ m → ∀ (past row : Nat → Nat),
      allStagesFailF (F := F) q n L r isNet t (appendVec m past row) =
      allStagesFailF q n L r isNet t past
  | 0, _, _, _, _ => rfl
  | s + 1, m, h_le, past, row => by
    have hs_le : s * n ≤ m := by
      have : s * n ≤ (s + 1) * n := Nat.mul_le_mul_right n (by omega); omega
    simp only [allStagesFailF, allStagesFailF_appendVec q n L r isNet s m hs_le past row]
    -- 证明 stageFailF s 也只依赖 < (s + 1) * n ≤ m 的坐标！
    unfold stageFailF
    have h_bkt_eq : ∀ i < n, ∀ k ≤ s,
        prefixBucket q n (appendVec m past row) i k = prefixBucket q n past i k := by
      intro i hi k
      induction k with
      | zero => intros; rfl
      | succ k' ihk =>
        intro hk
        have h1 : (k' + 1) * n ≤ m := Nat.le_trans (Nat.mul_le_mul_right n (by omega)) hs_le
        simp only [prefixBucket, ihk (by omega), digitAt, appendVec]
        have hlt : k' * n + i < m := by rw [Nat.succ_mul] at h1; omega
        simp [hlt]
    have h_chunks_eq :
        chopBucketsUpTo n L (fun i => prefixBucket q n (appendVec m past row) i s) isNet (q ^ s) =
        chopBucketsUpTo n L (fun i => prefixBucket q n past i s) isNet (q ^ s) := by
      have h_filt : ∀ b : Nat,
          (rangeFrom 0 n).filter (fun i => decide (prefixBucket q n (appendVec m past row) i s = b)) =
          (rangeFrom 0 n).filter (fun i => decide (prefixBucket q n past i s = b)) := by
        intro b
        have h_g : ∀ xs : List Nat, (∀ x ∈ xs, x < n) →
            xs.filter (fun i => decide (prefixBucket q n (appendVec m past row) i s = b)) =
            xs.filter (fun i => decide (prefixBucket q n past i s = b)) := by
          intro xs; induction xs with
          | nil => intros; rfl
          | cons x rs ihr =>
            intro hx_lt
            simp [List.filter, h_bkt_eq x (hx_lt x (List.mem_cons_self ..)) s (Nat.le_refl s),
              ihr (fun y hy => hx_lt y (List.mem_cons_of_mem x hy))]
        exact h_g (rangeFrom 0 n) (fun x hx => (mem_rangeFrom0_iff n x).mp hx)
      generalize q ^ s = B
      induction B with
      | zero => rfl
      | succ b ihb => simp only [chopBucketsUpTo, ihb, h_filt b]
    rw [h_chunks_eq]
    -- 直接证明 chopBucketsUpTo 中所有元素均来自 rangeFrom 0 n，从而 < n（无需 1 ≤ L）！
    have h_all_lt_n : ∀ (B : Nat) (c : List Nat),
        c ∈ chopBucketsUpTo n L (fun i => prefixBucket q n past i s) isNet B → ∀ x ∈ c, x < n := by
      intro B; induction B with
      | zero => intro _ hc; nomatch hc
      | succ b ihb =>
        intro c hc x hx
        rcases List.mem_append.mp hc with h1 | h2
        · exact ihb c h1 x hx
        · -- chopSingleBucket 的元素均来自对应 xs = filter ... (rangeFrom 0 n)
          have h_sub : ∀ (fuel : Nat) (ys : List Nat), c ∈ chopSingleBucket isNet L fuel ys → ∀ z ∈ c, z ∈ ys := by
            intro fuel; induction fuel with
            | zero => intro _ hm; nomatch hm
            | succ f' ihf =>
              intro ys hm; simp only [chopSingleBucket] at hm
              cases hsp : splitPrefixL isNet L ys with
              | none => rw [hsp] at hm; nomatch hm
              | some pair =>
                rw [hsp] at hm; obtain ⟨p1, s1⟩ := pair
                have h_app := (splitPrefixL_some_spec isNet L ys p1 s1 hsp).1
                rcases List.mem_cons.mp hm with rfl | h_tail
                · intro z hz; rw [← h_app]; exact List.mem_append_left s1 hz
                · intro z hz; rw [← h_app]; exact List.mem_append_right p1 (ihf s1 h_tail z hz)
          have hx_in := h_sub n _ h2 x hx
          exact (mem_rangeFrom0_iff n x).mp (List.mem_filter.mp hx_in).1
    have h_ind := allChunksFailF_indep (F := F) isNet r
      (chopBucketsUpTo n L (fun i => prefixBucket q n past i s) isNet (q ^ s))
      (fun i => digitAt n (appendVec m past row) i s)
      (fun i => digitAt n past i s)
      (fun c hc x hx => by
        have hxn := h_all_lt_n (q ^ s) c hc x hx
        simp only [digitAt, appendVec]
        have hlt : s * n + x < m := by
          have : (s + 1) * n = s * n + n := Nat.succ_mul s n
          omega
        simp [hlt])
    rw [h_ind]

/-- **跨 `T` 层全阶段失败期望指数衰减定理**：`E[allStagesFailF T] ≤ (1 / 2)^{T * k0}`！ -/
theorem multi_stage_fail_boundF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q n T L r s M0 K k0 : Nat)
    (hq : 2 ≤ q) (hL : 1 ≤ L)
    (h_qr : q * r < L) (h_cheb : 2 * L * (q - 1) ≤ (L - q * r) * (L - q * r))
    (h_n_ge : s + L * (M0 + q ^ T) ≤ n)
    (h_s_le : s ≤ M0 * K)
    (h_k0_bound : 3 * (zCast (k0 : Int) : F) ≤ zCast (M0 : Int) * powF ((zCast (q : Int) - 1) / zCast (q : Int)) K)
    (isNet : Nat → Bool) (h_net_s : ((rangeFrom 0 n).filter isNet).length ≤ s) :
    ∀ t : Nat, t ≤ T →
      avgSpaceF (F := F) q (t * n) (allStagesFailF q n L r isNet t) ≤ powF ((1 : F) / 2) (t * k0) := by
  have _h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hq1 : 1 ≤ q := by omega
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Nat.zero_mul, allStagesFailF, powF]
    rw [avgSpaceF_const q hq1 0 1]; grind
  | succ t' ih =>
    intro ht_le
    have h_dim : (t' + 1) * n = t' * n + n := Nat.succ_mul t' n
    rw [h_dim, avgSpaceF_append q (t' * n) n]
    -- 对固定的 past（合法坐标 < q），内层对 row 的期望提取公因子 allStagesFailF t' past！
    have h_inner_le : ∀ past : Nat → Nat, (∀ idx < t' * n, past idx < q) →
        avgSpaceF q n (fun row => allStagesFailF (F := F) q n L r isNet (t' + 1) (appendVec (t' * n) past row)) ≤
        allStagesFailF q n L r isNet t' past * powF ((1 : F) / 2) k0 := by
      intro past hpast
      have h_fn : (fun row => allStagesFailF (F := F) q n L r isNet (t' + 1) (appendVec (t' * n) past row)) =
                  (fun row => allStagesFailF q n L r isNet t' past *
                    allChunksFailF isNet r
                      (chopBucketsUpTo n L (fun i => prefixBucket q n past i t') isNet (q ^ t'))
                      (fun i => if i < n then row i else digitAt n (appendVec (t' * n) past row) i t')) := by
        funext row
        simp only [allStagesFailF, allStagesFailF_appendVec q n L r isNet t' (t' * n) (Nat.le_refl _) past row]
        unfold stageFailF
        have h_filt : ∀ b : Nat,
            (rangeFrom 0 n).filter (fun i => decide (prefixBucket q n (appendVec (t' * n) past row) i t' = b)) =
            (rangeFrom 0 n).filter (fun i => decide (prefixBucket q n past i t' = b)) := by
          intro b
          have h_g : ∀ xs : List Nat, (∀ x ∈ xs, x < n) →
              xs.filter (fun i => decide (prefixBucket q n (appendVec (t' * n) past row) i t' = b)) =
              xs.filter (fun i => decide (prefixBucket q n past i t' = b)) := by
            intro xs; induction xs with
            | nil => intros; rfl
            | cons x rs ihr =>
              intro hx; simp [List.filter, prefixBucket_appendVec q n t' past row x (hx x (List.mem_cons_self ..)),
                ihr (fun y hy => hx y (List.mem_cons_of_mem x hy))]
          exact h_g (rangeFrom 0 n) (fun x hx => (mem_rangeFrom0_iff n x).mp hx)
        have h_ch : chopBucketsUpTo n L (fun i => prefixBucket q n (appendVec (t' * n) past row) i t') isNet (q ^ t') =
                    chopBucketsUpTo n L (fun i => prefixBucket q n past i t') isNet (q ^ t') := by
          generalize q ^ t' = B
          induction B with
          | zero => rfl
          | succ b ihb => simp only [chopBucketsUpTo, ihb, h_filt b]
        rw [h_ch]
        have h_spec := (chopBucketsUpTo_full_spec n L hL (fun i => prefixBucket q n past i t') isNet (q ^ t')).2.1
        have h_ind := allChunksFailF_indep (F := F) isNet r
          (chopBucketsUpTo n L (fun i => prefixBucket q n past i t') isNet (q ^ t'))
          (fun i => digitAt n (appendVec (t' * n) past row) i t')
          (fun i => if i < n then row i else digitAt n (appendVec (t' * n) past row) i t')
          (fun c hc x hx => by
            have hxn := (h_spec c hc x hx).2
            simp only [hxn, ↓reduceIte, digitAt, appendVec]
            have h_not_lt : ¬ (t' * n + x < t' * n) := by omega
            have h_sub : (t' * n + x) - t' * n = x := by omega
            simp [h_not_lt, h_sub])
        rw [h_ind]
      rw [h_fn, avgSpaceF_mul_const q hq1 n]
      -- 注意 `if i < n then row i else ...` 在 `< n` 元素上与 `row` 完全一致！
      have h_spec := (chopBucketsUpTo_full_spec n L hL (fun i => prefixBucket q n past i t') isNet (q ^ t')).2.1
      have h_row_eq :
          avgSpaceF q n (fun row => allChunksFailF (F := F) isNet r
            (chopBucketsUpTo n L (fun i => prefixBucket q n past i t') isNet (q ^ t'))
            (fun i => if i < n then row i else digitAt n (appendVec (t' * n) past row) i t')) =
          avgSpaceF q n (allChunksFailF isNet r
            (chopBucketsUpTo n L (fun i => prefixBucket q n past i t') isNet (q ^ t'))) := by
        apply avgSpaceF_congr
        intro row _
        exact allChunksFailF_indep isNet r _ _ _ (fun c hc x hx => by simp [(h_spec c hc x hx).2])
      rw [h_row_eq]
      have h_qt_le : q ^ t' ≤ q ^ T := by
        have hI := int_pow_mono_exp (q : Int) (by omega) (show t' ≤ T by omega)
        exact Int.ofNat_le.mp (by simpa using hI)
      have h_n_ge' : s + L * (M0 + q ^ t') ≤ n := by
        have : L * (M0 + q ^ t') ≤ L * (M0 + q ^ T) := Nat.mul_le_mul_left L (by omega)
        omega
      have h_st := single_stage_chunks_fail_boundF q n L r s M0 K k0 (q ^ t')
        hq hL h_qr h_cheb h_n_ge' h_s_le h_k0_bound
        (fun i => prefixBucket q n past i t')
        (fun i hi => prefixBucket_lt q n hq1 past i hi t' hpast)
        isNet h_net_s
      dsimp only at h_st
      have h_past_pos := allStagesFailF_nonneg (F := F) q n L r isNet t' past
      have _hp := mul_nonneg_F h_past_pos
        (show (0 : F) ≤ powF ((1 : F) / 2) k0 -
          avgSpaceF q n (allChunksFailF isNet r (chopBucketsUpTo n L (fun i => prefixBucket q n past i t') isNet (q ^ t'))) by grind)
      grind
    have h_mono := avgSpaceF_mono q hq1 (t' * n) _ _ h_inner_le
    have h_pull :
        avgSpaceF q (t' * n) (fun past => allStagesFailF (F := F) q n L r isNet t' past * powF ((1 : F) / 2) k0) =
        powF ((1 : F) / 2) k0 * avgSpaceF q (t' * n) (allStagesFailF q n L r isNet t') := by
      have : (fun past => allStagesFailF (F := F) q n L r isNet t' past * powF ((1 : F) / 2) k0) =
             (fun past => powF ((1 : F) / 2) k0 * allStagesFailF q n L r isNet t' past) := funext fun _ => by grind
      rw [this, avgSpaceF_mul_const q hq1 (t' * n)]
    rw [h_pull] at h_mono
    have ih_t := ih (by omega)
    have h_pow_eq : (t' + 1) * k0 = k0 + t' * k0 := by rw [Nat.succ_mul]; omega
    rw [h_pow_eq, powF_add]
    have h_pk0 := powF_pos (show (0 : F) < (1 : F) / 2 by grind) k0
    have _hp := mul_nonneg_F (show (0 : F) ≤ powF ((1 : F) / 2) k0 by grind)
      (show (0 : F) ≤ powF ((1 : F) / 2) (t' * k0) - avgSpaceF q (t' * n) (allStagesFailF q n L r isNet t') by grind)
    grind

/-- 若候选网 `isNet` 命中数字表 `vec` 的全部 `r`-重前缀条带，则 `allStagesFailF ... T vec = 1`！ -/
theorem hits_all_strips_implies_allStagesFail_one {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q n T L r : Nat) (hq : 2 ≤ q) (hL : 1 ≤ L)
    (vec : Nat → Nat) (h_vec : ∀ idx < T * n, vec idx < q)
    (isNet : Nat → Bool)
    (h_hits : ∀ (m : Nat) (pref : Nat → Nat) (v z : Nat),
      1 ≤ m → m ≤ T → (∀ s < m, pref s < q) → 1 ≤ v → v ≤ z → z ≤ n →
      (∃ A_heavy : List Nat, UniqueBounded n A_heavy ∧ r ≤ A_heavy.length ∧
        ∀ a ∈ A_heavy, (∀ s < m, digitAt n vec a s = pref s) ∧ v ≤ a + 1 ∧ a + 1 ≤ z) →
      ∃ i < n, isNet i = true ∧ (∀ s < m, digitAt n vec i s = pref s) ∧ v ≤ i + 1 ∧ i + 1 ≤ z) :
    allStagesFailF (F := F) q n L r isNet T vec = 1 := by
  have h_stage1 : ∀ t < T, stageFailF (F := F) q n L r isNet t vec = 1 := by
    intro t ht
    unfold stageFailF
    let chunks := chopBucketsUpTo n L (fun i => prefixBucket q n vec i t) isNet (q ^ t)
    have h_full := (chopBucketsUpTo_full_spec n L hL (fun i => prefixBucket q n vec i t) isNet (q ^ t)).1
    by_cases hn0 : n = 0
    · subst hn0
      have h_empty : ∀ B, chopBucketsUpTo 0 L (fun i => prefixBucket q 0 vec i t) isNet B = [] := by
        intro B; induction B with
        | zero => rfl
        | succ b ihb => simp [chopBucketsUpTo, chopSingleBucket, ihb]
      dsimp [chunks]; rw [h_empty]; rfl
    · have hn_pos : 0 < n := by omega
      have h_vec_t : ∀ idx < t * n, vec idx < q := fun idx hidx => h_vec idx (by
        have : t * n < T * n := Nat.mul_lt_mul_of_pos_right ht hn_pos; omega)
      -- 证明 chunks 中每一块 c 的 groupFailF 均等于 1！
      have h_each1 : ∀ c ∈ chunks, groupFailF (F := F) isNet r c (fun i => digitAt n vec i t) = 1 := by
        intro c hc
        obtain ⟨u_non, _, _, ⟨b0, _, v0, z0, hvz0, hz0_lt, hc_in, hc_cov⟩⟩ := h_full c hc
        unfold groupFailF hasRZerosF
        by_cases h_r_zeros : r ≤ countZerosList (c.filter (fun i => !isNet i)) (fun i => digitAt n vec i t)
        · simp only [h_r_zeros, ↓reduceIte]
          -- 必有 noZeroListF (c.filter isNet) = 0！
          have h_no0 : noZeroListF (F := F) (c.filter isNet) (fun i => digitAt n vec i t) = 0 := by
            let A_zero := (c.filter (fun i => !isNet i)).filter (fun i => decide (digitAt n vec i t = 0))
            have h_cnt_eq : ∀ ys : List Nat,
                (ys.filter (fun i => decide (digitAt n vec i t = 0))).length =
                countZerosList ys (fun i => digitAt n vec i t) := by
              intro ys; induction ys with
              | nil => rfl
              | cons y rs ihy =>
                simp only [List.filter, countZerosList]
                by_cases hz : digitAt n vec y t = 0 <;> simp [hz, ihy] <;> omega
            have hA_len : r ≤ A_zero.length := by dsimp [A_zero]; rw [h_cnt_eq]; exact h_r_zeros
            have hA_ub : UniqueBounded n A_zero := by
              have h_filt_ub : ∀ {ys : List Nat} (p : Nat → Bool), UniqueBounded n ys → UniqueBounded n (ys.filter p) := by
                intro ys p hub; induction hub with
                | nil => exact UniqueBounded.nil
                | @cons x xs hx hne _ ihu =>
                  simp only [List.filter]; cases p x
                  · exact ihu
                  · exact UniqueBounded.cons hx (fun y hy => hne y (List.mem_filter.mp hy).1) ihu
              exact h_filt_ub _ u_non
            -- 取代表元 v0 ∈ c（由 hc_cov 知 v0 < n？注意 hc_in 对 c 中任意元素给出 bucket = b0；由 v0 ≤ z0 < n，取 c 的首元 x_rep！）
            have hc_nonempty : ∃ x_rep ∈ c, x_rep < n := by
              cases c with
              | nil =>
                have hL_c := (h_full [] hc).2.2.1; simp at hL_c; omega
              | cons x0 _ =>
                have := (hc_in x0 (List.mem_cons_self ..)).2.2
                exact ⟨x0, List.mem_cons_self .., by omega⟩
            obtain ⟨x_rep, hx_rep_in, hx_rep_lt⟩ := hc_nonempty
            have hx_rep_b : prefixBucket q n vec x_rep t = b0 := (hc_in x_rep hx_rep_in).1
            let pref : Nat → Nat := fun s => if s < t then digitAt n vec x_rep s else 0
            have h_pref_lt : ∀ s < t + 1, pref s < q := by
              intro s hs; dsimp [pref]
              by_cases hst : s < t
              · simp only [hst, ↓reduceIte]
                exact h_vec (s * n + x_rep) (by
                  have : (s + 1) * n ≤ T * n := Nat.mul_le_mul_right n (by omega)
                  rw [Nat.succ_mul] at this; omega)
              · simp [hst]; omega
            obtain ⟨i_hit, hi_lt, hi_net, hi_pref, hi_v, hi_z⟩ :=
              h_hits (t + 1) pref (v0 + 1) (z0 + 1) (by omega) (by omega) h_pref_lt (by omega) (by omega) (by omega)
                ⟨A_zero, hA_ub, hA_len, fun a ha => by
                  obtain ⟨ha_non, ha_z0⟩ := List.mem_filter.mp ha
                  have ha_c := (List.mem_filter.mp ha_non).1
                  obtain ⟨ha_b, ha_lo, ha_hi⟩ := hc_in a ha_c
                  have ha_lt : a < n := by omega
                  have h_eq_s := (prefixBucket_eq_iff q n hq vec a x_rep ha_lt hx_rep_lt t h_vec_t).mp
                    (by rw [ha_b, hx_rep_b])
                  refine ⟨fun s hs => ?_, by omega, by omega⟩
                  dsimp [pref]
                  by_cases hst : s < t
                  · simp [hst, h_eq_s s hst]
                  · have h_eq_t : s = t := by omega
                    subst h_eq_t; simp [hst, of_decide_eq_true ha_z0]⟩
            -- i_hit 落在桶 b0 且 v0 ≤ i_hit ≤ z0，故必有 i_hit ∈ c，从而 i_hit ∈ c.filter isNet 且第 t 位为 0！
            have hi_b0 : prefixBucket q n vec i_hit t = b0 := by
              rw [← hx_rep_b]
              exact (prefixBucket_eq_iff q n hq vec i_hit x_rep hi_lt hx_rep_lt t h_vec_t).mpr
                (fun s hs => by have h := hi_pref s (by omega); dsimp [pref] at h; simp [hs] at h; exact h)
            have hi_in_c : i_hit ∈ c := hc_cov i_hit hi_lt hi_b0 (by omega) (by omega)
            have hi_in_B : i_hit ∈ c.filter isNet := List.mem_filter.mpr ⟨hi_in_c, hi_net⟩
            have hi_zero_t : digitAt n vec i_hit t = 0 := by
              have h := hi_pref t (by omega); dsimp [pref] at h; simp at h; exact h
            have h_mem_zero : ∀ ys : List Nat, i_hit ∈ ys →
                noZeroListF (F := F) ys (fun i => digitAt n vec i t) = 0 := by
              intro ys; induction ys with
              | nil => intro hm; nomatch hm
              | cons y rs ihy =>
                intro hm; simp only [noZeroListF]
                rcases List.mem_cons.mp hm with rfl | h_in
                · simp [hi_zero_t]; grind
                · rw [ihy h_in]; grind
            exact h_mem_zero _ hi_in_B
          rw [h_no0]; grind
        · simp only [h_r_zeros, ↓reduceIte]; grind
      have h_all1 : ∀ cs : List (List Nat),
          (∀ c ∈ cs, groupFailF (F := F) isNet r c (fun i => digitAt n vec i t) = 1) →
          allChunksFailF (F := F) isNet r cs (fun i => digitAt n vec i t) = 1 := by
        intro cs; induction cs with
        | nil => intros; rfl
        | cons c rs ihc =>
          intro hall
          simp only [allChunksFailF]
          rw [hall c (List.mem_cons_self ..), ihc (fun d hd => hall d (List.mem_cons_of_mem c hd))]
          grind
      exact h_all1 chunks h_each1
  have h_ind_t : ∀ t ≤ T, allStagesFailF (F := F) q n L r isNet t vec = 1 := by
    intro t; induction t with
    | zero => intros; rfl
    | succ t' iht =>
      intro ht; simp only [allStagesFailF, iht (by omega), h_stage1 t' (by omega)]; grind
  exact h_ind_t T (Nat.le_refl T)

/-- 枚举 `{0..n-1}` 上的全部 `2^n` 个布尔子集掩码 -/
def allMasks : Nat → List (Nat → Bool)
  | 0 => [fun _ => false]
  | k + 1 =>
    let sub := allMasks k
    sub.map (fun m idx => if idx = k then false else m idx) ++
    sub.map (fun m idx => if idx = k then true else m idx)

theorem allMasks_length : ∀ n : Nat, (allMasks n).length = 2 ^ n
  | 0 => rfl
  | k + 1 => by
    simp only [allMasks, List.length_append, List.length_map, allMasks_length k, Nat.pow_succ]
    omega

theorem allMasks_complete : ∀ (n : Nat) (S : Nat → Bool),
    ∃ m ∈ allMasks n, ∀ i < n, m i = S i
  | 0, _ => ⟨fun _ => false, List.mem_cons_self .., fun _ hi => by omega⟩
  | k + 1, S => by
    obtain ⟨m0, hm0_in, hm0_eq⟩ := allMasks_complete k S
    simp only [allMasks]
    cases hSk : S k
    · refine ⟨fun idx => if idx = k then false else m0 idx,
              List.mem_append_left _ (List.mem_map.mpr ⟨m0, hm0_in, rfl⟩), fun i hi => ?_⟩
      by_cases hik : i = k
      · subst hik; simp [hSk]
      · simp [hik, hm0_eq i (by omega)]
    · refine ⟨fun idx => if idx = k then true else m0 idx,
              List.mem_append_right _ (List.mem_map.mpr ⟨m0, hm0_in, rfl⟩), fun i hi => ?_⟩
      by_cases hik : i = k
      · subst hik; simp [hSk]
      · simp [hik, hm0_eq i (by omega)]

def sumMasksFailF {F : Type} [Lean.Grind.Field F] (q n T L r s : Nat) :
    List (Nat → Bool) → (Nat → Nat) → F
  | [], _ => 0
  | m :: ms, vec =>
    (if ((rangeFrom 0 n).filter m).length ≤ s then allStagesFailF q n L r m T vec else 0) +
    sumMasksFailF q n T L r s ms vec

/-- **通用有限概率存在性桥接主定理**：
    只要参数 `(q, n, T, L, r, s, M0, K, k0)` 满足 Chebyshev、分块余项、割线 Jensen 与 `T * k0 ≥ n + 1` 并集界条件，
    **必存在**一个显式三维点集 `P3 : Fin n → F × F × F`（以及二维点集 `P2 : Fin n → F × F`），
    使得**不存在任何大小 `|S| ≤ s` 的子集**能命中全部含至少 `r` 个样本点的连续三维有界开球（以及连续平面轴平行开椭圆）！ -/
theorem probabilistic_existence_no_small_strong_netF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q n T L r s M0 K k0 : Nat)
    (hq : 2 ≤ q) (hn : 2 ≤ n) (hT : 1 ≤ T) (hL : 1 ≤ L)
    (h_qr : q * r < L) (h_cheb : 2 * L * (q - 1) ≤ (L - q * r) * (L - q * r))
    (h_n_ge : s + L * (M0 + q ^ T) ≤ n)
    (h_s_le : s ≤ M0 * K)
    (h_k0_bound : 3 * (zCast (k0 : Int) : F) ≤ zCast (M0 : Int) * powF ((zCast (q : Int) - 1) / zCast (q : Int)) K)
    (h_union : n + 1 ≤ T * k0) :
    ∃ (P2 : Fin n → F × F) (P3 : Fin n → F × F × F),
      (∀ i j, P2 i = P2 j → i = j) ∧ (∀ i j, P3 i = P3 j → i = j) ∧
      (¬ ∃ S : Fin n → Bool,
        ((rangeFrom 0 n).filter (fun i => if h : i < n then S ⟨i, h⟩ else false)).length ≤ s ∧
        (∀ E : AxisBox F,
          r ≤ ((rangeFrom 0 n).filter (fun i => if h : i < n then decide (E.contains (P2 ⟨i, h⟩)) else false)).length →
          ∃ i : Fin n, S i = true ∧ E.contains (P2 i))) ∧
      (¬ ∃ S : Fin n → Bool,
        ((rangeFrom 0 n).filter (fun i => if h : i < n then S ⟨i, h⟩ else false)).length ≤ s ∧
        (∀ E : ContinuousAxisEllipse2 F,
          r ≤ ((rangeFrom 0 n).filter (fun i => if h : i < n then decide (E.contains (P2 ⟨i, h⟩)) else false)).length →
          ∃ i : Fin n, S i = true ∧ E.contains (P2 i))) ∧
      (¬ ∃ S : Fin n → Bool,
        ((rangeFrom 0 n).filter (fun i => if h : i < n then S ⟨i, h⟩ else false)).length ≤ s ∧
        (∀ B : ContinuousBall3 F,
          r ≤ ((rangeFrom 0 n).filter (fun i => if h : i < n then decide (B.contains (P3 ⟨i, h⟩)) else false)).length →
          ∃ i : Fin n, S i = true ∧ B.contains (P3 i))) := by
  have _h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hq1 : 1 ≤ q := by omega
  -- 1. 对列表 ms 归纳证明 E[sumMasksFailF ms] ≤ |ms| * (1/2)^{T * k0}
  have h_sum_bound : ∀ ms : List (Nat → Bool),
      avgSpaceF q (T * n) (sumMasksFailF (F := F) q n T L r s ms) ≤
        zCast (ms.length : Int) * powF ((1 : F) / 2) (T * k0) := by
    intro ms; induction ms with
    | nil =>
      simp only [sumMasksFailF, List.length_nil]
      rw [avgSpaceF_const q hq1 (T * n) 0]; unfold zCast; grind
    | cons m rest ih =>
      simp only [sumMasksFailF, List.length_cons]
      rw [avgSpaceF_add q hq1 (T * n)]
      have h_len_step : (zCast ((rest.length + 1 : Nat) : Int) : F) = zCast (rest.length : Int) + 1 := by
        unfold zCast; grind
      rw [h_len_step]
      by_cases hm_s : ((rangeFrom 0 n).filter m).length ≤ s
      · simp only [hm_s, ↓reduceIte]
        have hm_b := multi_stage_fail_boundF (F := F) q n T L r s M0 K k0
          hq hL h_qr h_cheb h_n_ge h_s_le h_k0_bound m hm_s T (Nat.le_refl T)
        grind
      · simp only [hm_s, ↓reduceIte]
        rw [avgSpaceF_const q hq1 (T * n) 0]
        have hp0 := powF_pos (show (0 : F) < (1 : F) / 2 by grind) (T * k0)
        grind
  -- 2. 由 |allMasks n| = 2^n 且 T * k0 ≥ n + 1，证总失败期望 ≤ 1/2 < 1！
  have h_tot := h_sum_bound (allMasks n)
  rw [allMasks_length] at h_tot
  have h_2m_pow : ∀ m_exp : Nat, zCast ((2 ^ m_exp : Nat) : Int) * powF ((1 : F) / 2) m_exp = 1 := by
    intro m_exp
    induction m_exp with
    | zero => simp [powF]; grind
    | succ k ihk =>
      simp only [Nat.pow_succ, powF]
      have : (zCast ((2 ^ k * 2 : Nat) : Int) : F) = 2 * zCast ((2 ^ k : Nat) : Int) := by unfold zCast; grind
      rw [this]
      have h_assoc : (2 * zCast ((2 ^ k : Nat) : Int)) * (((1 : F) / 2) * powF ((1 : F) / 2) k) =
                     (2 * ((1 : F) / 2)) * (zCast ((2 ^ k : Nat) : Int) * powF ((1 : F) / 2) k) := by grind
      rw [h_assoc, ihk]; grind
  have h_2n_pow := h_2m_pow n
  have h_tk_split : T * k0 = n + 1 + (T * k0 - (n + 1)) := by omega
  have h_lt1 : avgSpaceF q (T * n) (sumMasksFailF (F := F) q n T L r s (allMasks n)) < 1 := by
    rw [h_tk_split, powF_add, powF_add] at h_tot
    have h_rem_le1 : powF ((1 : F) / 2) (T * k0 - (n + 1)) ≤ 1 := by
      have hm := powF_mono (show (0 : F) ≤ (1 : F) / 2 by grind) (show (1 : F) / 2 ≤ 1 by grind) (T * k0 - (n + 1))
      have h1p : ∀ d, powF (1 : F) d = 1 := by intro d; induction d with | zero => rfl | succ d' ihd => simp [powF, ihd]; grind
      rw [h1p] at hm; exact hm
    have h_p1 : powF ((1 : F) / 2) 1 = (1 : F) / 2 := by simp [powF]; grind
    rw [h_p1] at h_tot
    have h_prod_eq : zCast ((2 ^ n : Nat) : Int) * ((powF ((1 : F) / 2) n * ((1 : F) / 2)) *
                     powF ((1 : F) / 2) (T * k0 - (n + 1))) =
                     ((1 : F) / 2) * powF ((1 : F) / 2) (T * k0 - (n + 1)) := by
      have : zCast ((2 ^ n : Nat) : Int) * ((powF ((1 : F) / 2) n * ((1 : F) / 2)) *
             powF ((1 : F) / 2) (T * k0 - (n + 1))) =
             (zCast ((2 ^ n : Nat) : Int) * powF ((1 : F) / 2) n) *
             (((1 : F) / 2) * powF ((1 : F) / 2) (T * k0 - (n + 1))) := by grind
      rw [this, h_2n_pow]; grind
    rw [h_prod_eq] at h_tot
    grind
  -- 3. 有限鸽巢原理提取坏数字表 vec_star ∈ {0..q-1}^{T * n}！
  obtain ⟨vec_star, h_vec_valid, h_sum_lt1⟩ :=
    avgSpaceF_exists_lt q hq1 (T * n) (sumMasksFailF (F := F) q n T L r s (allMasks n)) 1 h_lt1
  let D : Nat → Nat → Nat := digitAt n vec_star
  have hD_valid : ∀ i < n, ∀ st < T, D i st < q := fun i hi st hst =>
    h_vec_valid (st * n + i) (by
      have : (st + 1) * n ≤ T * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.succ_mul] at this; omega)
  -- 4. 由 Part A 构造同时实现全部前缀条带的单一固定点集 P2 与 P3！
  obtain ⟨P2, P3, hI2, hI3, h_realize⟩ := all_qary_strips_realized_by_3d_ballsF (F := F) q n T hq hn hT D hD_valid
  -- 公共否定引理：任何满足 |S| ≤ s 且命中全部 r-重前缀条带的 S : Fin n → Bool 均导致 sumMasksFailF ≥ 1 矛盾！
  have h_sub_len : ∀ {ys zs : List Nat}, UniqueBounded n ys → (∀ x ∈ ys, x ∈ zs) → ys.length ≤ zs.length := by
    intro ys; induction ys with
    | nil => intros; simp
    | cons x xs ihu =>
      intro zs hub hsub
      cases hub with
      | cons _ hx_ne hxs_ub =>
        have h_erase : ∀ ws : List Nat, x ∈ ws →
            ∃ ws' : List Nat, ws'.length + 1 = ws.length ∧ (∀ y ∈ ws, y ≠ x → y ∈ ws') := by
          intro ws; induction ws with
          | nil => intro hm; nomatch hm
          | cons w wrs ihw =>
            intro hm
            by_cases hwx : w = x
            · subst hwx
              exact ⟨wrs, rfl, fun y hy hne => by
                rcases List.mem_cons.mp hy with rfl | h_in
                · exact False.elim (hne rfl)
                · exact h_in⟩
            · rcases List.mem_cons.mp hm with rfl | h_in
              · exact False.elim (hwx rfl)
              · obtain ⟨wrs', hlen', hmem'⟩ := ihw h_in
                refine ⟨w :: wrs', by simp; omega, fun y hy hne => ?_⟩
                rcases List.mem_cons.mp hy with rfl | hy_in
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem w (hmem' y hy_in hne)
        obtain ⟨zs', hzs'_len, hzs'_mem⟩ := h_erase zs (hsub x (List.mem_cons_self ..))
        have ih_xs := ihu hxs_ub (fun y hy => hzs'_mem y (hsub y (List.mem_cons_of_mem x hy)) (hx_ne y hy))
        simp only [List.length_cons]; omega
  have h_no_small_strip_net : ∀ S : Fin n → Bool,
      ((rangeFrom 0 n).filter (fun i => if h : i < n then S ⟨i, h⟩ else false)).length ≤ s →
      (∀ (m_len : Nat) (pref : Nat → Nat) (v z : Nat),
        1 ≤ m_len → m_len ≤ T → (∀ st < m_len, pref st < q) → 1 ≤ v → v ≤ z → z ≤ n →
        (∃ A_heavy : List Nat, UniqueBounded n A_heavy ∧ r ≤ A_heavy.length ∧
          ∀ a ∈ A_heavy, (∀ st < m_len, D a st = pref st) ∧ v ≤ a + 1 ∧ a + 1 ≤ z) →
        ∃ i_hit : Fin n, S i_hit = true ∧ (∀ st < m_len, D i_hit.1 st = pref st) ∧ v ≤ i_hit.1 + 1 ∧ i_hit.1 + 1 ≤ z) →
      False := by
    intro S hS_card hS_strip
    let Sf : Nat → Bool := fun i => if h : i < n then S ⟨i, h⟩ else false
    obtain ⟨m_net, hm_in, hm_eq⟩ := allMasks_complete n Sf
    have h_filt_m_eq : (rangeFrom 0 n).filter m_net = (rangeFrom 0 n).filter Sf := by
      have h_g : ∀ xs : List Nat, (∀ x ∈ xs, x < n) → xs.filter m_net = xs.filter Sf := by
        intro xs; induction xs with
        | nil => intros; rfl
        | cons x rs ihr =>
          intro hx; simp [List.filter, hm_eq x (hx x (List.mem_cons_self ..)),
            ihr (fun y hy => hx y (List.mem_cons_of_mem x hy))]
      exact h_g (rangeFrom 0 n) (fun x hx => (mem_rangeFrom0_iff n x).mp hx)
    have hm_card : ((rangeFrom 0 n).filter m_net).length ≤ s := by
      rw [h_filt_m_eq]; exact hS_card
    have hm_fail_1 : allStagesFailF (F := F) q n L r m_net T vec_star = 1 := by
      apply hits_all_strips_implies_allStagesFail_one q n T L r hq hL vec_star h_vec_valid m_net
      intro m_len pref v z hm1 hmT h_pref hv1 hvz hzn h_ex_A
      obtain ⟨i_hit, hi_S, hi_pref, hi_v, hi_z⟩ := hS_strip m_len pref v z hm1 hmT h_pref hv1 hvz hzn h_ex_A
      refine ⟨i_hit.1, i_hit.2, ?_, hi_pref, hi_v, hi_z⟩
      rw [hm_eq i_hit.1 i_hit.2]; dsimp [Sf]; simp [i_hit.2, hi_S]
    have h_sum_ge1 : ∀ ms : List (Nat → Bool), m_net ∈ ms →
        (1 : F) ≤ sumMasksFailF q n T L r s ms vec_star := by
      intro ms; induction ms with
      | nil => intro hm; nomatch hm
      | cons m0 rs ihms =>
        intro hm
        have h_nonneg_sum : ∀ ks : List (Nat → Bool), (0 : F) ≤ sumMasksFailF (F := F) q n T L r s ks vec_star := by
          intro ks; induction ks with
          | nil => simp [sumMasksFailF]
          | cons k1 krs ihk =>
            simp only [sumMasksFailF]
            have h1 := allStagesFailF_nonneg (F := F) q n L r k1 T vec_star
            split <;> grind
        simp only [sumMasksFailF]
        rcases List.mem_cons.mp hm with rfl | h_in
        · simp only [hm_card, ↓reduceIte, hm_fail_1]
          have := h_nonneg_sum rs; grind
        · have ih1 := ihms h_in
          have h0 := allStagesFailF_nonneg (F := F) q n L r m0 T vec_star
          split <;> grind
    have h_ge1 := h_sum_ge1 (allMasks n) hm_in
    clear h_realize hS_strip hm_fail_1 h_sum_ge1; grind
  refine ⟨P2, P3, hI2, hI3, ?_, ?_, ?_⟩
  · rintro ⟨S, hS_card, hS_hits_E⟩
    refine h_no_small_strip_net S hS_card (fun m_len pref v z hm1 hmT h_pref hv1 hvz hzn ⟨A_heavy, hA_ub, hA_r, hA_in⟩ => ?_)
    obtain ⟨⟨E, hE_iff⟩, _⟩ := h_realize m_len pref v z hm1 hmT h_pref hv1 hvz hzn
    have hE_heavy : r ≤ ((rangeFrom 0 n).filter (fun i =>
        if h : i < n then decide (E.contains (P2 ⟨i, h⟩)) else false)).length := by
      have h_le := h_sub_len hA_ub (zs := (rangeFrom 0 n).filter (fun i =>
        if h : i < n then decide (E.contains (P2 ⟨i, h⟩)) else false)) (fun a ha => by
        have ha_lt := uniqueBounded_mem_lt hA_ub a ha
        apply List.mem_filter.mpr
        refine ⟨(mem_rangeFrom0_iff n a).mpr ha_lt, ?_⟩
        simp only [ha_lt, ↓reduceDIte, decide_eq_true_eq]
        exact (hE_iff ⟨a, ha_lt⟩).mpr ⟨(hA_in a ha).1, (hA_in a ha).2.1, (hA_in a ha).2.2⟩)
      omega
    obtain ⟨i_hit, hi_S, hi_in_E⟩ := hS_hits_E E hE_heavy
    obtain ⟨hi_pref, hi_v, hi_z⟩ := (hE_iff i_hit).mp hi_in_E
    exact ⟨i_hit, hi_S, hi_pref, hi_v, hi_z⟩
  · rintro ⟨S, hS_card, hS_hits_E⟩
    refine h_no_small_strip_net S hS_card (fun m_len pref v z hm1 hmT h_pref hv1 hvz hzn ⟨A_heavy, hA_ub, hA_r, hA_in⟩ => ?_)
    obtain ⟨_, ⟨E, hE_iff⟩, _⟩ := h_realize m_len pref v z hm1 hmT h_pref hv1 hvz hzn
    have hE_heavy : r ≤ ((rangeFrom 0 n).filter (fun i =>
        if h : i < n then decide (E.contains (P2 ⟨i, h⟩)) else false)).length := by
      have h_le := h_sub_len hA_ub (zs := (rangeFrom 0 n).filter (fun i =>
        if h : i < n then decide (E.contains (P2 ⟨i, h⟩)) else false)) (fun a ha => by
        have ha_lt := uniqueBounded_mem_lt hA_ub a ha
        apply List.mem_filter.mpr
        refine ⟨(mem_rangeFrom0_iff n a).mpr ha_lt, ?_⟩
        simp only [ha_lt, ↓reduceDIte, decide_eq_true_eq]
        exact (hE_iff ⟨a, ha_lt⟩).mpr ⟨(hA_in a ha).1, (hA_in a ha).2.1, (hA_in a ha).2.2⟩)
      omega
    obtain ⟨i_hit, hi_S, hi_in_E⟩ := hS_hits_E E hE_heavy
    obtain ⟨hi_pref, hi_v, hi_z⟩ := (hE_iff i_hit).mp hi_in_E
    exact ⟨i_hit, hi_S, hi_pref, hi_v, hi_z⟩
  · rintro ⟨S, hS_card, hS_hits_B⟩
    refine h_no_small_strip_net S hS_card (fun m_len pref v z hm1 hmT h_pref hv1 hvz hzn ⟨A_heavy, hA_ub, hA_r, hA_in⟩ => ?_)
    obtain ⟨_, _, ⟨B, hB_iff⟩⟩ := h_realize m_len pref v z hm1 hmT h_pref hv1 hvz hzn
    have hB_heavy : r ≤ ((rangeFrom 0 n).filter (fun i =>
        if h : i < n then decide (B.contains (P3 ⟨i, h⟩)) else false)).length := by
      have h_le := h_sub_len hA_ub (zs := (rangeFrom 0 n).filter (fun i =>
        if h : i < n then decide (B.contains (P3 ⟨i, h⟩)) else false)) (fun a ha => by
        have ha_lt := uniqueBounded_mem_lt hA_ub a ha
        apply List.mem_filter.mpr
        refine ⟨(mem_rangeFrom0_iff n a).mpr ha_lt, ?_⟩
        simp only [ha_lt, ↓reduceDIte, decide_eq_true_eq]
        exact (hB_iff ⟨a, ha_lt⟩).mpr ⟨(hA_in a ha).1, (hA_in a ha).2.1, (hA_in a ha).2.2⟩)
      omega
    obtain ⟨i_hit, hi_S, hi_in_B⟩ := hS_hits_B B hB_heavy
    obtain ⟨hi_pref, hi_v, hi_z⟩ := (hB_iff i_hit).mp hi_in_B
    exact ⟨i_hit, hi_S, hi_pref, hi_v, hi_z⟩

/-- 自然数加法/乘法与 `powF` 的无上下文爆炸域嵌入辅助引理 -/
theorem zCast_nat_add {F : Type} [Lean.Grind.Field F] (a b : Nat) :
    (zCast ((a + b : Nat) : Int) : F) = zCast (a : Int) + zCast (b : Int) := by
  have : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by omega
  rw [this]; unfold zCast; grind

theorem zCast_nat_mul {F : Type} [Lean.Grind.Field F] (a b : Nat) :
    (zCast ((a * b : Nat) : Int) : F) = zCast (a : Int) * zCast (b : Int) := by
  have : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by simp
  rw [this]; unfold zCast; grind

theorem powF_nat_cast {F : Type} [Lean.Grind.Field F] (a : Nat) :
    ∀ k : Nat, powF (zCast (a : Int) : F) k = zCast ((a ^ k : Nat) : Int)
  | 0 => by simp [powF]
  | k + 1 => by
    simp only [powF, powF_nat_cast a k, Nat.pow_succ, zCast_nat_mul]
    grind

theorem powF_inv_pair_cancel {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {x y : F} (hx : (0 : F) < x) (hy : (0 : F) < y) :
    ∀ k : Nat, powF (x / y) k * powF (y / x) k = 1
  | 0 => by simp [powF]; grind
  | k + 1 => by
    simp only [powF]
    have h_ass : ((x / y) * powF (x / y) k) * ((y / x) * powF (y / x) k) =
                 ((x / y) * (y / x)) * (powF (x / y) k * powF (y / x) k) := by grind
    rw [h_ass, powF_inv_pair_cancel hx hy k]; grind

@[simp] theorem zCast_nat_one {F : Type} [Lean.Grind.Field F] :
    (zCast ((1 : Nat) : Int) : F) = 1 := zCast_one

theorem le_trans_F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {a b c : F} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by grind

theorem mul_le_mul_of_nonneg_left_F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {a b c : F} (hc : (0 : F) ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  have := mul_nonneg_F hc (show (0 : F) ≤ b - a by grind)
  grind

theorem mul_le_mul_of_nonneg_right_F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {a b c : F} (hc : (0 : F) ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  have := mul_nonneg_F (show (0 : F) ≤ b - a by grind) hc
  grind

theorem field_one_sub_p_div_pq {F : Type} [Lean.Grind.Field F]
    {xp xp1 xq : F} (_hp : xp ≠ 0) (_hp1 : xp1 ≠ 0) (hp1_eq : xp1 = xp + 1) (hq : xq = xp * xp1) :
    1 - xp * (1 / xq) = xp / xp1 := by
  have _hnz : xp * xp1 ≠ 0 := by
    intro h0
    have : (xp * xp1) * (1 / xp1) = 0 := by rw [h0]; grind
    grind
  rw [hq]; grind

theorem field_add_one_div_p {F : Type} [Lean.Grind.Field F]
    {xp : F} (_hp : xp ≠ 0) :
    (xp + 1) / xp = 1 + 1 / xp := by grind

theorem field_mul_one_div_cancel {F : Type} [Lean.Grind.Field F]
    {xp xpt xk : F} (_hp : xp ≠ 0) (hk : xk = xp * xpt) :
    xk * (1 / xp) = xpt := by
  rw [hk]; grind

theorem field_div_mul_div_mul {F : Type} [Lean.Grind.Field F]
    (a b c j : F) :
    (a / b) * ((a / c) * j) = ((a * a) / (b * c)) * j := by grind

theorem harmonic_final_algebra_F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {xp xp7 xp2 xp1 xp22 xJ xQ xH : F}
    (hp : (0 : F) < xp) (hp7 : (0 : F) < xp7) (hp2 : (0 : F) < xp2)
    (hp22 : (0 : F) < xp22) (hQ : (0 : F) < xQ) (hJ : (0 : F) < xJ)
    (h_H : xH ≤ ((xp1 * xp1) / (xp2 * xp)) * xJ)
    (h_p5 : xp22 * (xp1 * xp1) ≤ (xp2 * xp2) * xp7) :
    (xp / xp7) * ((xQ * xp22) * xH) ≤ (xQ * xp2) * xJ := by
  have h_step1 : (xp / xp7) * ((xQ * xp22) * xH) ≤
      (xp / xp7) * ((xQ * xp22) * (((xp1 * xp1) / (xp2 * xp)) * xJ)) := by
    have h1 := mul_le_mul_of_nonneg_left_F (show (0 : F) ≤ xQ * xp22 by have := mul_pos_F hQ hp22; grind) h_H
    exact mul_le_mul_of_nonneg_left_F (show (0 : F) ≤ xp / xp7 by have := div_pos_F hp hp7; grind) h1
  have h_ratio : (xp / xp7) * xp22 * ((xp1 * xp1) / (xp2 * xp)) ≤ xp2 := by
    have h_den := mul_pos_F hp7 hp2
    have _hp2p := mul_pos_F hp2 hp
    exact Classical.byContradiction fun h_gt => by
      have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right
        (show xp2 < (xp / xp7) * xp22 * ((xp1 * xp1) / (xp2 * xp)) by grind) h_den
      have hid : ((xp / xp7) * xp22 * ((xp1 * xp1) / (xp2 * xp))) * (xp7 * xp2) = xp22 * (xp1 * xp1) := by grind
      rw [hid] at hm; grind
  have h_step2 := mul_le_mul_of_nonneg_right_F
    (show (0 : F) ≤ xQ * xJ by have := mul_pos_F hQ hJ; grind) h_ratio
  have h_rearr1 : (xp / xp7) * ((xQ * xp22) * (((xp1 * xp1) / (xp2 * xp)) * xJ)) =
      ((xp / xp7) * xp22 * ((xp1 * xp1) / (xp2 * xp))) * (xQ * xJ) := by grind
  have h_rearr2 : xp2 * (xQ * xJ) = (xQ * xp2) * xJ := by grind
  rw [h_rearr1] at h_step1
  rw [h_rearr2] at h_step2
  exact le_trans_F h_step1 h_step2

theorem nat_6L_le_p3_pt7 (p t : Nat) (hp : 16 ≤ p) (ht : 6 * (p + 2) ≤ t) :
    6 * (p + 2) * ((p + 1) * (p + 1) * (p * p * (p * p * p * t * t) * (p * p * p * t * t))) ≤
      p * (p * p) * ((p * t) ^ 7) := by
  have ht2 : p + 1 ≤ t := by omega
  have hm1 : (6 * (p + 2)) * ((p + 1) * (p + 1)) ≤ t * (t * t) :=
    Nat.mul_le_mul ht (Nat.mul_le_mul ht2 ht2)
  have hp2 : 1 ≤ p * p := Nat.mul_pos (by omega) (by omega)
  have hm2 : 1 * ((6 * (p + 2)) * ((p + 1) * (p + 1))) ≤ (p * p) * (t * (t * t)) :=
    Nat.mul_le_mul hp2 hm1
  let W84 := (p * p * p * p * p * p * p * p) * (t * t * t * t)
  have hm3 := Nat.mul_le_mul_right W84 hm2
  have h_pt7 : (p * t) ^ 7 = (p * t) * (p * t) * (p * t) * (p * t) * (p * t) * (p * t) * (p * t) := by
    simp [Nat.pow_succ]
  rw [h_pt7]
  have e_l : (1 * ((6 * (p + 2)) * ((p + 1) * (p + 1)))) * W84 =
             6 * (p + 2) * ((p + 1) * (p + 1) * (p * p * (p * p * p * t * t) * (p * p * p * t * t))) := by
    dsimp [W84]; grind
  have e_r : ((p * p) * (t * (t * t))) * W84 =
             p * (p * p) * ((p * t) * (p * t) * (p * t) * (p * t) * (p * t) * (p * t) * (p * t)) := by
    dsimp [W84]; grind
  omega

theorem nat_p5_ratio_bound (p : Nat) (hp : 16 ≤ p) :
    (p + 2) * (p + 1) * (p + 1) * (p + 1) * (p + 1) ≤ (p * p * p * p) * (p + 7) := by
  have hp2 : 16 * p ≤ p * p := Nat.mul_le_mul_right p hp
  have hp3 : 16 * (p * p) ≤ p * p * p := by
    have := Nat.mul_le_mul_right (p * p) hp; grind
  have h_sub1 : 14 * (p * p * p) + 16 * (p * p) + 9 * p + 2 ≤ p * p * p * p := by
    have hp4 : 16 * (p * p * p) ≤ p * p * p * p := by
      have := Nat.mul_le_mul_right (p * p * p) hp; grind
    have a4 : p * p ≤ p * p * p := by
      have := Nat.mul_le_mul_left (p * p) (show 1 ≤ p by omega); grind
    omega
  have h_int : (((p + 2) * (p + 1) * (p + 1) * (p + 1) * (p + 1) : Nat) : Int) ≤
               (((p * p * p * p) * (p + 7) : Nat) : Int) := by
    have h_sI : (14 : Int) * ((p : Int) * (p : Int) * (p : Int)) +
                16 * ((p : Int) * (p : Int)) + 9 * (p : Int) + 2 ≤
                (p : Int) * (p : Int) * (p : Int) * (p : Int) := by
      have h0 := Int.ofNat_le.mpr h_sub1; simp at h0; grind
    have h_diff_id : (((p : Int) * (p : Int) * (p : Int) * (p : Int)) * ((p : Int) + 7)) -
                     (((p : Int) + 2) * ((p : Int) + 1) * ((p : Int) + 1) * ((p : Int) + 1) * ((p : Int) + 1)) =
                     (p : Int) * (p : Int) * (p : Int) * (p : Int) -
                     ((14 : Int) * ((p : Int) * (p : Int) * (p : Int)) +
                      16 * ((p : Int) * (p : Int)) + 9 * (p : Int) + 2) := by grind
    have h_l : (((p + 2) * (p + 1) * (p + 1) * (p + 1) * (p + 1) : Nat) : Int) =
               ((p : Int) + 2) * ((p : Int) + 1) * ((p : Int) + 1) * ((p : Int) + 1) * ((p : Int) + 1) := by simp
    have h_r : (((p * p * p * p) * (p + 7) : Nat) : Int) =
               ((p : Int) * (p : Int) * (p : Int) * (p : Int)) * ((p : Int) + 7) := by simp
    rw [h_l, h_r]; omega
  exact Int.ofNat_le.mp h_int

/-- 同一样本规模下，椭圆与球均存在由互异点组成的强网难例。 -/
def HardSample (F : Type)
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] (n r s : Nat) : Prop :=
  ∃ (P2 : Fin n → F × F) (P3 : Fin n → F × F × F),
      (∀ i j, P2 i = P2 j → i = j) ∧ (∀ i j, P3 i = P3 j → i = j) ∧
      (¬ ∃ S : Fin n → Bool,
        ((rangeFrom 0 n).filter (fun i => if h : i < n then S ⟨i, h⟩ else false)).length ≤ s ∧
        (∀ E : AxisBox F,
          r ≤ ((rangeFrom 0 n).filter (fun i => if h : i < n then decide (E.contains (P2 ⟨i, h⟩)) else false)).length →
          ∃ i : Fin n, S i = true ∧ E.contains (P2 i))) ∧
      (¬ ∃ S : Fin n → Bool,
        ((rangeFrom 0 n).filter (fun i => if h : i < n then S ⟨i, h⟩ else false)).length ≤ s ∧
        (∀ E : ContinuousAxisEllipse2 F,
          r ≤ ((rangeFrom 0 n).filter (fun i => if h : i < n then decide (E.contains (P2 ⟨i, h⟩)) else false)).length →
          ∃ i : Fin n, S i = true ∧ E.contains (P2 i))) ∧
      (¬ ∃ S : Fin n → Bool,
        ((rangeFrom 0 n).filter (fun i => if h : i < n then S ⟨i, h⟩ else false)).length ≤ s ∧
        (∀ B : ContinuousBall3 F,
          r ≤ ((rangeFrom 0 n).filter (fun i => if h : i < n then decide (B.contains (P3 ⟨i, h⟩)) else false)).length →
          ∃ i : Fin n, S i = true ∧ B.contains (P3 i)))

def scaleArg (p d : Nat) := d + 6 * (p + 2)
def scaleJ (p d : Nat) := p * p * p * scaleArg p d * scaleArg p d
def scaleD (p d : Nat) := 7 * (p * p * scaleArg p d)
def scaleDepth (p d : Nat) := bSeq p (scaleJ p d + scaleD p d)
def scaleBlock (p d : Nat) := scaleDepth p d * (p * (p + 1)) ^ (2 * scaleDepth p d)
def scaleBase (p d : Nat) := scaleBlock p d * ((p + 2) * (p + 1) * (p + 1))
def scaleBudget (p d : Nat) := scaleBlock p d * (p * p) * scaleJ p d

/-- 任意正整数倍样本规模都重新通过概率存在定理获得互异点见证。 -/
def AllMultiples (F : Type)
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] (p d : Nat) : Prop :=
  ∀ b : Nat, 0 < b → ∃ r : Nat, 0 < r ∧
    HardSample F ((scaleBase p d * b) * r) r (scaleBudget p d * b)

/-- **主定理 32.2b（无空洞显式参数实例化：三维有界开球与平面轴平行开椭圆强 ε-net 单位自然对数前导系数双对数下界定理）**：
    对任意线性有序域 `F`（涵盖 ℝ 与 ℚ）、**任意精度整数 `p ≥ 16`**（使前导系数 `p / (p + 7) = 1 - 7 / (p + 7) → 1`！）
    及**任意趋于无穷的尺度指标 `d : Nat`**，令基数 `q = p * (p + 1)`，显式存在整数尺度 `(n, T, r, s)` 满足：
    1. **尺度双对数锁定**：`d ≤ T`, `d ≤ r`, 且 `q^(2 * T) ≤ n / r ≤ q^(3 * T + 3)`（即 `ln ln(1/ε) = ln T + O_p(1)`，`ε = r / n → 0`）；
    2. **单位自然对数前导系数下界**：
       `((p : F) / (p + 7)) * ((n / r : F) * (harmonicF T - harmonicF (p * p))) ≤ (s : F)`（其中有理调和数 `H_T > ln(T + 1)`，
       且当 `p → ∞` 时有理系数 `p / (p + 7) → 1`！）；
    3. **连续几何强 ε-net 严格下界 `τ > s`**：存在 `F³` 中 `n` 点集 `P3` 与 `F²` 中 `n` 点集 `P2`，使得**不存在**任何大小 `≤ s` 的样本子集
       能命中全部含至少 `r` 个样本点的连续三维有界开球 `ContinuousBall3 F`（或连续平面轴平行开椭圆 `ContinuousAxisEllipse2 F`）！ -/
theorem double_log_with_multiplesF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (p d : Nat) (hp : 16 ≤ p) :
    AllMultiples F p d ∧
    (let q := p * (p + 1)
    ∃ (n T r s : Nat) (P2 : Fin n → F × F) (P3 : Fin n → F × F × F),
      (∀ i j, P2 i = P2 j → i = j) ∧ (∀ i j, P3 i = P3 j → i = j) ∧
      2 ≤ n ∧ 1 ≤ r ∧ r < n ∧ d ≤ T ∧ d ≤ r ∧
      q ^ (2 * T) ≤ n / r ∧ n / r ≤ q ^ (3 * T + 3) ∧
      (zCast (F := F) (p : Int) / zCast ((p + 7 : Nat) : Int)) *
        ((zCast (n : Int) / zCast (r : Int)) * (harmonicF (F := F) T - harmonicF (F := F) (p * p))) ≤ zCast (s : Int) ∧
      (¬ ∃ S : Fin n → Bool,
        ((rangeFrom 0 n).filter (fun i => if h : i < n then S ⟨i, h⟩ else false)).length ≤ s ∧
        (∀ E : ContinuousAxisEllipse2 F,
          r ≤ ((rangeFrom 0 n).filter (fun i => if h : i < n then decide (E.contains (P2 ⟨i, h⟩)) else false)).length →
          ∃ i : Fin n, S i = true ∧ E.contains (P2 i))) ∧
      (¬ ∃ S : Fin n → Bool,
        ((rangeFrom 0 n).filter (fun i => if h : i < n then S ⟨i, h⟩ else false)).length ≤ s ∧
        (∀ B : ContinuousBall3 F,
          r ≤ ((rangeFrom 0 n).filter (fun i => if h : i < n then decide (B.contains (P3 ⟨i, h⟩)) else false)).length →
          ∃ i : Fin n, S i = true ∧ B.contains (P3 i)))) := by
  have _h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  let q : Nat := p * (p + 1)
  have hq : 2 ≤ q := by
    have : 16 * 17 ≤ p * (p + 1) := Nat.mul_le_mul hp (by omega)
    dsimp [q]; omega
  -- 使用不透明局部变量隔离 `t, Ksub, D, J, T`，彻底消除 `bSeq` 与高次多项式在 `whnf` / `grind` 中的展开！
  obtain ⟨t, ht_def⟩ : ∃ v : Nat, v = d + 6 * (p + 2) := ⟨_, rfl⟩
  have ht_ge : 108 ≤ t := by omega
  have ht_6p : 6 * (p + 2) ≤ t := by omega
  have hd_le_t : d ≤ t := by omega
  have ht_sched : t = scaleArg p d := ht_def
  clear ht_def
  let Ksub : Nat := p * p * t
  let D : Nat := 7 * Ksub
  let J : Nat := p * p * p * t * t
  have hJ_ge : 16 ≤ J := by
    have p3 : 16 ≤ p * p * p := by
      have h1 : 16 * 16 ≤ p * p := Nat.mul_le_mul hp hp
      have h2 : 256 * 16 ≤ (p * p) * p := Nat.mul_le_mul h1 hp
      omega
    have t2 : 1 ≤ t * t := Nat.mul_pos (by omega) (by omega)
    have hm := Nat.mul_le_mul p3 t2
    have heq : (p * p * p) * (t * t) = J := by dsimp [J]; grind
    omega
  have hd_J : d ≤ J := by
    have p3t : 1 ≤ p * p * p * t :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    have hm := Nat.mul_le_mul_left t p3t
    have heq : t * (p * p * p * t) = J := by dsimp [J]; grind
    omega
  -- 提取 `T = bSeq p (J + D)` 的全部 4 条性质后立即 `clear hT_def`，杜绝 `bSeq` 展开！
  obtain ⟨T, hT_def⟩ : ∃ v : Nat, v = bSeq p (J + D) := ⟨_, rfl⟩
  have hT_ge_p2 : p * p ≤ T := by rw [hT_def]; exact bSeq_ge_p_sq p (J + D)
  have hT_ge1 : 1 ≤ T := by
    have : 16 * 16 ≤ p * p := Nat.mul_le_mul hp hp; omega
  have hd_le_T : d ≤ T := by
    have h_b_mono : ∀ m, p * p + m ≤ bSeq p m := by
      intro m; induction m with
      | zero => simp [bSeq]
      | succ m' ihm =>
        simp only [bSeq]
        have hbm : p * p ≤ bSeq p m' := bSeq_ge_p_sq p m'
        have h_div1 : 1 ≤ (bSeq p m' + p - 1) / p := by
          have hp2_16 : 16 * 16 ≤ p * p := Nat.mul_le_mul hp hp
          have h_mod := Nat.div_add_mod (bSeq p m' + p - 1) p
          have h_rem : (bSeq p m' + p - 1) % p < p := Nat.mod_lt _ (by omega)
          by_cases h0 : (bSeq p m' + p - 1) / p = 0
          · rw [h0, Nat.mul_zero, Nat.zero_add] at h_mod; omega
          · exact Nat.pos_of_ne_zero h0
        omega
    have hm := h_b_mono (J + D)
    rw [← hT_def] at hm; omega
  obtain ⟨hb_growth, hb_harm⟩ := bSeq_growth_and_harmonicF (F := F) p (by omega) (J + D)
  rw [← hT_def] at hb_growth hb_harm
  have hJ_sched : J = scaleJ p d := by dsimp [J, scaleJ]; rw [ht_sched]
  have hT_sched : T = scaleDepth p d := by
    rw [hT_def]; dsimp [scaleDepth]; rw [hJ_sched]; congr 2
    dsimp [D, Ksub, scaleD]; rw [ht_sched]
  clear hT_def
  let r : Nat := p * p * J * J
  let L : Nat := (p + 1) * (p + 1) * r
  let K : Nat := p * J
  have hr_ge : 2 * q < r := by
    have hq_le : 2 * q ≤ (p * p) * 4 := by
      have h1 : 2 * q = 2 * (p * p) + 2 * p := by dsimp [q]; grind
      have h2 : 16 * p ≤ p * p := Nat.mul_le_mul_right p hp
      omega
    have hJ2 : 16 * 16 ≤ J * J := Nat.mul_le_mul hJ_ge hJ_ge
    have hm := Nat.mul_le_mul_left (p * p) hJ2
    have heq : (p * p) * (J * J) = r := by dsimp [r]; grind
    omega
  have hr_ge1 : 1 ≤ r := by omega
  have hd_le_r : d ≤ r := by
    have hp2J_pos : 1 ≤ p * p * J :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hm := Nat.mul_le_mul hp2J_pos hd_J
    have heq : (p * p * J) * J = r := rfl
    omega
  have hL_ge1 : 1 ≤ L := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hr_ge1
  -- 同样将指数因子 `Q2T = q ^ (2 * T)` 隔离为不透明自然数变量！
  obtain ⟨Q2T, hQ2T_def⟩ : ∃ v : Nat, v = q ^ (2 * T) := ⟨_, rfl⟩
  have hq2T_pos : 1 ≤ Q2T := by
    rw [hQ2T_def]
    have hI := int_pow_ge_one (q : Int) (by omega) (2 * T)
    exact Int.ofNat_le.mp (by simpa using hI)
  obtain ⟨QT, hQT_def⟩ : ∃ v : Nat, v = q ^ T := ⟨_, rfl⟩
  have h_qT_2T : QT ≤ Q2T := by
    rw [hQT_def, hQ2T_def]
    have hI := int_pow_mono_exp (q : Int) (by omega) (show T ≤ 2 * T by omega)
    exact Int.ofNat_le.mp (by simpa using hI)
  let M0 : Nat := p * T * Q2T
  let Wn : Nat := (p + 2) * (p + 1) * (p + 1) * r * Q2T
  let n : Nat := T * Wn
  let s : Nat := M0 * K
  let k0 : Nat := Wn + 1
  have hr_lt_n : r < n := by
    have h_p3_ge2 : 2 ≤ (p + 2) * (p + 1) * (p + 1) := by
      have : 16 * 16 ≤ (p + 2) * (p + 1) := Nat.mul_le_mul (by omega) (by omega)
      have := Nat.mul_le_mul this (show 1 ≤ p + 1 by omega)
      omega
    have h2 : 2 * 1 ≤ ((p + 2) * (p + 1) * (p + 1)) * Q2T := Nat.mul_le_mul h_p3_ge2 hq2T_pos
    have h3 : 1 * 2 ≤ T * (((p + 2) * (p + 1) * (p + 1)) * Q2T) := Nat.mul_le_mul hT_ge1 (by omega)
    have hm := Nat.mul_le_mul_right r h3
    have heq : (T * (((p + 2) * (p + 1) * (p + 1)) * Q2T)) * r = n := by dsimp [n, Wn]; grind
    omega
  -- 1. 核验 Chebyshev 条件
  have h_qr : q * r < L := by
    have hq_lt : q < (p + 1) * (p + 1) := by dsimp [q]; grind
    exact Nat.mul_lt_mul_of_pos_right hq_lt hr_ge1
  have h_cheb : 2 * L * (q - 1) ≤ (L - q * r) * (L - q * r) := by
    have h_diff : L - q * r = (p + 1) * r := by
      have : (p + 1) * (p + 1) * r = p * (p + 1) * r + (p + 1) * r := by grind
      dsimp [L, q]; omega
    rw [h_diff]
    have h1 : 2 * (q - 1) ≤ r := by omega
    have hm := Nat.mul_le_mul_left ((p + 1) * (p + 1) * r) h1
    have e1 : ((p + 1) * (p + 1) * r) * (2 * (q - 1)) = 2 * L * (q - 1) := by dsimp [L]; grind
    have e2 : ((p + 1) * (p + 1) * r) * r = ((p + 1) * r) * ((p + 1) * r) := by grind
    omega
  -- 2. 核验分块余项条件：s + L * (M0 + QT) ≤ n
  have h_n_ge_QT : s + L * (M0 + QT) ≤ n := by
    have h_pn : p * n = p * (L * M0) + L * M0 + L * M0 := by
      dsimp [n, Wn, L, M0]; grind
    have h_ps : p * s ≤ L * M0 := by
      have hpK_L : p * K ≤ L := by
        have h_fac : 1 ≤ (p + 1) * (p + 1) * J :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        have hm2 := Nat.mul_le_mul_left (p * p * J) h_fac
        have eq_l : (p * p * J) * 1 = p * K := by dsimp [K]; grind
        have eq_r : (p * p * J) * ((p + 1) * (p + 1) * J) = L := by dsimp [L, r]; grind
        omega
      have hm := Nat.mul_le_mul_left M0 hpK_L
      have e1 : M0 * (p * K) = p * s := by dsimp [s]; grind
      have e2 : M0 * L = L * M0 := Nat.mul_comm M0 L
      omega
    have h_pqT : p * (L * QT) ≤ L * M0 := by
      have h1 : 1 * QT ≤ T * Q2T := Nat.mul_le_mul hT_ge1 h_qT_2T
      have hm := Nat.mul_le_mul_left (p * L) h1
      have e1 : (p * L) * (1 * QT) = p * (L * QT) := by grind
      have e2 : (p * L) * (T * Q2T) = L * M0 := by dsimp [M0]; grind
      omega
    have h_tot_p : p * (s + L * (M0 + QT)) ≤ p * n := by
      have : p * (s + L * (M0 + QT)) = p * s + p * (L * M0) + p * (L * QT) := by grind
      omega
    exact Classical.byContradiction fun h_not => by
      have hm : p * (n + 1) ≤ p * (s + L * (M0 + QT)) := Nat.mul_le_mul_left p (by omega)
      have : p * (n + 1) = p * n + p := Nat.mul_succ p n
      omega
  -- 3. 核验存活指数条件（全程无任何 `q ^ T` 或 `bSeq` 进入 `grind`！）
  have h_union : n + 1 ≤ T * k0 := by
    have : T * k0 = n + T := by dsimp [k0, n]; rw [Nat.mul_succ]
    omega
  let u : F := (zCast (q : Int) - 1) / zCast (q : Int)
  have hpF : (0 : F) < zCast (p : Int) := zCast_pos_of_pos (by omega)
  have hp1F : (0 : F) < zCast ((p + 1 : Nat) : Int) := zCast_pos_of_pos (by omega)
  have hqF : (0 : F) < zCast (q : Int) := zCast_pos_of_pos (by omega)
  have h_uK_lo : powF (zCast (F := F) (p : Int) / zCast ((p + 1 : Nat) : Int)) J ≤ powF u K := by
    clear hQ2T_def hQT_def
    dsimp [K]
    rw [powF_mul u p J]
    have h_u_eq : u = 1 - 1 / zCast (q : Int) := by dsimp [u]; grind
    rw [h_u_eq]
    have h_bern := bernoulli_one_subF (1 / zCast (F := F) (q : Int))
      (by have := div_pos_F (show (0 : F) < 1 by grind) hqF; grind)
      (div_le_of_le_mul_pos_F hqF (by
        have := zCast_le_of_le (F := F) (show 1 ≤ (q : Int) by omega); rw [zCast_one] at this; grind)) p
    have h_pq_eq : (1 : F) - zCast (p : Int) * (1 / zCast (q : Int)) =
        zCast (p : Int) / zCast ((p + 1 : Nat) : Int) :=
      field_one_sub_p_div_pq (by grind) (by grind)
        (by rw [zCast_nat_add p 1, zCast_nat_one]) (zCast_nat_mul p (p + 1))
    rw [h_pq_eq] at h_bern
    exact powF_mono (by have := div_pos_F hpF hp1F; grind) h_bern J
  have h_TuK_lo : zCast (F := F) ((p * p : Nat) : Int) * powF (zCast ((p + 1 : Nat) : Int) / zCast (p : Int)) D ≤
      zCast (T : Int) * powF u K := by
    clear hQ2T_def hQT_def
    rw [Nat.add_comm J D, powF_add] at hb_growth
    have h_cancel_J := powF_inv_pair_cancel hp1F hpF J
    have huJ_pos := powF_pos (div_pos_F hpF hp1F) J
    have _p1 := mul_nonneg_F (show (0 : F) ≤ zCast (T : Int) -
      zCast ((p * p : Nat) : Int) *
        (powF (zCast ((p + 1 : Nat) : Int) / zCast (p : Int)) D *
         powF (zCast ((p + 1 : Nat) : Int) / zCast (p : Int)) J) by grind)
      (show (0 : F) ≤ powF (zCast (p : Int) / zCast ((p + 1 : Nat) : Int)) J by grind)
    have hT_posF : (0 : F) ≤ zCast (T : Int) := zCast_nonneg_of_nonneg (by omega)
    have _p2 := mul_nonneg_F hT_posF
      (show (0 : F) ≤ powF u K - powF (zCast (p : Int) / zCast ((p + 1 : Nat) : Int)) J by grind)
    have h_assoc : (zCast (F := F) ((p * p : Nat) : Int) *
        (powF (zCast ((p + 1 : Nat) : Int) / zCast (p : Int)) D *
         powF (zCast ((p + 1 : Nat) : Int) / zCast (p : Int)) J)) *
        powF (zCast (p : Int) / zCast ((p + 1 : Nat) : Int)) J =
        zCast ((p * p : Nat) : Int) * powF (zCast ((p + 1 : Nat) : Int) / zCast (p : Int)) D *
        (powF (zCast ((p + 1 : Nat) : Int) / zCast (p : Int)) J *
         powF (zCast (p : Int) / zCast ((p + 1 : Nat) : Int)) J) := by grind
    rw [h_cancel_J] at h_assoc
    grind
  have h_k0_bound : 3 * zCast (F := F) (k0 : Int) ≤ zCast (M0 : Int) * powF u K := by
    clear hQ2T_def hQT_def
    have h_D_pow : zCast (F := F) (((p * t) ^ 7 : Nat) : Int) ≤
        powF (zCast ((p + 1 : Nat) : Int) / zCast (p : Int)) D := by
      have h_mulD : D = Ksub * 7 := by dsimp [D]; omega
      rw [h_mulD, powF_mul]
      have h_1add : zCast (F := F) ((p + 1 : Nat) : Int) / zCast (p : Int) = 1 + 1 / zCast (p : Int) := by
        rw [zCast_nat_add p 1, zCast_nat_one]
        exact field_add_one_div_p (by grind)
      rw [h_1add]
      have h_b1 := bernoulli_one_addF ((1 : F) / zCast (p : Int))
        (by have := div_pos_F (show (0 : F) < 1 by grind) hpF; grind) Ksub
      have h_K_div : zCast (F := F) (Ksub : Int) * (1 / zCast (p : Int)) = zCast ((p * t : Nat) : Int) := by
        have h_kc : (zCast (Ksub : Int) : F) = zCast (p : Int) * zCast ((p * t : Nat) : Int) := by
          have : Ksub = p * (p * t) := by dsimp [Ksub]; grind
          rw [this, zCast_nat_mul]
        exact field_mul_one_div_cancel (by grind) h_kc
      rw [h_K_div] at h_b1
      have h_pt_ge : zCast (F := F) ((p * t : Nat) : Int) ≤ powF (1 + 1 / zCast (p : Int)) Ksub := by
        have : (0 : F) ≤ 1 := by grind
        exact le_trans_F (show zCast (F := F) ((p * t : Nat) : Int) ≤ 1 + zCast ((p * t : Nat) : Int) by grind) h_b1
      have h_pt_0 : (0 : F) ≤ zCast ((p * t : Nat) : Int) := zCast_nonneg_of_nonneg (by omega)
      have h_m7 := powF_mono h_pt_0 h_pt_ge 7
      rw [powF_nat_cast (p * t) 7] at h_m7
      exact h_m7
    have h_nat_7 : 6 * (p + 2) * L ≤ p * (p * p) * ((p * t) ^ 7) :=
      nat_6L_le_p3_pt7 p t hp ht_6p
    have h_F_7 := zCast_le_of_le (F := F) (Int.ofNat_le.mpr h_nat_7)
    rw [zCast_nat_mul (p * (p * p)) ((p * t) ^ 7), zCast_nat_mul p (p * p)] at h_F_7
    have hp2_0 : (0 : F) ≤ zCast ((p * p : Nat) : Int) := zCast_nonneg_of_nonneg (by omega)
    have hp_0 : (0 : F) ≤ zCast (p : Int) := zCast_nonneg_of_nonneg (by omega)
    have h_step_D : (zCast (F := F) (p : Int) * zCast ((p * p : Nat) : Int)) * zCast (((p * t) ^ 7 : Nat) : Int) ≤
        zCast (p : Int) * (zCast ((p * p : Nat) : Int) * powF (zCast ((p + 1 : Nat) : Int) / zCast (p : Int)) D) := by
      have hm1 := mul_le_mul_of_nonneg_left_F hp2_0 h_D_pow
      have hm2 := mul_le_mul_of_nonneg_left_F hp_0 hm1
      have hass : (zCast (F := F) (p : Int) * zCast ((p * p : Nat) : Int)) * zCast (((p * t) ^ 7 : Nat) : Int) =
                  zCast (p : Int) * (zCast ((p * p : Nat) : Int) * zCast (((p * t) ^ 7 : Nat) : Int)) := by grind
      rw [hass]; exact hm2
    have h_step_T : zCast (F := F) (p : Int) *
        (zCast ((p * p : Nat) : Int) * powF (zCast ((p + 1 : Nat) : Int) / zCast (p : Int)) D) ≤
        zCast (p : Int) * (zCast (T : Int) * powF u K) :=
      mul_le_mul_of_nonneg_left_F hp_0 h_TuK_lo
    have h_6L_le : zCast (F := F) ((6 * (p + 2) * L : Nat) : Int) ≤ zCast (p : Int) * (zCast (T : Int) * powF u K) :=
      le_trans_F (le_trans_F h_F_7 h_step_D) h_step_T
    have h_k0_Wn : 3 * k0 ≤ (6 * (p + 2) * L) * Q2T := by
      have h_Wn_pos : 1 ≤ Wn :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hr_ge1) hq2T_pos
      have : k0 ≤ 2 * Wn := by dsimp [k0]; omega
      have h3 : 3 * k0 ≤ 6 * Wn := by omega
      have heq : 6 * Wn = (6 * (p + 2) * L) * Q2T := by dsimp [Wn, L]; grind
      omega
    have h_k0F := zCast_le_of_le (F := F) (Int.ofNat_le.mpr h_k0_Wn)
    have h_3c : (zCast ((3 : Nat) : Int) : F) = 3 := by unfold zCast; grind
    rw [zCast_nat_mul 3 k0, h_3c, zCast_nat_mul (6 * (p + 2) * L) Q2T] at h_k0F
    have hM_def : M0 = (p * T) * Q2T := rfl
    have h_M0_c : (zCast (M0 : Int) : F) = (zCast (p : Int) * zCast (T : Int)) * zCast (Q2T : Int) := by
      rw [hM_def, zCast_nat_mul (p * T) Q2T, zCast_nat_mul p T]
    have hq2TF : (0 : F) ≤ zCast (Q2T : Int) := zCast_nonneg_of_nonneg (by omega)
    have h_mul_Q := mul_le_mul_of_nonneg_right_F hq2TF h_6L_le
    have h_rhs_eq : (zCast (F := F) (p : Int) * (zCast (T : Int) * powF u K)) * zCast (Q2T : Int) =
                    zCast (M0 : Int) * powF u K := by
      rw [h_M0_c]; grind
    rw [h_rhs_eq] at h_mul_Q
    exact le_trans_F h_k0F h_mul_Q
  -- 4. 调用概率存在性桥接主定理得到 P2, P3！
  have h_n_ge : s + L * (M0 + q ^ T) ≤ n := by rw [← hQT_def]; exact h_n_ge_QT
  constructor
  · intro b hb
    have hnb : 2 ≤ n*b := Nat.le_trans (by omega : 2 ≤ n) (by simpa using Nat.mul_le_mul_left n hb)
    have hmul : s*b + L*(M0*b + q^T) ≤ n*b := by
      have h1 := Nat.mul_le_mul_right b h_n_ge
      have h2 : q^T ≤ q^T*b := by simpa using Nat.mul_le_mul_left (q^T) hb
      have h3 := Nat.mul_le_mul_left L h2
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at h1 ⊢
      omega
    have hku : 3*zCast (F := F) ((k0*b : Nat) : Int) ≤ zCast ((M0*b : Nat) : Int)*powF u K := by
      have hm := mul_le_mul_of_nonneg_right_F (zCast_nonneg_of_nonneg (F := F) (show 0 ≤ (b : Int) by omega)) h_k0_bound
      rw [zCast_nat_mul, zCast_nat_mul]
      grind
    have hnu : n*b+1 ≤ T*(k0*b) := by
      have h := Nat.mul_le_mul_right b h_union
      change (n+1)*b ≤ (T*k0)*b at h
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc T k0 b] at h; omega
    have hHard : HardSample F (n*b) r (s*b) :=
      probabilistic_existence_no_small_strong_netF q (n*b) T L r (s*b) (M0*b) K (k0*b)
        hq hnb hT_ge1 hL_ge1 h_qr h_cheb hmul (by dsimp [s]; grind) hku hnu
    have hNb : n = scaleBase p d * r := by
      dsimp only [scaleBase, scaleBlock]; rw [← hT_sched, ← hQ2T_def]
      dsimp [n,Wn]; grind
    have hSb : s = scaleBudget p d := by
      dsimp only [scaleBudget, scaleBlock]; rw [← hT_sched, ← hQ2T_def, ← hJ_sched]
      dsimp [s,M0,K]; grind
    refine ⟨r, hr_ge1, ?_⟩
    have hsize : n*b = scaleBase p d*b*r := by rw [hNb]; grind
    rwa [hsize, hSb] at hHard
  clear ht_sched hJ_sched hT_sched
  obtain ⟨P2, P3, hI2, hI3, _, h_no_E2, h_no_B3⟩ :=
    probabilistic_existence_no_small_strong_netF (F := F) q n T L r s M0 K k0
      hq (by omega) hT_ge1 hL_ge1 h_qr h_cheb h_n_ge (Nat.le_refl s) h_k0_bound h_union
  refine ⟨n, T, r, s, P2, P3, hI2, hI3, by omega, hr_ge1, hr_lt_n, hd_le_T, hd_le_r, ?_, ?_, ?_, h_no_E2, h_no_B3⟩
  · -- q^(2 * T) ≤ n / r
    rw [← hQ2T_def]
    have h_div_exact : n / r = (T * (p + 2) * (p + 1) * (p + 1)) * Q2T := by
      have h_eq : n = ((T * (p + 2) * (p + 1) * (p + 1)) * Q2T) * r := by dsimp [n, Wn]; grind
      rw [h_eq, Nat.mul_div_cancel _ (by omega)]
    rw [h_div_exact]
    have h1 : 1 ≤ T * (p + 2) * (p + 1) * (p + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hT_ge1 (by omega)) (by omega)) (by omega)
    have hm := Nat.mul_le_mul_right Q2T h1
    simpa using hm
  · -- n / r ≤ q^(3 * T + 3)
    have h_div_exact : n / r = (T * ((p + 2) * (p + 1) * (p + 1))) * Q2T := by
      have h_eq : n = ((T * ((p + 2) * (p + 1) * (p + 1))) * Q2T) * r := by dsimp [n, Wn]; grind
      rw [h_eq, Nat.mul_div_cancel _ (by omega)]
    rw [h_div_exact, hQ2T_def]
    have h_T_qT : T ≤ q ^ T := by
      have h_2T : ∀ m : Nat, m ≤ 2 ^ m := by
        intro m; induction m with
        | zero => simp
        | succ m' ihm =>
          rw [Nat.pow_succ]
          have h2_1 : 1 ≤ 2 ^ m' := by
            have hI := int_pow_ge_one 2 (by omega) m'; exact Int.ofNat_le.mp (by simpa using hI)
          omega
      have h_2_q : ∀ m : Nat, 2 ^ m ≤ q ^ m := by
        intro m; induction m with
        | zero => simp
        | succ m' ihm =>
          rw [Nat.pow_succ, Nat.pow_succ]
          exact Nat.mul_le_mul ihm hq
      exact Nat.le_trans (h_2T T) (h_2_q T)
    have h_poly_q3 : (p + 2) * (p + 1) * (p + 1) ≤ q ^ 3 := by
      have h1 : p + 2 ≤ p * p := by
        have : 16 * p ≤ p * p := Nat.mul_le_mul_right p hp
        omega
      have hm1 := Nat.mul_le_mul_right ((p + 1) * (p + 1)) h1
      have h_q2 : (p * p) * ((p + 1) * (p + 1)) = q * q := by dsimp [q]; grind
      have h_q3 : (q * q) * 1 ≤ (q * q) * q := Nat.mul_le_mul_left (q * q) (by omega)
      have heq3 : q ^ 3 = (q * q) * q := by simp [Nat.pow_succ]
      rw [Nat.mul_assoc (p + 2) (p + 1) (p + 1)]
      omega
    have hm := Nat.mul_le_mul_right (q ^ (2 * T)) (Nat.mul_le_mul h_T_qT h_poly_q3)
    have h_exp_eq : ((q ^ T) * (q ^ 3)) * (q ^ (2 * T)) = q ^ (3 * T + 3) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      have : T + 3 + 2 * T = 3 * T + 3 := by omega
      rw [this]
    rw [h_exp_eq] at hm
    exact hm
  · -- 单位前导系数调和数下界（先清除全部高指数绑定，纯有理代数！）
    clear hQ2T_def hQT_def h_n_ge h_no_E2 h_no_B3
    have h_pD_le_J : p * D ≤ J := by
      have h7t : 7 ≤ t := by omega
      have hm := Nat.mul_le_mul_left (p * p * p * t) h7t
      have e1 : (p * p * p * t) * 7 = p * D := by dsimp [D, Ksub]; grind
      have e2 : (p * p * p * t) * t = J := rfl
      omega
    have h_JD_le : p * (J + D) ≤ (p + 1) * J := by
      have : p * (J + D) = p * J + p * D := Nat.mul_add p J D
      have : (p + 1) * J = p * J + J := Nat.succ_mul p J
      omega
    have h_p5_ratio : (p + 2) * (p + 1) * (p + 1) * (p + 1) * (p + 1) ≤ (p * p * p * p) * (p + 7) :=
      nat_p5_ratio_bound p hp
    by_cases hH_pos : harmonicF (F := F) T - harmonicF (p * p) ≤ 0
    · have hrF : (0 : F) < zCast (r : Int) := zCast_pos_of_pos (by omega)
      have hp7F : (0 : F) < zCast ((p + 7 : Nat) : Int) := zCast_pos_of_pos (by omega)
      have hnF : (0 : F) < zCast (n : Int) := zCast_pos_of_pos (show 0 < (n : Int) by omega)
      have hc1 : (0 : F) ≤ zCast (p : Int) / zCast ((p + 7 : Nat) : Int) := by
        have := div_pos_F hpF hp7F; grind
      have hc2 : (0 : F) ≤ zCast (n : Int) / zCast (r : Int) := by
        have := div_pos_F hnF hrF; grind
      have h_nonpos : (zCast (F := F) (p : Int) / zCast ((p + 7 : Nat) : Int)) *
          ((zCast (n : Int) / zCast (r : Int)) * (harmonicF (F := F) T - harmonicF (p * p))) ≤ 0 := by
        have h1 := mul_le_mul_of_nonneg_left_F hc2 hH_pos
        have h2 := mul_le_mul_of_nonneg_left_F hc1 h1
        have hz : (zCast (F := F) (p : Int) / zCast ((p + 7 : Nat) : Int)) *
                  ((zCast (n : Int) / zCast (r : Int)) * 0) = 0 := by grind
        rw [hz] at h2; exact h2
      have hs0 : (0 : F) ≤ zCast (s : Int) := zCast_nonneg_of_nonneg (by omega)
      exact le_trans_F h_nonpos hs0
    · have h_JDF := zCast_le_of_le (F := F) (Int.ofNat_le.mpr h_JD_le)
      rw [zCast_nat_mul p (J + D), zCast_nat_mul (p + 1) J] at h_JDF
      have h_JD_div : zCast (F := F) ((J + D : Nat) : Int) ≤
          (zCast ((p + 1 : Nat) : Int) / zCast (p : Int)) * zCast (J : Int) := by
        have h_comm : zCast (F := F) ((J + D : Nat) : Int) * zCast (p : Int) =
                      zCast (p : Int) * zCast ((J + D : Nat) : Int) := by grind
        have hd := le_div_of_mul_le_pos_F hpF (by rw [h_comm]; exact h_JDF)
        have h_div_assoc : (zCast (F := F) ((p + 1 : Nat) : Int) * zCast (J : Int)) / zCast (p : Int) =
                           (zCast ((p + 1 : Nat) : Int) / zCast (p : Int)) * zCast (J : Int) := by grind
        rw [h_div_assoc] at hd; exact hd
      have hp2F : (0 : F) < zCast ((p * p : Nat) : Int) := zCast_pos_of_pos (by
        have : 16 * 16 ≤ p * p := Nat.mul_le_mul hp hp; omega)
      have h_coef_0 : (0 : F) ≤ zCast ((p + 1 : Nat) : Int) / zCast ((p * p : Nat) : Int) := by
        have := div_pos_F hp1F hp2F; grind
      have hH_le_J : harmonicF (F := F) T - harmonicF (p * p) ≤
          ((zCast ((p + 1 : Nat) : Int) * zCast ((p + 1 : Nat) : Int)) /
           (zCast ((p * p : Nat) : Int) * zCast (p : Int))) * zCast (J : Int) := by
        have hm := mul_le_mul_of_nonneg_left_F h_coef_0 h_JD_div
        rw [field_div_mul_div_mul] at hm
        exact le_trans_F hb_harm hm
      let Qfac : F := zCast ((T * Q2T : Nat) : Int)
      have hQfac_pos : (0 : F) < Qfac := zCast_pos_of_pos (by
        have := Nat.mul_pos hT_ge1 hq2T_pos; omega)
      have h_nr_eq : zCast (F := F) (n : Int) / zCast (r : Int) =
          Qfac * zCast (((p + 2) * (p + 1) * (p + 1) : Nat) : Int) := by
        have hrF : (0 : F) < zCast (r : Int) := zCast_pos_of_pos (by omega)
        have h_n_nat : n = ((T * Q2T) * ((p + 2) * (p + 1) * (p + 1))) * r := by dsimp [n, Wn]; grind
        have h_n_fac : (zCast (n : Int) : F) =
            (Qfac * zCast (((p + 2) * (p + 1) * (p + 1) : Nat) : Int)) * zCast (r : Int) := by
          rw [h_n_nat, zCast_nat_mul, zCast_nat_mul]
        rw [h_n_fac]
        have hr_ne : (zCast (r : Int) : F) ≠ 0 := by grind
        exact (by clear hb_growth hb_harm h_uK_lo h_TuK_lo h_k0_bound hH_le_J; grind)
      have h_s_eq : (zCast (s : Int) : F) = (Qfac * zCast ((p * p : Nat) : Int)) * zCast (J : Int) := by
        have h_s_nat : s = ((T * Q2T) * (p * p)) * J := by dsimp [s, M0, K]; grind
        rw [h_s_nat, zCast_nat_mul, zCast_nat_mul]
      rw [h_nr_eq, h_s_eq]
      have hp7F : (0 : F) < zCast ((p + 7 : Nat) : Int) := zCast_pos_of_pos (by omega)
      have hp22F : (0 : F) < zCast (((p + 2) * (p + 1) * (p + 1) : Nat) : Int) := zCast_pos_of_pos (by
        have : 0 < (p + 2) * (p + 1) * (p + 1) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        omega)
      have hJF : (0 : F) < zCast (J : Int) := zCast_pos_of_pos (show 0 < (J : Int) by omega)
      have h_p5F := zCast_le_of_le (F := F) (Int.ofNat_le.mpr h_p5_ratio)
      have h_p5_lhs : ((p + 2) * (p + 1) * (p + 1) * (p + 1) * (p + 1) : Nat) =
                      ((p + 2) * (p + 1) * (p + 1)) * ((p + 1) * (p + 1)) := by grind
      have h_p5_rhs : ((p * p * p * p) * (p + 7) : Nat) = ((p * p) * (p * p)) * (p + 7) := by grind
      rw [h_p5_lhs, h_p5_rhs,
          zCast_nat_mul ((p + 2) * (p + 1) * (p + 1)) ((p + 1) * (p + 1)),
          zCast_nat_mul ((p * p) * (p * p)) (p + 7),
          zCast_nat_mul (p + 1) (p + 1),
          zCast_nat_mul (p * p) (p * p)] at h_p5F
      exact harmonic_final_algebra_F hpF hp7F hp2F hp22F hQfac_pos hJF hH_le_J h_p5F

/-- 未放大时的调和数形式下界。 -/
theorem unit_coeff_double_log_3d_balls_mainF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (p d : Nat) (hp : 16 ≤ p) :
    let q := p * (p + 1)
    ∃ (n T r s : Nat) (P2 : Fin n → F × F) (P3 : Fin n → F × F × F),
      (∀ i j, P2 i = P2 j → i = j) ∧ (∀ i j, P3 i = P3 j → i = j) ∧
      2 ≤ n ∧ 1 ≤ r ∧ r < n ∧ d ≤ T ∧ d ≤ r ∧
      q ^ (2 * T) ≤ n / r ∧ n / r ≤ q ^ (3 * T + 3) ∧
      (zCast (F := F) (p : Int) / zCast ((p + 7 : Nat) : Int)) *
        ((zCast (n : Int) / zCast (r : Int)) * (harmonicF (F := F) T - harmonicF (F := F) (p * p))) ≤ zCast (s : Int) ∧
      (¬ ∃ S : Fin n → Bool,
        ((rangeFrom 0 n).filter (fun i => if h : i < n then S ⟨i, h⟩ else false)).length ≤ s ∧
        (∀ E : ContinuousAxisEllipse2 F,
          r ≤ ((rangeFrom 0 n).filter (fun i => if h : i < n then decide (E.contains (P2 ⟨i, h⟩)) else false)).length →
          ∃ i : Fin n, S i = true ∧ E.contains (P2 i))) ∧
      (¬ ∃ S : Fin n → Bool,
        ((rangeFrom 0 n).filter (fun i => if h : i < n then S ⟨i, h⟩ else false)).length ≤ s ∧
        (∀ B : ContinuousBall3 F,
          r ≤ ((rangeFrom 0 n).filter (fun i => if h : i < n then decide (B.contains (P3 ⟨i, h⟩)) else false)).length →
          ∃ i : Fin n, S i = true ∧ B.contains (P3 i))) :=
  (double_log_with_multiplesF (F := F) p d hp).2

end EpsNets3D
