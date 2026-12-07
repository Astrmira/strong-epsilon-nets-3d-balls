/-
  第一篇独立论文完整形式化补强模块（二）：`EpsNets3D.GaussianAndSeparations`
  定理 32.4：在任意线性有序域 `F`（涵盖实数域 ℝ 与有理数域 ℚ）上的**无外部依赖参数全称几何分离层级定理**（0 sorry）：
    B_2(F)  ⊊_(n*=4)  E_[5/6, 6/5](F)  ⊆  E_axis(F)  ⊊_(n*=5)  B_3(F)  ⊊_(n*=5)  C(S³(F))  ⊊_(n*=6, |E|=25)  H_4(F)
  每一级均完整证明三件事（彻底消除外部依赖向量参数 `g`，全部由构造性高斯消元 `exists_nonzero_kernel_vec` 内部自动导出）：
  1. **全称不可实现性**：对 `F^d`（或 `S³(F)`）中**任意** `n*` 个点（含一切共线、共面、重合退化情形），较小集系绝不能实现目标子集族；
  2. **连续空间正面实现性**：存在显式 `n*` 点集，较大集系在 `F^d` 上 100% 精确切出目标子集族；
  3. **最小顶点数紧致性（`< n*` 不可分或可全打散）**：特别地，无条件证明对平面任意 3 点（含退化情形）恒有 `B_2(F)|_P = E_axis(F)|_P`！
-/
module

public import EpsNets3D.RealSpaceAndR3Universal

@[expose] public section

namespace EpsNets3D

/-! ### 0. 纯可计算有限下标与整数掩码核验引理（位于 `Classical.propDecidable` 之前，由内核 `decide` 零开销验证） -/

theorem fin3_elim {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ k : Fin 3, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨_ + 3, h⟩ => absurd h (by omega)

theorem fin6_elim {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ k : Fin 6, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5
  | ⟨_ + 6, h⟩ => absurd h (by omega)

def tuple4 {α : Type} (a0 a1 a2 a3 : α) (i : Fin 4) : α :=
  match i.1 with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3

@[simp] theorem tuple4_0 {α : Type} (a0 a1 a2 a3 : α) : tuple4 a0 a1 a2 a3 0 = a0 := rfl
@[simp] theorem tuple4_1 {α : Type} (a0 a1 a2 a3 : α) : tuple4 a0 a1 a2 a3 1 = a1 := rfl
@[simp] theorem tuple4_2 {α : Type} (a0 a1 a2 a3 : α) : tuple4 a0 a1 a2 a3 2 = a2 := rfl
@[simp] theorem tuple4_3 {α : Type} (a0 a1 a2 a3 : α) : tuple4 a0 a1 a2 a3 3 = a3 := rfl

def tuple5 {α : Type} (a0 a1 a2 a3 a4 : α) (i : Fin 5) : α :=
  match i.1 with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4

@[simp] theorem tuple5_0 {α : Type} (a0 a1 a2 a3 a4 : α) : tuple5 a0 a1 a2 a3 a4 0 = a0 := rfl
@[simp] theorem tuple5_1 {α : Type} (a0 a1 a2 a3 a4 : α) : tuple5 a0 a1 a2 a3 a4 1 = a1 := rfl
@[simp] theorem tuple5_2 {α : Type} (a0 a1 a2 a3 a4 : α) : tuple5 a0 a1 a2 a3 a4 2 = a2 := rfl
@[simp] theorem tuple5_3 {α : Type} (a0 a1 a2 a3 a4 : α) : tuple5 a0 a1 a2 a3 a4 3 = a3 := rfl
@[simp] theorem tuple5_4 {α : Type} (a0 a1 a2 a3 a4 : α) : tuple5 a0 a1 a2 a3 a4 4 = a4 := rfl

def tuple6 {α : Type} (a0 a1 a2 a3 a4 a5 : α) (i : Fin 6) : α :=
  match i.1 with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5

@[simp] theorem tuple6_0 {α : Type} (a0 a1 a2 a3 a4 a5 : α) : tuple6 a0 a1 a2 a3 a4 a5 0 = a0 := rfl
@[simp] theorem tuple6_1 {α : Type} (a0 a1 a2 a3 a4 a5 : α) : tuple6 a0 a1 a2 a3 a4 a5 1 = a1 := rfl
@[simp] theorem tuple6_2 {α : Type} (a0 a1 a2 a3 a4 a5 : α) : tuple6 a0 a1 a2 a3 a4 a5 2 = a2 := rfl
@[simp] theorem tuple6_3 {α : Type} (a0 a1 a2 a3 a4 a5 : α) : tuple6 a0 a1 a2 a3 a4 a5 3 = a3 := rfl
@[simp] theorem tuple6_4 {α : Type} (a0 a1 a2 a3 a4 a5 : α) : tuple6 a0 a1 a2 a3 a4 a5 4 = a4 := rfl
@[simp] theorem tuple6_5 {α : Type} (a0 a1 a2 a3 a4 a5 : α) : tuple6 a0 a1 a2 a3 a4 a5 5 = a5 := rfl

/-- 按 4 位布尔掩码直接给出菱形 4 点 `[(1,0), (-1,0), (0,1), (0,-1)]` 上精确切出该子集的整数 `6/5`-胖椭圆参数 -/
def diamond4EllipseByMask : Nat → (Int × Int × Int × Int × Int × Int)
  | 0  => (1, 1, 10, 10, 1, 1)
  | 1  => (1, 1, 2, 0, 1, 2)
  | 2  => (1, 1, -2, 0, 1, 2)
  | 3  => (52900, 69696, 0, 0, 1, 64009)
  | 4  => (1, 1, 0, 2, 1, 2)
  | 5  => (1, 1, 1, 1, 2, 3)
  | 6  => (1, 1, -1, 1, 2, 3)
  | 7  => (1, 1, 0, 1, 2, 8)
  | 8  => (1, 1, 0, -2, 1, 2)
  | 9  => (1, 1, 1, -1, 2, 3)
  | 10 => (1, 1, -1, -1, 2, 3)
  | 11 => (1, 1, 0, -1, 2, 8)
  | 12 => (69696, 52900, 0, 0, 1, 64009)
  | 13 => (1, 1, 1, 0, 2, 8)
  | 14 => (1, 1, -1, 0, 2, 8)
  | _  => (1, 1, 0, 0, 1, 4)

def diamond4IntPt : Fin 4 → Int × Int := tuple4 (1, 0) (-1, 0) (0, 1) (0, -1)

theorem diamond4_mask_int_ok (b0 b1 b2 b3 : Bool) :
    let m : Nat := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)
    let e := diamond4EllipseByMask m
    let b := tuple4 b0 b1 b2 b3
    (0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2.2.1 ∧ 0 < e.2.2.2.2.2 ∧
     25 * e.1 ≤ 36 * e.2.1 ∧ 25 * e.2.1 ≤ 36 * e.1) ∧
    (∀ i : Fin 4,
      decide (e.1 * (e.2.2.2.2.1 * (diamond4IntPt i).1 - e.2.2.1) * (e.2.2.2.2.1 * (diamond4IntPt i).1 - e.2.2.1) +
              e.2.1 * (e.2.2.2.2.1 * (diamond4IntPt i).2 - e.2.2.2.1) * (e.2.2.2.2.1 * (diamond4IntPt i).2 - e.2.2.2.1) <
              e.2.2.2.2.2) = b i) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

def countTrue5 (S : Fin 5 → Bool) : Nat :=
  (if S 0 then 1 else 0) + (if S 1 then 1 else 0) + (if S 2 then 1 else 0) +
  (if S 3 then 1 else 0) + (if S 4 then 1 else 0)

theorem countTrue5_skip1_le3 (i_out : Fin 5) (a : Fin 4) :
    countTrue5 (fun j => decide (j = skipFin i_out a)) ≤ 3 := by
  revert i_out; apply fin5_elim <;> (revert a; apply fin4_elim <;> decide)

theorem countTrue5_skip2_le3 (i_out : Fin 5) (a b : Fin 4) :
    countTrue5 (fun j => decide (j = skipFin i_out a ∨ j = skipFin i_out b)) ≤ 3 := by
  revert i_out; apply fin5_elim <;> (revert a; apply fin4_elim <;> (revert b; apply fin4_elim <;> decide))

theorem countTrue5_skip3_le3 (i_out : Fin 5) (a b c : Fin 4) :
    countTrue5 (fun j => decide (j = skipFin i_out a ∨ j = skipFin i_out b ∨ j = skipFin i_out c)) ≤ 3 := by
  revert i_out; apply fin5_elim <;>
    (revert a; apply fin4_elim <;> (revert b; apply fin4_elim <;> (revert c; apply fin4_elim <;> decide)))

theorem exists_skipFin5_preimage (i_out i : Fin 5) (hi : i ≠ i_out) : ∃ k : Fin 4, skipFin i_out k = i := by
  revert hi i i_out
  apply fin5_elim <;> apply fin5_elim <;>
    (intro hi; first | exact False.elim (hi rfl)
                     | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩)

theorem countTrue5_eq4_ex_out (S : Fin 5 → Bool) (hc4 : countTrue5 S = 4) :
    ∃ i_out : Fin 5, ∀ i : Fin 5, S i = decide (i ≠ i_out) := by
  dsimp [countTrue5] at hc4
  cases h0 : S 0 <;> cases h1 : S 1 <;> cases h2 : S 2 <;> cases h3 : S 3 <;> cases h4 : S 4
  all_goals (simp [h0, h1, h2, h3, h4] at hc4)
  · refine ⟨0, ?_⟩; apply fin5_elim <;> (simp [h0, h1, h2, h3, h4]; try decide)
  · refine ⟨1, ?_⟩; apply fin5_elim <;> (simp [h0, h1, h2, h3, h4]; try decide)
  · refine ⟨2, ?_⟩; apply fin5_elim <;> (simp [h0, h1, h2, h3, h4]; try decide)
  · refine ⟨3, ?_⟩; apply fin5_elim <;> (simp [h0, h1, h2, h3, h4]; try decide)
  · refine ⟨4, ?_⟩; apply fin5_elim <;> (simp [h0, h1, h2, h3, h4]; try decide)

def tetCenter5Pt : Fin 5 → IntPt3 :=
  tuple5 (0, 0, 0) (2, 2, 2) (2, -2, -2) (-2, 2, -2) (-2, -2, 2)

def tetCenter5BallByMask : Nat → ScaledBall3
  | 0  => (1, 100, 0, 0, 1)
  | 1  => (1, 0, 0, 0, 1)
  | 2  => (1, 3, 3, 3, 4)
  | 3  => (1, 1, 1, 1, 4)
  | 4  => (1, 3, -3, -3, 4)
  | 5  => (1, 1, -1, -1, 4)
  | 6  => (1, 5, 0, 0, 18)
  | 7  => (1, 2, 0, 0, 13)
  | 8  => (1, -3, 3, -3, 4)
  | 9  => (1, -1, 1, -1, 4)
  | 10 => (1, 0, 5, 0, 18)
  | 11 => (1, 0, 2, 0, 13)
  | 12 => (1, 0, 0, -5, 18)
  | 13 => (1, 0, 0, -2, 13)
  | 14 => (1, 4, 4, -4, 46)
  | 15 => (1, 1, 1, -1, 16)
  | 16 => (1, -3, -3, 3, 4)
  | 17 => (1, -1, -1, 1, 4)
  | 18 => (1, 0, 0, 5, 18)
  | 19 => (1, 0, 0, 2, 13)
  | 20 => (1, 0, -5, 0, 18)
  | 21 => (1, 0, -2, 0, 13)
  | 22 => (1, 4, -4, 4, 46)
  | 23 => (1, 1, -1, 1, 16)
  | 24 => (1, -5, 0, 0, 18)
  | 25 => (1, -2, 0, 0, 13)
  | 26 => (1, -4, 4, 4, 46)
  | 27 => (1, -1, 1, 1, 16)
  | 28 => (1, -4, -4, -4, 46)
  | 29 => (1, -1, -1, -1, 16)
  | _  => (1, 0, 0, 0, 20)

theorem tetCenter5_mask_int_ok (b0 b1 b2 b3 b4 : Bool)
    (h_cnt : (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
             (if b3 then 1 else 0) + (if b4 then 1 else 0) ≤ 3) :
    let m : Nat := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
                   (if b3 then 8 else 0) + (if b4 then 16 else 0)
    let b := tetCenter5BallByMask m
    let sb := tuple5 b0 b1 b2 b3 b4
    (0 < b.1 ∧ 0 < b.2.2.2.2) ∧
    (∀ i : Fin 5, scaledBallContainsPt b (tetCenter5Pt i) = sb i) := by
  revert h_cnt
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

def countTrue6 (S : Fin 6 → Bool) : Nat :=
  (if S 0 then 1 else 0) + (if S 1 then 1 else 0) + (if S 2 then 1 else 0) +
  (if S 3 then 1 else 0) + (if S 4 then 1 else 0) + (if S 5 then 1 else 0)

/-- 固定 6 点上的极小 25 边分离集族 `E_25`：全部 15 个双元集 + 全部 10 个不含点 `5` 的三元集！ -/
def isEdge25 (S : Fin 6 → Bool) : Prop :=
  countTrue6 S = 2 ∨ (countTrue6 S = 3 ∧ S 5 = false)

/-- 内核认证：`isEdge25` 在 `2^6 = 64` 个子集中不多不少恰好包含 `25` 条超边！ -/
theorem edge25_card_exact_25 :
    ((List.range 64).filter (fun m =>
      let S : Fin 6 → Bool := fun i => ((m >>> i.1) &&& 1) == 1
      decide (countTrue6 S = 2 ∨ (countTrue6 S = 3 ∧ S 5 = false)))).length = 25 := by
  decide

theorem exists_third_fin6 (a b : Fin 6) (hab : a ≠ b) : ∃ c : Fin 6, c ≠ a ∧ c ≠ b := by
  revert hab b a
  apply fin6_elim <;> apply fin6_elim <;>
    (intro hab; first | exact False.elim (hab rfl)
                      | exact ⟨0, by decide, by decide⟩
                      | exact ⟨1, by decide, by decide⟩
                      | exact ⟨2, by decide, by decide⟩)

theorem pair_isEdge25 (a b c : Fin 6) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    isEdge25 (fun i => decide (i = a ∨ i = c)) := by
  left
  dsimp [countTrue6]
  revert hcb hca hab c b a
  apply fin6_elim <;> apply fin6_elim <;> apply fin6_elim <;>
    (intro hab hca hcb; first | exact False.elim (hab rfl) | exact False.elim (hca rfl) | exact False.elim (hcb rfl) | decide)

theorem countTrue6_ge1_of_true (S : Fin 6 → Bool) (i_p : Fin 6) (hSp : S i_p = true) :
    1 ≤ countTrue6 S := by
  dsimp [countTrue6]
  revert hSp i_p
  apply fin6_elim <;> (intro hSp; simp [hSp]; try omega)

theorem countTrue6_eq1_unique (S : Fin 6 → Bool) (i_p j : Fin 6)
    (h_eq1 : countTrue6 S = 1) (hSp : S i_p = true) (hSj : S j = true) : j = i_p := by
  dsimp [countTrue6] at h_eq1
  revert hSj hSp j i_p
  apply fin6_elim <;> apply fin6_elim <;>
    (intro hSp hSj; first | rfl | (rw [hSp, hSj] at h_eq1; simp at h_eq1; try omega))

theorem fin6_sum_split_skipFin {F : Type} [Lean.Grind.Field F] (i_p : Fin 6) (f : Fin 6 → F) :
    f i_p + (f (skipFin i_p 0) + f (skipFin i_p 1) + f (skipFin i_p 2) + f (skipFin i_p 3) + f (skipFin i_p 4)) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  revert i_p
  apply fin6_elim <;> (simp [skipFin]; grind)

/-! ### 1. 通用连续几何集系定义与低维消去/符号正交矛盾辅助引理 -/

attribute [local instance] Classical.propDecidable

noncomputable def max2F {F : Type} [LE F] (a b : F) : F :=
  if a ≤ b then b else a

theorem div_mul_cancel_pos_F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (a b : F) (hb : (0 : F) < b) : (a / b) * b = a := by
  grind

theorem mul_eq_zero_of_ne_zero_F {F : Type} [Lean.Grind.Field F] {s x : F} (hs : s ≠ 0) (h : s * x = 0) : x = 0 := by
  grind

theorem neg_one_mul_F {F : Type} [Lean.Grind.Field F] (x : F) : (-1 : F) * x = -x := by
  grind

theorem one_mul_F_helper {F : Type} [Lean.Grind.Field F] (x : F) : (1 : F) * x = x := by
  grind

theorem neg_nonneg_of_nonpos_F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {x : F} (h : x ≤ 0) : (0 : F) ≤ -x := by
  grind

theorem cone6_eq_of_split_F {F : Type} [Lean.Grind.Field F]
    {sgn a0 a1 a2 a3 a4 a5 p r0 r1 r2 r3 r4 : F}
    (h_zero : a0 + a1 + a2 + a3 + a4 + a5 = 0)
    (h_split : p + (r0 + r1 + r2 + r3 + r4) = sgn * a0 + sgn * a1 + sgn * a2 + sgn * a3 + sgn * a4 + sgn * a5) :
    p = (-r0) + (-r1) + (-r2) + (-r3) + (-r4) := by
  grind

theorem cone6_weq_of_split_F {F : Type} [Lean.Grind.Field F]
    {sgn v0 v1 v2 v3 v4 v5 q0 q1 q2 q3 q4 q5 vp vr0 vr1 vr2 vr3 vr4 qp qr0 qr1 qr2 qr3 qr4 : F}
    (h_zero : v0 * q0 + v1 * q1 + v2 * q2 + v3 * q3 + v4 * q4 + v5 * q5 = 0)
    (h_split : vp * qp + (vr0 * qr0 + vr1 * qr1 + vr2 * qr2 + vr3 * qr3 + vr4 * qr4) =
               (sgn * v0) * q0 + (sgn * v1) * q1 + (sgn * v2) * q2 + (sgn * v3) * q3 + (sgn * v4) * q4 + (sgn * v5) * q5) :
    vp * qp = (-vr0) * qr0 + (-vr1) * qr1 + (-vr2) * qr2 + (-vr3) * qr3 + (-vr4) * qr4 := by
  grind

theorem nonpos5_sum0_eq0_F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {a0 a1 a2 a3 a4 : F}
    (h0 : a0 ≤ 0) (h1 : a1 ≤ 0) (h2 : a2 ≤ 0) (h3 : a3 ≤ 0) (h4 : a4 ≤ 0)
    (hsum : a0 + a1 + a2 + a3 + a4 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 := by
  exact ⟨by grind, by grind, by grind, by grind, by grind⟩

theorem nonpos6_sum0_eq0_F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {a0 a1 a2 a3 a4 a5 : F}
    (h0 : a0 ≤ 0) (h1 : a1 ≤ 0) (h2 : a2 ≤ 0) (h3 : a3 ≤ 0) (h4 : a4 ≤ 0) (h5 : a5 ≤ 0)
    (hsum : a0 + a1 + a2 + a3 + a4 + a5 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 := by
  exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem nonneg6_sum0_all_le0_F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {t0 t1 t2 t3 t4 t5 : F}
    (h0 : (0 : F) ≤ t0) (h1 : (0 : F) ≤ t1) (h2 : (0 : F) ≤ t2)
    (h3 : (0 : F) ≤ t3) (h4 : (0 : F) ≤ t4) (h5 : (0 : F) ≤ t5)
    (hsum : t0 + t1 + t2 + t3 + t4 + t5 = 0) :
    ¬ ((0 : F) < t0) ∧ ¬ ((0 : F) < t1) ∧ ¬ ((0 : F) < t2) ∧
    ¬ ((0 : F) < t3) ∧ ¬ ((0 : F) < t4) ∧ ¬ ((0 : F) < t5) := by
  exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem le_max2F_left {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (a b : F) : a ≤ max2F a b := by
  unfold max2F; split <;> grind

theorem le_max2F_right {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (a b : F) : b ≤ max2F a b := by
  unfold max2F; split <;> grind

/-- 二维非零向量范数平方严格为正 -/
theorem normSq2_pos_of_ne {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {p q : F × F} (hne : p ≠ q) :
    (0 : F) < (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2) := by
  have s1 := sq_nonneg_F (p.1 - q.1)
  have s2 := sq_nonneg_F (p.2 - q.2)
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun he => hne (Prod.ext h1 he)
    by_cases hp : (0 : F) < p.2 - q.2
    · have := mul_pos_F hp hp; grind
    · have := mul_pos_F (show (0 : F) < -(p.2 - q.2) by grind) (show (0 : F) < -(p.2 - q.2) by grind); grind
  · by_cases hp : (0 : F) < p.1 - q.1
    · have := mul_pos_F hp hp; grind
    · have := mul_pos_F (show (0 : F) < -(p.1 - q.1) by grind) (show (0 : F) < -(p.1 - q.1) by grind); grind

/-- 单项严格同号乘积引理：若 `g > 0 → L > 0` 且 `g ≤ 0 → L < 0`，则恒有 `0 ≤ g * L`，且当 `g ≠ 0` 时 `0 < g * L`！ -/
theorem signed_term_nonneg_and_pos {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (g L : F) (h_pos : (0 : F) < g → (0 : F) < L) (h_nonpos : g ≤ (0 : F) → L < (0 : F)) :
    (0 : F) ≤ g * L ∧ (g ≠ 0 → (0 : F) < g * L) := by
  by_cases hg : (0 : F) < g
  · have hL := h_pos hg
    have hp := mul_pos_F hg hL
    exact ⟨by grind, fun _ => hp⟩
  · by_cases hg0 : g = 0
    · subst hg0; exact ⟨by grind, fun h => False.elim (h rfl)⟩
    · have hg_le : g ≤ 0 := by grind
      have hL := h_nonpos hg_le
      have hp := mul_pos_F (show (0 : F) < -g by grind) (show (0 : F) < -L by grind)
      exact ⟨by grind, fun _ => by grind⟩

/-- 平面连续开圆盘 `B_2(F)` -/
structure ContinuousDisk2 (F : Type) [Lean.Grind.Field F] [LT F] where
  cx : F
  cy : F
  rSq : F
  rSq_pos : (0 : F) < rSq

def ContinuousDisk2.contains {F : Type} [Lean.Grind.Field F] [LT F]
    (D : ContinuousDisk2 F) (p : F × F) : Prop :=
  (p.1 - D.cx) * (p.1 - D.cx) + (p.2 - D.cy) * (p.2 - D.cy) < D.rSq

/-- 平面连续轴平行开椭圆 `E_axis(F)`：`al * (x - cx)² + bt * (y - cy)² < rSq`（`al > 0, bt > 0, rSq > 0`） -/
structure ContinuousAxisEllipse2 (F : Type) [Lean.Grind.Field F] [LT F] where
  al : F
  bt : F
  cx : F
  cy : F
  rSq : F
  al_pos : (0 : F) < al
  bt_pos : (0 : F) < bt
  rSq_pos : (0 : F) < rSq

def ContinuousAxisEllipse2.contains {F : Type} [Lean.Grind.Field F] [LT F]
    (E : ContinuousAxisEllipse2 F) (p : F × F) : Prop :=
  E.al * ((p.1 - E.cx) * (p.1 - E.cx)) + E.bt * ((p.2 - E.cy) * (p.2 - E.cy)) < E.rSq

/-- `6/5`-胖轴平行椭圆判据：长短半轴比 `∈ [5/6, 6/5]` 等价于系数比 `al / bt ∈ [25/36, 36/25]` -/
def ContinuousAxisEllipse2.isSixFifthsFat {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    (E : ContinuousAxisEllipse2 F) : Prop :=
  25 * E.al ≤ 36 * E.bt ∧ 25 * E.bt ≤ 36 * E.al

/-- 任何开圆盘自然是 `6/5`-胖（实际上 `1`-胖）轴平行开椭圆 -/
def ContinuousDisk2.toFatEllipse {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (D : ContinuousDisk2 F) : ContinuousAxisEllipse2 F :=
  { al := 1, bt := 1, cx := D.cx, cy := D.cy, rSq := D.rSq
    al_pos := Lean.Grind.OrderedRing.zero_lt_one
    bt_pos := Lean.Grind.OrderedRing.zero_lt_one
    rSq_pos := D.rSq_pos }

theorem ContinuousDisk2.toFatEllipse_iff {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (D : ContinuousDisk2 F) (p : F × F) :
    D.toFatEllipse.contains p ↔ D.contains p := by
  unfold ContinuousDisk2.toFatEllipse ContinuousAxisEllipse2.contains ContinuousDisk2.contains
  dsimp only
  constructor <;> (intro h; grind)

/-- 四维空间开半空间 / 单位三维球面 `S³(F)` 上的开球冠 -/
structure SphericalCap4 (F : Type) [Lean.Grind.Field F] [LT F] where
  ax : F
  ay : F
  az : F
  aw : F
  thresh : F

def SphericalCap4.contains {F : Type} [Lean.Grind.Field F] [LT F]
    (C : SphericalCap4 F) (q : F × F × F × F) : Prop :=
  C.thresh < C.ax * q.1 + C.ay * q.2.1 + C.az * q.2.2.1 + C.aw * q.2.2.2

def onUnitSphere4 {F : Type} [Lean.Grind.Field F] (q : F × F × F × F) : Prop :=
  q.1 * q.1 + q.2.1 * q.2.1 + q.2.2.1 * q.2.2.1 + q.2.2.2 * q.2.2.2 = 1

/-! ### 2. 第一级严格分离（`n* = 4`）：`B_2(F) ⊊_(n*=4) E_[5/6, 6/5](F)` 及 `n ≤ 3` 强恒等最小性 -/

def diskPotDiff {F : Type} [Lean.Grind.Field F] [LT F]
    (DP DM : ContinuousDisk2 F) (p : F × F) : F :=
  (DP.rSq - ((p.1 - DP.cx) * (p.1 - DP.cx) + (p.2 - DP.cy) * (p.2 - DP.cy))) -
  (DM.rSq - ((p.1 - DM.cx) * (p.1 - DM.cx) + (p.2 - DM.cy) * (p.2 - DM.cy)))

theorem diskPotDiff_ortho4 {F : Type} [Lean.Grind.Field F] [LT F]
    (DP DM : ContinuousDisk2 F) (p0 p1 p2 p3 : F × F) (v0 v1 v2 v3 : F)
    (h1 : v0 + v1 + v2 + v3 = 0)
    (hx : v0 * p0.1 + v1 * p1.1 + v2 * p2.1 + v3 * p3.1 = 0)
    (hy : v0 * p0.2 + v1 * p1.2 + v2 * p2.2 + v3 * p3.2 = 0) :
    v0 * diskPotDiff DP DM p0 + v1 * diskPotDiff DP DM p1 +
    v2 * diskPotDiff DP DM p2 + v3 * diskPotDiff DP DM p3 = 0 := by
  unfold diskPotDiff; grind

/-- **定理 32.4(1a) 无参数全称不可实现侧**：`F²` 中**任意** 4 点（含退化情形）均不可能被开圆盘族全打散！ -/
theorem universal_no_4pts_shattered_by_disksF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (P : Fin 4 → F × F) :
    ¬ (∀ S : Fin 4 → Bool, ∃ D : ContinuousDisk2 F, ∀ i : Fin 4, D.contains (P i) ↔ S i = true) := by
  intro h_shatter
  let A34 : Fin 3 → Fin 4 → F := fun r j =>
    match r.1 with
    | 0 => 1
    | 1 => (P j).1
    | _ => (P j).2
  obtain ⟨v, ⟨j0, hj0⟩, hv_ker⟩ := exists_nonzero_kernel_vec (F := F) 3 4 (by omega) A34
  have hv1 : v 0 + v 1 + v 2 + v 3 = 0 := by have h := hv_ker ⟨0, by omega⟩; simp only [finSum, A34] at h; grind
  have hvx : v 0 * (P 0).1 + v 1 * (P 1).1 + v 2 * (P 2).1 + v 3 * (P 3).1 = 0 := by
    have h := hv_ker ⟨1, by omega⟩; simp only [finSum, A34] at h; grind
  have hvy : v 0 * (P 0).2 + v 1 * (P 1).2 + v 2 * (P 2).2 + v 3 * (P 3).2 = 0 := by
    have h := hv_ker ⟨2, by omega⟩; simp only [finSum, A34] at h; grind
  obtain ⟨DP, hDP⟩ := h_shatter (fun i => decide ((0 : F) < v i))
  obtain ⟨DM, hDM⟩ := h_shatter (fun i => decide (v i ≤ (0 : F)))
  have h_sum0 := diskPotDiff_ortho4 DP DM (P 0) (P 1) (P 2) (P 3) (v 0) (v 1) (v 2) (v 3) hv1 hvx hvy
  have h_sign : ∀ i : Fin 4,
      (0 : F) ≤ v i * diskPotDiff DP DM (P i) ∧ (v i ≠ 0 → (0 : F) < v i * diskPotDiff DP DM (P i)) := by
    intro i
    apply signed_term_nonneg_and_pos
    · intro hpos
      have h_in : DP.contains (P i) := (hDP i).mpr (decide_eq_true hpos)
      have h_out : ¬ DM.contains (P i) := by
        intro hm; have hle : v i ≤ 0 := of_decide_eq_true ((hDM i).mp hm); grind
      unfold diskPotDiff ContinuousDisk2.contains at *; grind
    · intro hle
      have h_in : DM.contains (P i) := (hDM i).mpr (decide_eq_true hle)
      have h_out : ¬ DP.contains (P i) := by
        intro hp; have hgt : (0 : F) < v i := of_decide_eq_true ((hDP i).mp hp); grind
      unfold diskPotDiff ContinuousDisk2.contains at *; grind
  have t0 := (h_sign 0).1; have t1 := (h_sign 1).1; have t2 := (h_sign 2).1; have t3 := (h_sign 3).1
  have t_pos : (0 : F) < v j0 * diskPotDiff DP DM (P j0) := (h_sign j0).2 hj0
  clear h_shatter hv_ker hDP hDM h_sign
  revert t_pos hj0 j0
  apply fin4_elim <;> (intro hj0 t_pos; grind)

/-- **定理 32.4(1b) 连续空间正面实现侧**：`F²` 中菱形 4 点被 `6/5`-胖连续轴平行开椭圆 `16/16` 全打散！ -/
theorem exists_4pts_shattered_by_6_5_fat_ellipsesF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] :
    ∃ P : Fin 4 → F × F,
      ∀ S : Fin 4 → Bool,
        ∃ E : ContinuousAxisEllipse2 F,
          E.isSixFifthsFat ∧ (∀ i : Fin 4, E.contains (P i) ↔ S i = true) := by
  let P : Fin 4 → F × F := fun i => (zCast (diamond4IntPt i).1, zCast (diamond4IntPt i).2)
  refine ⟨P, fun S => ?_⟩
  let m : Nat :=
    (if S 0 then 1 else 0) + (if S 1 then 2 else 0) + (if S 2 then 4 else 0) + (if S 3 then 8 else 0)
  let e := diamond4EllipseByMask m
  obtain ⟨⟨hal, hbt, hden, hrsq, hfat1, hfat2⟩, h_pts_b⟩ := diamond4_mask_int_ok (S 0) (S 1) (S 2) (S 3)
  have h_pts : ∀ i : Fin 4,
      decide (e.1 * (e.2.2.2.2.1 * (diamond4IntPt i).1 - e.2.2.1) * (e.2.2.2.2.1 * (diamond4IntPt i).1 - e.2.2.1) +
              e.2.1 * (e.2.2.2.2.1 * (diamond4IntPt i).2 - e.2.2.2.1) * (e.2.2.2.2.1 * (diamond4IntPt i).2 - e.2.2.2.1) <
              e.2.2.2.2.2) = S i := by
    apply fin4_elim
    · exact h_pts_b 0
    · exact h_pts_b 1
    · exact h_pts_b 2
    · exact h_pts_b 3
  let denF : F := zCast e.2.2.2.2.1
  have hdenF : (0 : F) < denF := zCast_pos_of_pos (F := F) hden
  have hden2 : (0 : F) < denF * denF := mul_pos_F hdenF hdenF
  let E : ContinuousAxisEllipse2 F :=
    { al := zCast e.1
      bt := zCast e.2.1
      cx := zCast e.2.2.1 / denF
      cy := zCast e.2.2.2.1 / denF
      rSq := zCast e.2.2.2.2.2 / (denF * denF)
      al_pos := zCast_pos_of_pos (F := F) hal
      bt_pos := zCast_pos_of_pos (F := F) hbt
      rSq_pos := div_pos_F (zCast_pos_of_pos (F := F) hrsq) hden2 }
  refine ⟨E, ?_, ?_⟩
  · unfold ContinuousAxisEllipse2.isSixFifthsFat
    dsimp only [E]
    have f1 := zCast_le_of_le (F := F) hfat1
    have f2 := zCast_le_of_le (F := F) hfat2
    unfold zCast at f1 f2 ⊢
    exact ⟨by grind, by grind⟩
  · intro i
    have hi := h_pts i
    unfold ContinuousAxisEllipse2.contains
    dsimp only [E, P, denF] at hdenF hden2 ⊢
    let px := (diamond4IntPt i).1
    let py := (diamond4IntPt i).2
    let lhsInt : Int :=
      e.1 * (e.2.2.2.2.1 * px - e.2.2.1) * (e.2.2.2.2.1 * px - e.2.2.1) +
      e.2.1 * (e.2.2.2.2.1 * py - e.2.2.2.1) * (e.2.2.2.2.1 * py - e.2.2.2.1)
    have h_lhs :
        (zCast e.1 * ((zCast px - zCast e.2.2.1 / zCast e.2.2.2.2.1) * (zCast px - zCast e.2.2.1 / zCast e.2.2.2.2.1)) +
         zCast e.2.1 * ((zCast py - zCast e.2.2.2.1 / zCast e.2.2.2.2.1) * (zCast py - zCast e.2.2.2.1 / zCast e.2.2.2.2.1))) *
        (zCast e.2.2.2.2.1 * zCast e.2.2.2.2.1) = (zCast lhsInt : F) := by
      dsimp only [lhsInt, px, py]; unfold zCast at hdenF ⊢; grind
    have h_rhs :
        (zCast e.2.2.2.2.2 / (zCast e.2.2.2.2.1 * zCast e.2.2.2.2.1)) *
        (zCast e.2.2.2.2.1 * zCast e.2.2.2.2.1) = (zCast e.2.2.2.2.2 : F) := by
      unfold zCast at hden2 ⊢; grind
    constructor
    · intro h_in
      have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h_in hden2
      rw [h_lhs, h_rhs] at hm
      have h_lt_int : lhsInt < e.2.2.2.2.2 := Classical.byContradiction fun hge => by
        have := zCast_le_of_le (F := F) (a := e.2.2.2.2.2) (b := lhsInt) (by omega)
        grind
      rw [← hi]; exact decide_eq_true h_lt_int
    · intro hS
      rw [← hi, decide_eq_true_eq] at hS
      have h_ltF : (zCast lhsInt : F) < zCast e.2.2.2.2.2 := zCast_lt_of_lt (F := F) hS
      rw [← h_lhs, ← h_rhs] at h_ltF
      exact lt_of_mul_lt_mul_right_pos_F hden2 h_ltF

/-- 轴平行开椭圆的严格凸性：若 `p, q ∈ E` 且 `l1, l2 ≥ 0, l1 + l2 = 1`，则凸组合 `l1*p + l2*q ∈ E`！ -/
theorem ContinuousAxisEllipse2.convex_two {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (E : ContinuousAxisEllipse2 F) (p q : F × F) (l1 l2 : F)
    (hl1 : (0 : F) ≤ l1) (hl2 : (0 : F) ≤ l2) (h12 : l1 + l2 = 1)
    (hp : E.contains p) (hq : E.contains q) :
    E.contains (l1 * p.1 + l2 * q.1, l1 * p.2 + l2 * q.2) := by
  unfold ContinuousAxisEllipse2.contains at *
  have hal := E.al_pos; have hbt := E.bt_pos
  have h_diff_x :
      l1 * ((p.1 - E.cx) * (p.1 - E.cx)) + l2 * ((q.1 - E.cx) * (q.1 - E.cx)) -
      (l1 * p.1 + l2 * q.1 - E.cx) * (l1 * p.1 + l2 * q.1 - E.cx) =
      l1 * l2 * ((p.1 - q.1) * (p.1 - q.1)) := by grind
  have h_diff_y :
      l1 * ((p.2 - E.cy) * (p.2 - E.cy)) + l2 * ((q.2 - E.cy) * (q.2 - E.cy)) -
      (l1 * p.2 + l2 * q.2 - E.cy) * (l1 * p.2 + l2 * q.2 - E.cy) =
      l1 * l2 * ((p.2 - q.2) * (p.2 - q.2)) := by grind
  have hx_ge := mul_nonneg_F (show (0 : F) ≤ E.al by grind)
    (mul_nonneg_F (mul_nonneg_F hl1 hl2) (sq_nonneg_F (p.1 - q.1)))
  have hy_ge := mul_nonneg_F (show (0 : F) ≤ E.bt by grind)
    (mul_nonneg_F (mul_nonneg_F hl1 hl2) (sq_nonneg_F (p.2 - q.2)))
  have hAx : E.al * ((l1 * p.1 + l2 * q.1 - E.cx) * (l1 * p.1 + l2 * q.1 - E.cx)) +
             E.al * ((l1 * l2) * ((p.1 - q.1) * (p.1 - q.1))) =
             l1 * (E.al * ((p.1 - E.cx) * (p.1 - E.cx))) + l2 * (E.al * ((q.1 - E.cx) * (q.1 - E.cx))) := by grind
  have hBy : E.bt * ((l1 * p.2 + l2 * q.2 - E.cy) * (l1 * p.2 + l2 * q.2 - E.cy)) +
             E.bt * ((l1 * l2) * ((p.2 - q.2) * (p.2 - q.2))) =
             l1 * (E.bt * ((p.2 - E.cy) * (p.2 - E.cy))) + l2 * (E.bt * ((q.2 - E.cy) * (q.2 - E.cy))) := by grind
  have h_rSq : l1 * E.rSq + l2 * E.rSq = E.rSq := by grind
  by_cases c1 : (0 : F) < l1
  · have p1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hp c1
    by_cases c2 : (0 : F) < l2
    · have p2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hq c2
      grind
    · have : l2 = 0 := by grind
      subst this; grind
  · have : l1 = 0 := by grind
    subst this; grind

/-- 轴平行开椭圆的三点凸组合保持性 -/
theorem ContinuousAxisEllipse2.convex_three {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (E : ContinuousAxisEllipse2 F) (p0 p1 p2 : F × F) (l0 l1 l2 : F)
    (hl0 : (0 : F) < l0) (hl1 : (0 : F) < l1) (hl2 : (0 : F) < l2) (hsum : l0 + l1 + l2 = 1)
    (hp0 : E.contains p0) (hp1 : E.contains p1) (hp2 : E.contains p2) :
    E.contains (l0 * p0.1 + l1 * p1.1 + l2 * p2.1, l0 * p0.2 + l1 * p1.2 + l2 * p2.2) := by
  let s01 := l0 + l1
  have hs01 : (0 : F) < s01 := by dsimp [s01]; grind
  have pq01 : E.contains ((l0 / s01) * p0.1 + (l1 / s01) * p1.1, (l0 / s01) * p0.2 + (l1 / s01) * p1.2) := by
    apply E.convex_two p0 p1 (l0 / s01) (l1 / s01)
    · have := div_pos_F hl0 hs01; grind
    · have := div_pos_F hl1 hs01; grind
    · dsimp [s01] at hs01 ⊢; grind
    · exact hp0
    · exact hp1
  have h123 := E.convex_two
    ((l0 / s01) * p0.1 + (l1 / s01) * p1.1, (l0 / s01) * p0.2 + (l1 / s01) * p1.2) p2
    s01 l2 (by grind) (by grind) (by dsimp [s01]; grind) pq01 hp2
  have hx_eq : s01 * ((l0 / s01) * p0.1 + (l1 / s01) * p1.1) + l2 * p2.1 = l0 * p0.1 + l1 * p1.1 + l2 * p2.1 := by
    dsimp [s01] at hs01 ⊢; grind
  have hy_eq : s01 * ((l0 / s01) * p0.2 + (l1 / s01) * p1.2) + l2 * p2.2 = l0 * p0.2 + l1 * p1.2 + l2 * p2.2 := by
    dsimp [s01] at hs01 ⊢; grind
  rw [hx_eq, hy_eq] at h123
  exact h123

/-- 单点分离圆盘引理：若 `a ≠ b` 且 `a ≠ c`，必存在开圆盘包含 `a` 且排除 `b, c` -/
theorem disk_separates_1_from_2F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (a b c : F × F) (hab : a ≠ b) (hac : a ≠ c) :
    ∃ D : ContinuousDisk2 F, D.contains a ∧ ¬ D.contains b ∧ ¬ D.contains c := by
  have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  let db := (b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2)
  let dc := (c.1 - a.1) * (c.1 - a.1) + (c.2 - a.2) * (c.2 - a.2)
  have hdb : (0 : F) < db := normSq2_pos_of_ne hab.symm
  have hdc : (0 : F) < dc := normSq2_pos_of_ne hac.symm
  let rSq := (if db ≤ dc then db else dc) / 2
  have hr : (0 : F) < rSq := by
    dsimp [rSq]; split <;> exact div_pos_F (by grind) (by grind)
  refine ⟨{ cx := a.1, cy := a.2, rSq := rSq, rSq_pos := hr }, ?_, ?_, ?_⟩
  · unfold ContinuousDisk2.contains; dsimp; grind
  · unfold ContinuousDisk2.contains; dsimp [rSq, db, dc] at hdb hdc ⊢; split <;> grind
  · unfold ContinuousDisk2.contains; dsimp [rSq, db, dc] at hdb hdc ⊢; split <;> grind

/-- 双点分离圆盘引理：若开椭圆 `E` 包含 `a, b` 且排除 `c`，则必存在开圆盘包含 `a, b` 且排除 `c`！ -/
theorem disk_separates_2_from_1_of_ellipseF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (E : ContinuousAxisEllipse2 F) (a b c : F × F)
    (ha : E.contains a) (hb : E.contains b) (hc : ¬ E.contains c) :
    ∃ D : ContinuousDisk2 F, D.contains a ∧ D.contains b ∧ ¬ D.contains c := by
  have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  by_cases hab : a = b
  · subst hab
    have hac : a ≠ c := fun h => hc (h ▸ ha)
    obtain ⟨D, h1, h2, _⟩ := disk_separates_1_from_2F a c c hac hac
    exact ⟨D, h1, h1, h2⟩
  · let mx := (a.1 + b.1) / 2
    let my := (a.2 + b.2) / 2
    let ux := (b.1 - a.1) / 2
    let uy := (b.2 - a.2) / 2
    have hu_pos : (0 : F) < ux * ux + uy * uy := by
      have hba := normSq2_pos_of_ne (Ne.symm hab)
      have : ux * ux + uy * uy = ((b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2)) / 4 := by
        dsimp [ux, uy]; grind
      rw [this]; exact div_pos_F hba (by grind)
    let nx := -uy
    let ny := ux
    let vx := c.1 - mx
    let vy := c.2 - my
    let det := nx * vx + ny * vy
    by_cases hdet : det ≠ 0
    · -- 不共线：沿垂直平分线选圆心 c(t) = m + t * n，使 ‖c - center‖² - ‖a - center‖² = 1！
      let uSq := ux * ux + uy * uy
      let vSq := vx * vx + vy * vy
      let t := (vSq - uSq - 1) / (2 * det)
      let rSq := uSq + (t * t) * uSq + 1 / 2
      have hr : (0 : F) < rSq := by
        have ht2 := mul_nonneg_F (sq_nonneg_F t) (show (0 : F) ≤ uSq by dsimp [uSq]; grind)
        dsimp [rSq, uSq] at hu_pos ht2 ⊢; grind
      refine ⟨{ cx := mx + t * nx, cy := my + t * ny, rSq := rSq, rSq_pos := hr }, ?_, ?_, ?_⟩
      · unfold ContinuousDisk2.contains
        have h_eq : (a.1 - (mx + t * nx)) * (a.1 - (mx + t * nx)) + (a.2 - (my + t * ny)) * (a.2 - (my + t * ny)) =
            uSq + (t * t) * uSq := by dsimp [mx, my, ux, uy, nx, ny, uSq]; grind
        dsimp [rSq]; rw [h_eq]; grind
      · unfold ContinuousDisk2.contains
        have h_eq : (b.1 - (mx + t * nx)) * (b.1 - (mx + t * nx)) + (b.2 - (my + t * ny)) * (b.2 - (my + t * ny)) =
            uSq + (t * t) * uSq := by dsimp [mx, my, ux, uy, nx, ny, uSq]; grind
        dsimp [rSq]; rw [h_eq]; grind
      · unfold ContinuousDisk2.contains
        have h2det : 2 * det ≠ 0 := by grind
        have h_eq : (c.1 - (mx + t * nx)) * (c.1 - (mx + t * nx)) + (c.2 - (my + t * ny)) * (c.2 - (my + t * ny)) =
            uSq + (t * t) * uSq + 1 := by
          dsimp [mx, my, ux, uy, nx, ny, vx, vy, uSq, vSq, t, det] at h2det hdet ⊢; grind
        dsimp [rSq]; rw [h_eq]; grind
    · -- 共线（det = 0）：c - m = s * u，由椭圆凸性知必有 s² > 1，直接取中点圆盘即可！
      have hdet0 : nx * vx + ny * vy = 0 := Classical.byContradiction fun h => hdet h
      let uSq := ux * ux + uy * uy
      let s := (ux * vx + uy * vy) / uSq
      have hvx_eq : vx = s * ux := by dsimp [s, uSq, nx, ny] at hu_pos hdet0 ⊢; grind
      have hvy_eq : vy = s * uy := by clear hvx_eq; dsimp [s, uSq, nx, ny] at hu_pos hdet0 ⊢; grind
      have hs_gt1 : (1 : F) < s * s := Classical.byContradiction fun h_le1 => by
        have hs_lo : (-1 : F) ≤ s := Classical.byContradiction fun hlt => by
          have hp := mul_pos_F (show (0 : F) < -s - 1 by grind) (show (0 : F) < -s - 1 by grind)
          grind
        have hs_hi : s ≤ (1 : F) := Classical.byContradiction fun hgt => by
          have hp := mul_pos_F (show (0 : F) < s - 1 by grind) (show (0 : F) < s - 1 by grind)
          grind
        let l1 := (1 - s) / 2
        let l2 := (1 + s) / 2
        have hc_in := E.convex_two a b l1 l2 (by dsimp [l1]; grind) (by dsimp [l2]; grind) (by dsimp [l1, l2]; grind) ha hb
        have hcx : l1 * a.1 + l2 * b.1 = c.1 := by dsimp [l1, l2, mx, ux, vx] at hvx_eq ⊢; grind
        have hcy : l1 * a.2 + l2 * b.2 = c.2 := by dsimp [l1, l2, my, uy, vy] at hvy_eq ⊢; grind
        rw [hcx, hcy] at hc_in
        exact hc hc_in
      let vSq := vx * vx + vy * vy
      have hv_gt_u : uSq < vSq := by
        have h_eq : vSq = (s * s) * uSq := by dsimp [vSq, uSq]; rw [hvx_eq, hvy_eq]; grind
        rw [h_eq]
        have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hs_gt1 (show (0 : F) < uSq by dsimp [uSq]; exact hu_pos)
        grind
      let rSq := (uSq + vSq) / 2
      have hr : (0 : F) < rSq := by dsimp [rSq, uSq] at hu_pos hv_gt_u ⊢; grind
      refine ⟨{ cx := mx, cy := my, rSq := rSq, rSq_pos := hr }, ?_, ?_, ?_⟩
      · unfold ContinuousDisk2.contains
        have : (a.1 - mx) * (a.1 - mx) + (a.2 - my) * (a.2 - my) = uSq := by dsimp [mx, my, ux, uy, uSq]; grind
        dsimp [rSq]; rw [this]; grind
      · unfold ContinuousDisk2.contains
        have : (b.1 - mx) * (b.1 - mx) + (b.2 - my) * (b.2 - my) = uSq := by dsimp [mx, my, ux, uy, uSq]; grind
        dsimp [rSq]; rw [this]; grind
      · unfold ContinuousDisk2.contains
        have : (c.1 - mx) * (c.1 - mx) + (c.2 - my) * (c.2 - my) = vSq := by dsimp [vx, vy, vSq]
        dsimp [rSq]; rw [this]; grind

/-- **定理 32.4(1c) 最小顶点数 `n* = 4` 强紧致性**：
    在 `F²` 的**任意 3 个点 `P : Fin 3 → F × F`**（含一切共线/重合情形）上，
    轴平行开椭圆所能切出的任何迹都能由开圆盘精确切出（即 `n ≤ 3` 时 `B_2(F)|_P = E_axis(F)|_P`）！ -/
theorem universal_3pts_disk_eq_axis_ellipseF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (P : Fin 3 → F × F) (E : ContinuousAxisEllipse2 F) :
    ∃ D : ContinuousDisk2 F, ∀ i : Fin 3, D.contains (P i) ↔ E.contains (P i) := by
  by_cases h0 : E.contains (P 0) <;> by_cases h1 : E.contains (P 1) <;> by_cases h2 : E.contains (P 2)
  · -- {0, 1, 2} 全含
    let rSq := (P 0).1 * (P 0).1 + (P 0).2 * (P 0).2 + (P 1).1 * (P 1).1 + (P 1).2 * (P 1).2 +
               (P 2).1 * (P 2).1 + (P 2).2 * (P 2).2 + 1
    have hr : (0 : F) < rSq := by
      have s0x := sq_nonneg_F (P 0).1; have s0y := sq_nonneg_F (P 0).2
      have s1x := sq_nonneg_F (P 1).1; have s1y := sq_nonneg_F (P 1).2
      have s2x := sq_nonneg_F (P 2).1; have s2y := sq_nonneg_F (P 2).2
      have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
      dsimp [rSq]; grind
    refine ⟨{ cx := 0, cy := 0, rSq := rSq, rSq_pos := hr }, ?_⟩
    apply fin3_elim
    · simp only [h0, iff_true]; unfold ContinuousDisk2.contains; dsimp [rSq]
      have := sq_nonneg_F (P 1).1; have := sq_nonneg_F (P 1).2; have := sq_nonneg_F (P 2).1; have := sq_nonneg_F (P 2).2
      have : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
    · simp only [h1, iff_true]; unfold ContinuousDisk2.contains; dsimp [rSq]
      have := sq_nonneg_F (P 0).1; have := sq_nonneg_F (P 0).2; have := sq_nonneg_F (P 2).1; have := sq_nonneg_F (P 2).2
      have : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
    · simp only [h2, iff_true]; unfold ContinuousDisk2.contains; dsimp [rSq]
      have := sq_nonneg_F (P 0).1; have := sq_nonneg_F (P 0).2; have := sq_nonneg_F (P 1).1; have := sq_nonneg_F (P 1).2
      have : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
  · -- {0, 1} 含，2 外
    obtain ⟨D, d0, d1, d2⟩ := disk_separates_2_from_1_of_ellipseF E (P 0) (P 1) (P 2) h0 h1 h2
    refine ⟨D, ?_⟩; apply fin3_elim <;> simp [*]
  · -- {0, 2} 含，1 外
    obtain ⟨D, d0, d2, d1⟩ := disk_separates_2_from_1_of_ellipseF E (P 0) (P 2) (P 1) h0 h2 h1
    refine ⟨D, ?_⟩; apply fin3_elim <;> simp [*]
  · -- {0} 含，1, 2 外
    obtain ⟨D, d0, d1, d2⟩ := disk_separates_1_from_2F (P 0) (P 1) (P 2)
      (fun h => h1 (h ▸ h0)) (fun h => h2 (h ▸ h0))
    refine ⟨D, ?_⟩; apply fin3_elim <;> simp [*]
  · -- {1, 2} 含，0 外
    obtain ⟨D, d1, d2, d0⟩ := disk_separates_2_from_1_of_ellipseF E (P 1) (P 2) (P 0) h1 h2 h0
    refine ⟨D, ?_⟩; apply fin3_elim <;> simp [*]
  · -- {1} 含，0, 2 外
    obtain ⟨D, d1, d0, d2⟩ := disk_separates_1_from_2F (P 1) (P 0) (P 2)
      (fun h => h0 (h ▸ h1)) (fun h => h2 (h ▸ h1))
    refine ⟨D, ?_⟩; apply fin3_elim <;> simp [*]
  · -- {2} 含，0, 1 外
    obtain ⟨D, d2, d0, d1⟩ := disk_separates_1_from_2F (P 2) (P 0) (P 1)
      (fun h => h0 (h ▸ h2)) (fun h => h1 (h ▸ h2))
    refine ⟨D, ?_⟩; apply fin3_elim <;> simp [*]
  · -- 空集：全部在外
    let xm := max2F (P 0).1 (max2F (P 1).1 (P 2).1)
    have hm0 : (P 0).1 ≤ xm := le_max2F_left _ _
    have hm1 : (P 1).1 ≤ xm := by
      have a := le_max2F_left (P 1).1 (P 2).1; have b := le_max2F_right (P 0).1 (max2F (P 1).1 (P 2).1); grind
    have hm2 : (P 2).1 ≤ xm := by
      have a := le_max2F_right (P 1).1 (P 2).1; have b := le_max2F_right (P 0).1 (max2F (P 1).1 (P 2).1); grind
    refine ⟨{ cx := xm + 2, cy := 0, rSq := 1, rSq_pos := Lean.Grind.OrderedRing.zero_lt_one }, ?_⟩
    have h_far : ∀ p : F × F, p.1 ≤ xm → ¬ ((p.1 - (xm + 2)) * (p.1 - (xm + 2)) + (p.2 - 0) * (p.2 - 0) < 1) := by
      intro p hp
      have h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
      have hsq := mul_pos_F (show (0 : F) < xm + 1 - p.1 by grind) (show (0 : F) < xm + 3 - p.1 by grind)
      have hysq := sq_nonneg_F p.2
      grind
    apply fin3_elim
    · simp only [h0, iff_false]; exact h_far (P 0) hm0
    · simp only [h1, iff_false]; exact h_far (P 1) hm1
    · simp only [h2, iff_false]; exact h_far (P 2) hm2

/-! ### 3. 第二级严格分离（`n* = 5`）：`E_axis(F) ⊊_(n*=5) B_3(F)`（通过 26 边超图 `H_{5, ≤3}`） -/

def ellipseEvalF {F : Type} [Lean.Grind.Field F] [LT F] (E : ContinuousAxisEllipse2 F) (p : F × F) : F :=
  E.al * ((p.1 - E.cx) * (p.1 - E.cx)) + E.bt * ((p.2 - E.cy) * (p.2 - E.cy)) - E.rSq

theorem ellipseEvalF_ray_identity {F : Type} [Lean.Grind.Field F] [LT F]
    (E : ContinuousAxisEllipse2 F) (p0 p1 p2 p3 p4 : F × F) (g0 g1 g2 g3 g4 K : F)
    (h1 : g0 + g1 + g2 + g3 + g4 = 0)
    (hx : g0 * p0.1 + g1 * p1.1 + g2 * p2.1 + g3 * p3.1 + g4 * p4.1 = 0)
    (hy : g0 * p0.2 + g1 * p1.2 + g2 * p2.2 + g3 * p3.2 + g4 * p4.2 = 0)
    (hx2 : g0 * (p0.1 * p0.1) + g1 * (p1.1 * p1.1) + g2 * (p2.1 * p2.1) + g3 * (p3.1 * p3.1) + g4 * (p4.1 * p4.1) = K)
    (hy2 : g0 * (p0.2 * p0.2) + g1 * (p1.2 * p1.2) + g2 * (p2.2 * p2.2) + g3 * (p3.2 * p3.2) + g4 * (p4.2 * p4.2) = 0) :
    g0 * ellipseEvalF E p0 + g1 * ellipseEvalF E p1 + g2 * ellipseEvalF E p2 +
    g3 * ellipseEvalF E p3 + g4 * ellipseEvalF E p4 = E.al * K := by
  unfold ellipseEvalF; grind

/-- **引理 32.4(2-VC)**：`F²` 中任意 5 点绝不能被轴平行开椭圆族全打散（5×6 高斯消元 + 正射线 `e_{x²}`）！ -/
theorem universal_no_5pts_shattered_by_axis_ellipsesF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (Q : Fin 5 → F × F) :
    ¬ (∀ S : Fin 5 → Bool, ∃ E : ContinuousAxisEllipse2 F, ∀ i : Fin 5, E.contains (Q i) ↔ S i = true) := by
  intro h_shatter
  let A56 : Fin 5 → Fin 6 → F := fun r j =>
    if h : j.1 < 5 then
      let p := Q ⟨j.1, h⟩
      match r.1 with
      | 0 => 1
      | 1 => p.1
      | 2 => p.2
      | 3 => p.1 * p.1
      | _ => p.2 * p.2
    else
      match r.1 with
      | 3 => -1
      | _ => 0
  obtain ⟨v, ⟨j_nz, hj_nz⟩, hv_ker⟩ := exists_nonzero_kernel_vec (F := F) 5 6 (by omega) A56
  have hr0 : v 0 + v 1 + v 2 + v 3 + v 4 = 0 := by have h := hv_ker ⟨0, by omega⟩; simp only [finSum, A56] at h; grind
  have hr1 : v 0 * (Q 0).1 + v 1 * (Q 1).1 + v 2 * (Q 2).1 + v 3 * (Q 3).1 + v 4 * (Q 4).1 = 0 := by
    have h := hv_ker ⟨1, by omega⟩; simp only [finSum, A56] at h; grind
  have hr2 : v 0 * (Q 0).2 + v 1 * (Q 1).2 + v 2 * (Q 2).2 + v 3 * (Q 3).2 + v 4 * (Q 4).2 = 0 := by
    have h := hv_ker ⟨2, by omega⟩; simp only [finSum, A56] at h; grind
  have hr3 : v 0 * ((Q 0).1 * (Q 0).1) + v 1 * ((Q 1).1 * (Q 1).1) + v 2 * ((Q 2).1 * (Q 2).1) +
             v 3 * ((Q 3).1 * (Q 3).1) + v 4 * ((Q 4).1 * (Q 4).1) = v 5 := by
    have h := hv_ker ⟨3, by omega⟩; simp only [finSum, A56] at h; grind
  have hr4 : v 0 * ((Q 0).2 * (Q 0).2) + v 1 * ((Q 1).2 * (Q 1).2) + v 2 * ((Q 2).2 * (Q 2).2) +
             v 3 * ((Q 3).2 * (Q 3).2) + v 4 * ((Q 4).2 * (Q 4).2) = 0 := by
    have h := hv_ker ⟨4, by omega⟩; simp only [finSum, A56] at h; grind
  -- 调整符号使 K = sgn * v 5 ≥ 0，此时前 5 项仍不全为 0 且和为 0（故必有严格正项）！
  let sgn : F := if (0 : F) ≤ v 5 then 1 else -1
  let g : Fin 5 → F := tuple5 (sgn * v 0) (sgn * v 1) (sgn * v 2) (sgn * v 3) (sgn * v 4)
  let K : F := sgn * v 5
  have hK_nonneg : (0 : F) ≤ K := by dsimp [K, sgn]; split <;> grind
  have hsgn_ne : sgn ≠ 0 := by
    have : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    dsimp [sgn]; split <;> grind
  have hg_sum0 : g 0 + g 1 + g 2 + g 3 + g 4 = 0 := by
    simp only [g, tuple5_0, tuple5_1, tuple5_2, tuple5_3, tuple5_4]; clear hv_ker h_shatter; grind
  have hg_ex_pos : ∃ i0 : Fin 5, (0 : F) < g i0 := by
    -- 若所有 g i ≤ 0，结合和为 0 推出全为 0，从而 v 0..v 4 全为 0，继而 v 5 = 0，与 v j_nz ≠ 0 矛盾！
    exact Classical.byContradiction fun h_no_pos => by
      have hg0 : g 0 ≤ 0 := Classical.byContradiction fun h => h_no_pos ⟨0, by clear hv_ker h_shatter; grind⟩
      have hg1 : g 1 ≤ 0 := Classical.byContradiction fun h => h_no_pos ⟨1, by clear hv_ker h_shatter; grind⟩
      have hg2 : g 2 ≤ 0 := Classical.byContradiction fun h => h_no_pos ⟨2, by clear hv_ker h_shatter; grind⟩
      have hg3 : g 3 ≤ 0 := Classical.byContradiction fun h => h_no_pos ⟨3, by clear hv_ker h_shatter; grind⟩
      have hg4 : g 4 ≤ 0 := Classical.byContradiction fun h => h_no_pos ⟨4, by clear hv_ker h_shatter; grind⟩
      obtain ⟨eg0, eg1, eg2, eg3, eg4⟩ := nonpos5_sum0_eq0_F hg0 hg1 hg2 hg3 hg4 hg_sum0
      simp only [g, tuple5_0, tuple5_1, tuple5_2, tuple5_3, tuple5_4] at eg0 eg1 eg2 eg3 eg4
      have hv0 : v 0 = 0 := mul_eq_zero_of_ne_zero_F hsgn_ne eg0
      have hv1 : v 1 = 0 := mul_eq_zero_of_ne_zero_F hsgn_ne eg1
      have hv2 : v 2 = 0 := mul_eq_zero_of_ne_zero_F hsgn_ne eg2
      have hv3 : v 3 = 0 := mul_eq_zero_of_ne_zero_F hsgn_ne eg3
      have hv4 : v 4 = 0 := mul_eq_zero_of_ne_zero_F hsgn_ne eg4
      have hv5 : v 5 = 0 := by rw [hv0, hv1, hv2, hv3, hv4] at hr3; clear hv_ker h_shatter hj_nz; grind
      clear hv_ker h_shatter
      revert hj_nz j_nz
      apply fin6_elim <;> (intro hj; simp [*] at hj)
  obtain ⟨i_pos, hi_pos⟩ := hg_ex_pos
  obtain ⟨E, hE⟩ := h_shatter (fun i => decide ((0 : F) < g i))
  have h_ray := ellipseEvalF_ray_identity E (Q 0) (Q 1) (Q 2) (Q 3) (Q 4) (g 0) (g 1) (g 2) (g 3) (g 4) K
    hg_sum0
    (by simp only [g, tuple5_0, tuple5_1, tuple5_2, tuple5_3, tuple5_4]; clear hv_ker h_shatter hE hj_nz hi_pos; grind)
    (by simp only [g, tuple5_0, tuple5_1, tuple5_2, tuple5_3, tuple5_4]; clear hv_ker h_shatter hE hj_nz hi_pos; grind)
    (by simp only [g, K, tuple5_0, tuple5_1, tuple5_2, tuple5_3, tuple5_4]; clear hv_ker h_shatter hE hj_nz hi_pos; grind)
    (by simp only [g, tuple5_0, tuple5_1, tuple5_2, tuple5_3, tuple5_4]; clear hv_ker h_shatter hE hj_nz hi_pos; grind)
  have h_rhs_nonneg : (0 : F) ≤ E.al * K := mul_nonneg_F (by have := E.al_pos; grind) hK_nonneg
  have h_term : ∀ i : Fin 5, g i * ellipseEvalF E (Q i) ≤ 0 ∧ ((0 : F) < g i → g i * ellipseEvalF E (Q i) < 0) := by
    intro i
    by_cases hgt : (0 : F) < g i
    · have hin : E.contains (Q i) := (hE i).mpr (decide_eq_true hgt)
      have hev : ellipseEvalF E (Q i) < 0 := by unfold ContinuousAxisEllipse2.contains ellipseEvalF at *; grind
      have hp := mul_pos_F hgt (show (0 : F) < -ellipseEvalF E (Q i) by grind)
      exact ⟨by grind, fun _ => by grind⟩
    · have hout : ¬ E.contains (Q i) := by
        intro hc; exact hgt (of_decide_eq_true ((hE i).mp hc))
      have hev : (0 : F) ≤ ellipseEvalF E (Q i) := by unfold ContinuousAxisEllipse2.contains ellipseEvalF at *; grind
      have hp := mul_nonneg_F (show (0 : F) ≤ -g i by grind) hev
      exact ⟨by grind, fun h => False.elim (hgt h)⟩
  have le0 := (h_term 0).1; have le1 := (h_term 1).1; have le2 := (h_term 2).1
  have le3 := (h_term 3).1; have le4 := (h_term 4).1
  have lt_p := (h_term i_pos).2 hi_pos
  clear h_shatter hv_ker hE h_term
  revert lt_p hi_pos i_pos
  apply fin5_elim <;> (intro _ lt_p; grind)

/-- 平面叉积与点积辅助函数 -/
def cross2 {F : Type} [Lean.Grind.Field F] (a b : F × F) : F := a.1 * b.2 - a.2 * b.1
def dot2 {F : Type} [Lean.Grind.Field F] (a b : F × F) : F := a.1 * b.1 + a.2 * b.2

/-- 5 个 `Fin 4` 元素必有一对下标严格有序相等（有限鸽巢原理） -/
theorem fin4_pigeonhole5 (f : Fin 5 → Fin 4) :
    f 0 = f 1 ∨ f 1 = f 2 ∨ f 2 = f 3 ∨ f 3 = f 4 ∨
    f 0 = f 2 ∨ f 1 = f 3 ∨ f 2 = f 4 ∨
    f 0 = f 3 ∨ f 1 = f 4 ∨
    f 0 = f 4 := by
  have h0 := (f 0).2; have h1 := (f 1).2; have h2 := (f 2).2; have h3 := (f 3).2; have h4 := (f 4).2
  have eq_iff : ∀ a b : Fin 4, a = b ↔ a.1 = b.1 := fun a b =>
    ⟨congrArg Fin.val, Fin.ext⟩
  simp only [eq_iff]
  omega

/-- **二维叉积极端射线与圆盘膨胀引理**：
    若平面上点 `p0` 与 4 点 `p : Fin 4 → F × F` 满足 `p0` 可与 `p` 的任意 1、2、3 元子集用轴平行开椭圆分离，
    则必存在开圆盘（从而轴平行开椭圆）同时包含 `p 0, p 1, p 2, p 3` 并排除 `p0`！ -/
theorem four_subset_realized_of_le3_realizedF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (p0 : F × F) (p : Fin 4 → F × F)
    (h1 : ∀ a : Fin 4, ∃ E : ContinuousAxisEllipse2 F, E.contains (p a) ∧ ¬ E.contains p0)
    (h2 : ∀ a b : Fin 4, ∃ E : ContinuousAxisEllipse2 F, E.contains (p a) ∧ E.contains (p b) ∧ ¬ E.contains p0)
    (h3 : ∀ a b c : Fin 4, ∃ E : ContinuousAxisEllipse2 F,
      E.contains (p a) ∧ E.contains (p b) ∧ E.contains (p c) ∧ ¬ E.contains p0) :
    ∃ D : ContinuousDisk2 F, (∀ k : Fin 4, D.contains (p k)) ∧ ¬ D.contains p0 := by
  let u : Fin 4 → F × F := fun k => ((p k).1 - p0.1, (p k).2 - p0.2)
  -- 1. 由椭圆凸性导出原点 (0,0) 不在任何 1、2、3 个 u_k 的严格正锥内
  have hu_ne0 : ∀ a : Fin 4, p a ≠ p0 := by
    intro a heq; obtain ⟨E, ha, h0⟩ := h1 a; rw [heq] at ha; exact h0 ha
  have h_no_cone2 : ∀ (a b : Fin 4) (la lb : F),
      (0 : F) < la → (0 : F) < lb →
      la * (u a).1 + lb * (u b).1 = 0 → la * (u a).2 + lb * (u b).2 = 0 → False := by
    intro a b la lb hla hlb hx hy
    obtain ⟨E, ea, eb, e0⟩ := h2 a b
    let S := la + lb
    have hS : (0 : F) < S := by dsimp [S]; grind
    have hc := E.convex_two (p a) (p b) (la / S) (lb / S)
      (by have := div_pos_F hla hS; grind) (by have := div_pos_F hlb hS; grind)
      (by dsimp [S] at hS ⊢; grind) ea eb
    have ex : (la / S) * (p a).1 + (lb / S) * (p b).1 = p0.1 := by dsimp [u, S] at hx hS ⊢; grind
    have ey : (la / S) * (p a).2 + (lb / S) * (p b).2 = p0.2 := by dsimp [u, S] at hy hS ⊢; grind
    rw [ex, ey] at hc; exact e0 hc
  have h_no_cone3 : ∀ (a b c : Fin 4) (la lb lc : F),
      (0 : F) < la → (0 : F) < lb → (0 : F) < lc →
      la * (u a).1 + lb * (u b).1 + lc * (u c).1 = 0 →
      la * (u a).2 + lb * (u b).2 + lc * (u c).2 = 0 → False := by
    intro a b c la lb lc hla hlb hlc hx hy
    obtain ⟨E, ea, eb, ec, e0⟩ := h3 a b c
    let S := la + lb + lc
    have hS : (0 : F) < S := by dsimp [S]; grind
    have hc := E.convex_three (p a) (p b) (p c) (la / S) (lb / S) (lc / S)
      (div_pos_F hla hS) (div_pos_F hlb hS) (div_pos_F hlc hS)
      (by dsimp [S] at hS ⊢; grind) ea eb ec
    have ex : (la / S) * (p a).1 + (lb / S) * (p b).1 + (lc / S) * (p c).1 = p0.1 := by dsimp [u, S] at hx hS ⊢; grind
    have ey : (la / S) * (p a).2 + (lb / S) * (p b).2 + (lc / S) * (p c).2 = p0.2 := by dsimp [u, S] at hy hS ⊢; grind
    rw [ex, ey] at hc; exact e0 hc
  -- 2. 无负 3-环与负 4-环（二维 Cramer 恒等式一步归约！）
  have h_no_cyc3 : ∀ a b c : Fin 4,
      cross2 (u a) (u b) < 0 → cross2 (u b) (u c) < 0 → cross2 (u c) (u a) < 0 → False := by
    intro a b c cab cbc cca
    apply h_no_cone3 a b c (-cross2 (u b) (u c)) (-cross2 (u c) (u a)) (-cross2 (u a) (u b))
      (by grind) (by grind) (by grind)
      (by unfold cross2; grind) (by unfold cross2; grind)
  have h_no_cyc4 : ∀ a b c d : Fin 4,
      cross2 (u a) (u b) < 0 → cross2 (u b) (u c) < 0 → cross2 (u c) (u d) < 0 → cross2 (u d) (u a) < 0 → False := by
    intro a b c d cab cbc ccd cda
    by_cases cac_pos : (0 : F) < cross2 (u a) (u c)
    · have hca : cross2 (u c) (u a) < 0 := by unfold cross2 at cac_pos ⊢; grind
      exact h_no_cyc3 a b c cab cbc hca
    · by_cases cac_neg : cross2 (u a) (u c) < 0
      · exact h_no_cyc3 a c d cac_neg ccd cda
      · have cac0 : cross2 (u a) (u c) = 0 := by grind
        -- 二维 Cramer 恒等式：(-cross(b,c))*u_a + (-cross(a,b))*u_c = (-cross(a,c))*u_b = 0！
        apply h_no_cone2 a c (-cross2 (u b) (u c)) (-cross2 (u a) (u b)) (by grind) (by grind)
          (by unfold cross2 at cac0 ⊢; grind) (by unfold cross2 at cac0 ⊢; grind)
  -- 3. 必存在极端射线 i0 使 ∀ k, 0 ≤ cross2 (u i0) (u k)！
  have h_ex_extreme : ∃ i0 : Fin 4, ∀ k : Fin 4, (0 : F) ≤ cross2 (u i0) (u k) := by
    exact Classical.byContradiction fun h_none => by
      have h_step : ∀ i : Fin 4, ∃ j : Fin 4, cross2 (u i) (u j) < 0 := fun i =>
        Classical.byContradiction fun h_all => h_none ⟨i, fun k => Classical.byContradiction fun hk => h_all ⟨k, by grind⟩⟩
      obtain ⟨c1, hc01⟩ := h_step 0
      obtain ⟨c2, hc12⟩ := h_step c1
      obtain ⟨c3, hc23⟩ := h_step c2
      obtain ⟨c4, hc34⟩ := h_step c3
      let seq : Fin 5 → Fin 4 := fun m =>
        if m = 0 then 0 else if m = 1 then c1 else if m = 2 then c2 else if m = 3 then c3 else c4
      have s0 : seq 0 = 0 := rfl; have s1 : seq 1 = c1 := rfl; have s2 : seq 2 = c2 := rfl
      have s3 : seq 3 = c3 := rfl; have s4 : seq 4 = c4 := rfl
      have h_self : ∀ x : Fin 4, ¬ (cross2 (u x) (u x) < 0) := by intro x; unfold cross2; grind
      have h_anti : ∀ x y : Fin 4, cross2 (u x) (u y) < 0 → cross2 (u y) (u x) < 0 → False := by
        intro x y hxy hyx; unfold cross2 at hxy hyx; grind
      have hpig := fin4_pigeonhole5 seq
      rw [s0, s1, s2, s3, s4] at hpig
      rcases hpig with e | e | e | e | e | e | e | e | e | e
      · rw [← e] at hc01; exact h_self _ hc01
      · rw [← e] at hc12; exact h_self _ hc12
      · rw [← e] at hc23; exact h_self _ hc23
      · rw [← e] at hc34; exact h_self _ hc34
      · rw [← e] at hc12; exact h_anti _ _ hc01 hc12
      · rw [← e] at hc23; exact h_anti _ _ hc12 hc23
      · rw [← e] at hc34; exact h_anti _ _ hc23 hc34
      · rw [← e] at hc23; exact h_no_cyc3 _ _ _ hc01 hc12 hc23
      · rw [← e] at hc34; exact h_no_cyc3 _ _ _ hc12 hc23 hc34
      · rw [← e] at hc34; exact h_no_cyc4 _ _ _ _ hc01 hc12 hc23 hc34
  obtain ⟨i0, hi0_ext⟩ := h_ex_extreme
  -- 4. 构造严格分离法向 w = u i0 + M * n（其中 n = (-(u i0).2, (u i0).1)）使 ∀ k, 0 < dot2 w (u k)！
  have hu0_sq : (0 : F) < dot2 (u i0) (u i0) := by
    unfold dot2; dsimp [u]; exact normSq2_pos_of_ne (hu_ne0 i0)
  have h_collinear_pos : ∀ k : Fin 4, cross2 (u i0) (u k) = 0 → (0 : F) < dot2 (u i0) (u k) := by
    intro k hcr0
    exact Classical.byContradiction fun h_le => by
      have huk_sq : (0 : F) < dot2 (u k) (u k) := by unfold dot2; dsimp [u]; exact normSq2_pos_of_ne (hu_ne0 k)
      -- 二维恒等式：dot(u0,u0)*u_k = dot(u0,u_k)*u_0 + cross(u0,u_k)*(-u0.2, u0.1)！
      have hx_id : dot2 (u i0) (u i0) * (u k).1 + (-dot2 (u i0) (u k)) * (u i0).1 = 0 := by
        unfold cross2 at hcr0; unfold dot2; clear h1 h2 h3 h_no_cone2 h_no_cone3 h_no_cyc3 h_no_cyc4 hi0_ext; grind
      have hy_id : dot2 (u i0) (u i0) * (u k).2 + (-dot2 (u i0) (u k)) * (u i0).2 = 0 := by
        unfold cross2 at hcr0; unfold dot2; clear h1 h2 h3 h_no_cone2 h_no_cone3 h_no_cyc3 h_no_cyc4 hi0_ext; grind
      by_cases hd0 : dot2 (u i0) (u k) = 0
      · rw [hd0] at hx_id hy_id
        have ukx0 : (u k).1 = 0 := by clear h1 h2 h3 h_no_cone2 h_no_cone3 h_no_cyc3 h_no_cyc4 hi0_ext; grind
        have uky0 : (u k).2 = 0 := by clear h1 h2 h3 h_no_cone2 h_no_cone3 h_no_cyc3 h_no_cyc4 hi0_ext; grind
        unfold dot2 at huk_sq; rw [ukx0, uky0] at huk_sq; grind
      · exact h_no_cone2 k i0 (dot2 (u i0) (u i0)) (-dot2 (u i0) (u k)) hu0_sq (by grind) hx_id hy_id
  let mReq (k : Fin 4) : F :=
    if (0 : F) < cross2 (u i0) (u k) then (1 - dot2 (u i0) (u k)) / cross2 (u i0) (u k) else 0
  let M : F := max2F 0 (max2F (mReq 0) (max2F (mReq 1) (max2F (mReq 2) (mReq 3)))) + 1
  have hM_gt : ∀ k : Fin 4, mReq k < M := by
    have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    have r := le_max2F_right (0 : F) (max2F (mReq 0) (max2F (mReq 1) (max2F (mReq 2) (mReq 3))))
    have a0 := le_max2F_left (mReq 0) (max2F (mReq 1) (max2F (mReq 2) (mReq 3)))
    have b0 := le_max2F_right (mReq 0) (max2F (mReq 1) (max2F (mReq 2) (mReq 3)))
    have a1 := le_max2F_left (mReq 1) (max2F (mReq 2) (mReq 3))
    have b1 := le_max2F_right (mReq 1) (max2F (mReq 2) (mReq 3))
    have a2 := le_max2F_left (mReq 2) (mReq 3)
    have a3 := le_max2F_right (mReq 2) (mReq 3)
    apply fin4_elim <;> (dsimp [M]; clear h1 h2 h3 h_no_cone2 h_no_cone3 h_no_cyc3 h_no_cyc4 hi0_ext h_collinear_pos; grind)
  let w : F × F := ((u i0).1 - M * (u i0).2, (u i0).2 + M * (u i0).1)
  have hw_dot_pos : ∀ k : Fin 4, (0 : F) < dot2 w (u k) := by
    intro k
    have h_expand : dot2 w (u k) = dot2 (u i0) (u k) + M * cross2 (u i0) (u k) := by
      unfold dot2 cross2; dsimp [w]; grind
    rw [h_expand]
    have hge := hi0_ext k
    by_cases hcr_pos : (0 : F) < cross2 (u i0) (u k)
    · have hmk : mReq k = (1 - dot2 (u i0) (u k)) / cross2 (u i0) (u k) := by dsimp [mReq]; simp [hcr_pos]
      have hlt := hM_gt k
      rw [hmk] at hlt
      have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hlt hcr_pos
      have h_cancel : ((1 - dot2 (u i0) (u k)) / cross2 (u i0) (u k)) * cross2 (u i0) (u k) = 1 - dot2 (u i0) (u k) :=
        div_mul_cancel_pos_F _ _ hcr_pos
      rw [h_cancel] at hm
      have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
      clear h1 h2 h3 h_no_cone2 h_no_cone3 h_no_cyc3 h_no_cyc4 hi0_ext h_collinear_pos hM_gt; grind
    · have hcr0 : cross2 (u i0) (u k) = 0 := by
        clear h1 h2 h3 h_no_cone2 h_no_cone3 h_no_cyc3 h_no_cyc4 hi0_ext h_collinear_pos hM_gt; grind
      have hd_pos := h_collinear_pos k hcr0
      rw [hcr0]; clear h1 h2 h3 h_no_cone2 h_no_cone3 h_no_cyc3 h_no_cyc4 hi0_ext h_collinear_pos hM_gt; grind
  -- 5. 将严格正内积膨胀为 p0 恰在圆周上的大开圆盘 c = p0 + T * w, rSq = T² ‖w‖²！
  have hw_sq_pos : (0 : F) < w.1 * w.1 + w.2 * w.2 := by
    have h_eq : w.1 * w.1 + w.2 * w.2 = dot2 (u i0) (u i0) * (1 + M * M) := by unfold dot2; dsimp [w]; grind
    rw [h_eq]
    have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    have hM2 := sq_nonneg_F M
    exact mul_pos_F hu0_sq (by clear h1 h2 h3 h_no_cone2 h_no_cone3 h_no_cyc3 h_no_cyc4 hi0_ext h_collinear_pos hM_gt hw_dot_pos; grind)
  let tReq (k : Fin 4) : F := (dot2 (u k) (u k) + 1) / (2 * dot2 w (u k))
  let T : F := max2F 0 (max2F (tReq 0) (max2F (tReq 1) (max2F (tReq 2) (tReq 3)))) + 1
  have hT_pos : (0 : F) < T := by
    have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    have l0 := le_max2F_left (0 : F) (max2F (tReq 0) (max2F (tReq 1) (max2F (tReq 2) (tReq 3))))
    dsimp [T]; clear h1 h2 h3 h_no_cone2 h_no_cone3 h_no_cyc3 h_no_cyc4 hi0_ext h_collinear_pos hM_gt hw_dot_pos; grind
  have hT_gt : ∀ k : Fin 4, tReq k < T := by
    have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    have r := le_max2F_right (0 : F) (max2F (tReq 0) (max2F (tReq 1) (max2F (tReq 2) (tReq 3))))
    have a0 := le_max2F_left (tReq 0) (max2F (tReq 1) (max2F (tReq 2) (tReq 3)))
    have b0 := le_max2F_right (tReq 0) (max2F (tReq 1) (max2F (tReq 2) (tReq 3)))
    have a1 := le_max2F_left (tReq 1) (max2F (tReq 2) (tReq 3))
    have b1 := le_max2F_right (tReq 1) (max2F (tReq 2) (tReq 3))
    have a2 := le_max2F_left (tReq 2) (tReq 3)
    have a3 := le_max2F_right (tReq 2) (tReq 3)
    apply fin4_elim <;> (dsimp [T]; clear h1 h2 h3 h_no_cone2 h_no_cone3 h_no_cyc3 h_no_cyc4 hi0_ext h_collinear_pos hM_gt hw_dot_pos; grind)
  let rSq := (T * T) * (w.1 * w.1 + w.2 * w.2)
  have hrSq_pos : (0 : F) < rSq := mul_pos_F (mul_pos_F hT_pos hT_pos) hw_sq_pos
  refine ⟨{ cx := p0.1 + T * w.1, cy := p0.2 + T * w.2, rSq := rSq, rSq_pos := hrSq_pos }, ?_, ?_⟩
  · intro k
    unfold ContinuousDisk2.contains
    have h_dist : ((p k).1 - (p0.1 + T * w.1)) * ((p k).1 - (p0.1 + T * w.1)) +
                  ((p k).2 - (p0.2 + T * w.2)) * ((p k).2 - (p0.2 + T * w.2)) =
                  dot2 (u k) (u k) - T * (2 * dot2 w (u k)) + rSq := by
      unfold dot2; dsimp [u, rSq]; grind
    dsimp only; rw [h_dist]
    have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    have h2wk : (0 : F) < 2 * dot2 w (u k) := by
      have := hw_dot_pos k
      clear h1 h2 h3 h_no_cone2 h_no_cone3 h_no_cyc3 h_no_cyc4 hi0_ext h_collinear_pos hM_gt hw_dot_pos hT_gt; grind
    have htk := hT_gt k
    have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right htk h2wk
    have h_cancel : tReq k * (2 * dot2 w (u k)) = dot2 (u k) (u k) + 1 := by
      dsimp [tReq]
      exact div_mul_cancel_pos_F _ _ h2wk
    rw [h_cancel] at hm
    clear h1 h2 h3 h_no_cone2 h_no_cone3 h_no_cyc3 h_no_cyc4 hi0_ext h_collinear_pos hM_gt hw_dot_pos hT_gt; grind
  · unfold ContinuousDisk2.contains
    have h_eq : (p0.1 - (p0.1 + T * w.1)) * (p0.1 - (p0.1 + T * w.1)) +
                (p0.2 - (p0.2 + T * w.2)) * (p0.2 - (p0.2 + T * w.2)) = rSq := by dsimp [rSq]; grind
    dsimp only; rw [h_eq]
    clear h1 h2 h3 h_no_cone2 h_no_cone3 h_no_cyc3 h_no_cyc4 hi0_ext h_collinear_pos hM_gt hw_dot_pos hT_gt; grind

/-- **定理 32.4(2a) 无参数全称不可实现侧**：
    `F²` 中**任意** 5 点 `Q : Fin 5 → F × F`（含一切退化情形）绝不可能由轴平行开椭圆同时切出 `H_{5, ≤3}` 的全部 26 条边！ -/
theorem universal_no_5pts_realizes_H5_le3_by_axis_ellipsesF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (Q : Fin 5 → F × F) :
    ¬ (∀ S : Fin 5 → Bool, countTrue5 S ≤ 3 →
        ∃ E : ContinuousAxisEllipse2 F, ∀ i : Fin 5, E.contains (Q i) ↔ S i = true) := by
  intro h_le3
  apply universal_no_5pts_shattered_by_axis_ellipsesF Q
  intro S
  by_cases h_small : countTrue5 S ≤ 3
  · exact h_le3 S h_small
  · -- countTrue5 S ∈ {4, 5}！
    by_cases h_all : countTrue5 S = 5
    · -- 全集：取覆盖全部 5 点的大圆盘！
      let rSq := (Q 0).1 * (Q 0).1 + (Q 0).2 * (Q 0).2 + (Q 1).1 * (Q 1).1 + (Q 1).2 * (Q 1).2 +
                 (Q 2).1 * (Q 2).1 + (Q 2).2 * (Q 2).2 + (Q 3).1 * (Q 3).1 + (Q 3).2 * (Q 3).2 +
                 (Q 4).1 * (Q 4).1 + (Q 4).2 * (Q 4).2 + 1
      have hr : (0 : F) < rSq := by
        have := sq_nonneg_F (Q 0).1; have := sq_nonneg_F (Q 0).2
        have := sq_nonneg_F (Q 1).1; have := sq_nonneg_F (Q 1).2
        have := sq_nonneg_F (Q 2).1; have := sq_nonneg_F (Q 2).2
        have := sq_nonneg_F (Q 3).1; have := sq_nonneg_F (Q 3).2
        have := sq_nonneg_F (Q 4).1; have := sq_nonneg_F (Q 4).2
        have : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
        dsimp [rSq]; clear h_le3; grind
      let D : ContinuousDisk2 F := { cx := 0, cy := 0, rSq := rSq, rSq_pos := hr }
      refine ⟨D.toFatEllipse, fun i => ?_⟩
      rw [ContinuousDisk2.toFatEllipse_iff]
      have hSi : S i = true := by
        dsimp [countTrue5] at h_all
        revert i; apply fin5_elim <;> (cases hS0 : S 0 <;> cases hS1 : S 1 <;> cases hS2 : S 2 <;> cases hS3 : S 3 <;> cases hS4 : S 4 <;> simp_all)
      rw [hSi]; simp only [iff_true]
      unfold ContinuousDisk2.contains; dsimp [D, rSq]
      have := sq_nonneg_F (Q 0).1; have := sq_nonneg_F (Q 0).2
      have := sq_nonneg_F (Q 1).1; have := sq_nonneg_F (Q 1).2
      have := sq_nonneg_F (Q 2).1; have := sq_nonneg_F (Q 2).2
      have := sq_nonneg_F (Q 3).1; have := sq_nonneg_F (Q 3).2
      have := sq_nonneg_F (Q 4).1; have := sq_nonneg_F (Q 4).2
      have : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
      clear h_le3
      revert i; apply fin5_elim <;> grind
    · -- countTrue5 S = 4：恰有一个被排除下标 i_out : Fin 5（S i_out = false，其余 4 个全为 true）！
      have hc4 : countTrue5 S = 4 := by
        dsimp [countTrue5] at h_small h_all ⊢
        cases h0 : S 0 <;> cases h1 : S 1 <;> cases h2 : S 2 <;> cases h3 : S 3 <;> cases h4 : S 4 <;>
          (simp [h0, h1, h2, h3, h4] at h_small h_all ⊢; try omega)
      obtain ⟨i_out, hS_eq⟩ := countTrue5_eq4_ex_out S hc4
      let p : Fin 4 → F × F := fun k => Q (skipFin i_out k)
      have h1_sub : ∀ a : Fin 4, ∃ E : ContinuousAxisEllipse2 F, E.contains (p a) ∧ ¬ E.contains (Q i_out) := by
        intro a
        let T : Fin 5 → Bool := fun j => decide (j = skipFin i_out a)
        have hT_cnt : countTrue5 T ≤ 3 := countTrue5_skip1_le3 i_out a
        obtain ⟨E, hE⟩ := h_le3 T hT_cnt
        refine ⟨E, (hE (skipFin i_out a)).mpr (by dsimp [T]; simp), ?_⟩
        intro hc; have ht := (hE i_out).mp hc; dsimp [T] at ht
        exact skipFin_ne i_out a (of_decide_eq_true ht).symm
      have h2_sub : ∀ a b : Fin 4, ∃ E : ContinuousAxisEllipse2 F,
          E.contains (p a) ∧ E.contains (p b) ∧ ¬ E.contains (Q i_out) := by
        intro a b
        let T : Fin 5 → Bool := fun j => decide (j = skipFin i_out a ∨ j = skipFin i_out b)
        have hT_cnt : countTrue5 T ≤ 3 := countTrue5_skip2_le3 i_out a b
        obtain ⟨E, hE⟩ := h_le3 T hT_cnt
        refine ⟨E, (hE (skipFin i_out a)).mpr (by dsimp [T]; simp), (hE (skipFin i_out b)).mpr (by dsimp [T]; simp), ?_⟩
        intro hc; have ht := of_decide_eq_true ((hE i_out).mp hc)
        rcases ht with ha | hb
        · exact skipFin_ne i_out a ha.symm
        · exact skipFin_ne i_out b hb.symm
      have h3_sub : ∀ a b c : Fin 4, ∃ E : ContinuousAxisEllipse2 F,
          E.contains (p a) ∧ E.contains (p b) ∧ E.contains (p c) ∧ ¬ E.contains (Q i_out) := by
        intro a b c
        let T : Fin 5 → Bool := fun j => decide (j = skipFin i_out a ∨ j = skipFin i_out b ∨ j = skipFin i_out c)
        have hT_cnt : countTrue5 T ≤ 3 := countTrue5_skip3_le3 i_out a b c
        obtain ⟨E, hE⟩ := h_le3 T hT_cnt
        refine ⟨E, (hE (skipFin i_out a)).mpr (by dsimp [T]; simp),
                   (hE (skipFin i_out b)).mpr (by dsimp [T]; simp),
                   (hE (skipFin i_out c)).mpr (by dsimp [T]; simp), ?_⟩
        intro hc; have ht := of_decide_eq_true ((hE i_out).mp hc)
        rcases ht with ha | hb | hc'
        · exact skipFin_ne i_out a ha.symm
        · exact skipFin_ne i_out b hb.symm
        · exact skipFin_ne i_out c hc'.symm
      obtain ⟨D, hD_in, hD_out⟩ := four_subset_realized_of_le3_realizedF (Q i_out) p h1_sub h2_sub h3_sub
      refine ⟨D.toFatEllipse, fun i => ?_⟩
      rw [ContinuousDisk2.toFatEllipse_iff, hS_eq i]
      by_cases hi : i = i_out
      · subst hi; simp [hD_out]
      · obtain ⟨k, rfl⟩ := exists_skipFin5_preimage i_out i hi
        have hDk : D.contains (Q (skipFin i_out k)) := hD_in k
        simp [skipFin_ne i_out k, hDk]

/-- **定理 32.4(2b) 连续空间正面实现侧**：
    存在 `F³` 中 5 个点，使得全部 26 条 `H_{5, ≤3}` 超边（事实上除 `{1,2,3,4}` 外全部 31 个子集）均由连续三维有界开球精确切出！ -/
theorem exists_5pts_in_F3_realizing_H5_le3_by_3d_ballsF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] :
    ∃ P : Fin 5 → F × F × F,
      ∀ S : Fin 5 → Bool, countTrue5 S ≤ 3 →
        ∃ B : ContinuousBall3 F, ∀ i : Fin 5, B.contains (P i) ↔ S i = true := by
  let P : Fin 5 → F × F × F := fun i =>
    let q := tetCenter5Pt i
    (zCast q.1, zCast q.2.1, zCast q.2.2)
  refine ⟨P, fun S h_cnt => ?_⟩
  let m : Nat :=
    (if S 0 then 1 else 0) + (if S 1 then 2 else 0) + (if S 2 then 4 else 0) +
    (if S 3 then 8 else 0) + (if S 4 then 16 else 0)
  let b := tetCenter5BallByMask m
  obtain ⟨⟨hd, hm⟩, h_pts_b⟩ := tetCenter5_mask_int_ok (S 0) (S 1) (S 2) (S 3) (S 4) h_cnt
  have h_pts : ∀ i : Fin 5, scaledBallContainsPt b (tetCenter5Pt i) = S i := by
    apply fin5_elim
    · exact h_pts_b 0
    · exact h_pts_b 1
    · exact h_pts_b 2
    · exact h_pts_b 3
    · exact h_pts_b 4
  refine ⟨scaledToContinuousBall (F := F) b hd hm, fun i => ?_⟩
  have h_iff := scaledToContinuousBall_iff (F := F) b hd hm (tetCenter5Pt i)
  unfold ContinuousBall3.containsInt at h_iff
  rw [h_iff, h_pts i]

/-! ### 4. 第三级严格分离（`n* = 5`）：`B_3(F) ⊊_(n*=5) C(S³(F))` 及 `n = 4` 全打散最小性 -/

theorem ballPotDiff_ortho5 {F : Type} [Lean.Grind.Field F] [LT F]
    (BP BM : ContinuousBall3 F) (p0 p1 p2 p3 p4 : F × F × F) (v0 v1 v2 v3 v4 : F)
    (h1 : v0 + v1 + v2 + v3 + v4 = 0)
    (hx : v0 * p0.1 + v1 * p1.1 + v2 * p2.1 + v3 * p3.1 + v4 * p4.1 = 0)
    (hy : v0 * p0.2.1 + v1 * p1.2.1 + v2 * p2.2.1 + v3 * p3.2.1 + v4 * p4.2.1 = 0)
    (hz : v0 * p0.2.2 + v1 * p1.2.2 + v2 * p2.2.2 + v3 * p3.2.2 + v4 * p4.2.2 = 0) :
    v0 * ballPotDiff BP BM p0 + v1 * ballPotDiff BP BM p1 + v2 * ballPotDiff BP BM p2 +
    v3 * ballPotDiff BP BM p3 + v4 * ballPotDiff BP BM p4 = 0 := by
  unfold ballPotDiff; grind

/-- **定理 32.4(3a) 无参数全称不可实现侧**：`F³` 中**任意** 5 点（含退化情形）均不可能被三维有界开球族全打散！ -/
theorem universal_no_5pts_shattered_by_3d_ballsF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (P : Fin 5 → F × F × F) :
    ¬ (∀ S : Fin 5 → Bool, ∃ B : ContinuousBall3 F, ∀ i : Fin 5, B.contains (P i) ↔ S i = true) := by
  intro h_shatter
  let A45 : Fin 4 → Fin 5 → F := fun r j =>
    match r.1 with
    | 0 => 1
    | 1 => (P j).1
    | 2 => (P j).2.1
    | _ => (P j).2.2
  obtain ⟨v, ⟨j0, hj0⟩, hv_ker⟩ := exists_nonzero_kernel_vec (F := F) 4 5 (by omega) A45
  have hv1 : v 0 + v 1 + v 2 + v 3 + v 4 = 0 := by have h := hv_ker ⟨0, by omega⟩; simp only [finSum, A45] at h; grind
  have hvx : v 0 * (P 0).1 + v 1 * (P 1).1 + v 2 * (P 2).1 + v 3 * (P 3).1 + v 4 * (P 4).1 = 0 := by
    have h := hv_ker ⟨1, by omega⟩; simp only [finSum, A45] at h; grind
  have hvy : v 0 * (P 0).2.1 + v 1 * (P 1).2.1 + v 2 * (P 2).2.1 + v 3 * (P 3).2.1 + v 4 * (P 4).2.1 = 0 := by
    have h := hv_ker ⟨2, by omega⟩; simp only [finSum, A45] at h; grind
  have hvz : v 0 * (P 0).2.2 + v 1 * (P 1).2.2 + v 2 * (P 2).2.2 + v 3 * (P 3).2.2 + v 4 * (P 4).2.2 = 0 := by
    have h := hv_ker ⟨3, by omega⟩; simp only [finSum, A45] at h; grind
  obtain ⟨BP, hBP⟩ := h_shatter (fun i => decide ((0 : F) < v i))
  obtain ⟨BM, hBM⟩ := h_shatter (fun i => decide (v i ≤ (0 : F)))
  have h_sum0 := ballPotDiff_ortho5 BP BM (P 0) (P 1) (P 2) (P 3) (P 4) (v 0) (v 1) (v 2) (v 3) (v 4) hv1 hvx hvy hvz
  have h_sign : ∀ i : Fin 5,
      (0 : F) ≤ v i * ballPotDiff BP BM (P i) ∧ (v i ≠ 0 → (0 : F) < v i * ballPotDiff BP BM (P i)) := by
    intro i
    apply signed_term_nonneg_and_pos
    · intro hpos
      have h_in : BP.contains (P i) := (hBP i).mpr (decide_eq_true hpos)
      have h_out : ¬ BM.contains (P i) := fun hm => by
        have hle : v i ≤ 0 := of_decide_eq_true ((hBM i).mp hm); grind
      exact ballPotDiff_pos_of_in_out BP BM (P i) h_in h_out
    · intro hle
      have h_in : BM.contains (P i) := (hBM i).mpr (decide_eq_true hle)
      have h_out : ¬ BP.contains (P i) := fun hp => by
        have hgt : (0 : F) < v i := of_decide_eq_true ((hBP i).mp hp); grind
      exact ballPotDiff_neg_of_out_in BP BM (P i) h_out h_in
  have t0 := (h_sign 0).1; have t1 := (h_sign 1).1; have t2 := (h_sign 2).1
  have t3 := (h_sign 3).1; have t4 := (h_sign 4).1
  have t_pos := (h_sign j0).2 hj0
  clear h_shatter hv_ker hBP hBM h_sign
  revert t_pos hj0 j0
  apply fin5_elim <;> (intro _ t_pos; grind)

/-- **定理 32.4(3b) 连续空间正面实现侧（3 行闭合代数公式！）**：
    单位三维球面 `S³(F)` 上存在 5 个有理点，由开球冠族 `32/32` 全打散！ -/
theorem exists_5pts_on_unit_S3_shattered_by_capsF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] :
    ∃ Q : Fin 5 → F × F × F × F,
      (∀ i : Fin 5, onUnitSphere4 (Q i)) ∧
      (∀ S : Fin 5 → Bool, ∃ C : SphericalCap4 F, ∀ i : Fin 5, C.contains (Q i) ↔ S i = true) := by
  have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h5_pos : (0 : F) < 5 := by grind
  let Q : Fin 5 → F × F × F × F :=
    tuple5 (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) (0, 0, 0, 1) ((-3) / 5, (-4) / 5, 0, 0)
  refine ⟨Q, ?_, ?_⟩
  · apply fin5_elim <;> (unfold onUnitSphere4; simp only [Q, tuple5_0, tuple5_1, tuple5_2, tuple5_3, tuple5_4]; grind)
  · intro S
    let t : F := if S 4 then -1 else 1
    let d0 : F := if S 0 then 1 else -1
    let d1 : F := if S 1 then 1 else -1
    let d2 : F := if S 2 then 1 else -1
    let d3 : F := if S 3 then 1 else -1
    refine ⟨{ ax := t + d0, ay := t + d1, az := t + d2, aw := t + d3, thresh := t }, ?_⟩
    apply fin5_elim
    · unfold SphericalCap4.contains; simp only [Q, tuple5_0]; dsimp [t, d0]; cases S 0 <;> (simp; grind)
    · unfold SphericalCap4.contains; simp only [Q, tuple5_1]; dsimp [t, d1]; cases S 1 <;> (simp; grind)
    · unfold SphericalCap4.contains; simp only [Q, tuple5_2]; dsimp [t, d2]; cases S 2 <;> (simp; grind)
    · unfold SphericalCap4.contains; simp only [Q, tuple5_3]; dsimp [t, d3]; cases S 3 <;> (simp; grind)
    · unfold SphericalCap4.contains; simp only [Q, tuple5_4]; dsimp [t, d0, d1]
      cases S 4 <;> cases S 0 <;> cases S 1 <;> (simp; grind)

/-- **定理 32.4(3c) 最小性（`n = 4`）**：`F³` 中存在 4 个点被三维连续有界开球 `16/16` 全打散（2 行闭合公式）！ -/
theorem exists_4pts_in_F3_shattered_by_3d_ballsF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] :
    ∃ P : Fin 4 → F × F × F,
      ∀ S : Fin 4 → Bool, ∃ B : ContinuousBall3 F, ∀ i : Fin 4, B.contains (P i) ↔ S i = true := by
  have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  let P : Fin 4 → F × F × F := tuple4 (0, 0, 0) (2, 0, 0) (0, 2, 0) (0, 0, 2)
  refine ⟨P, fun S => ?_⟩
  let cx : F := if S 1 then 2 else -2
  let cy : F := if S 2 then 2 else -2
  let cz : F := if S 3 then 2 else -2
  let k0 : F := if S 0 then 1 else -1
  have hr : (0 : F) < 12 + k0 := by dsimp [k0]; cases S 0 <;> grind
  refine ⟨{ cx := cx, cy := cy, cz := cz, rSq := 12 + k0, rSq_pos := hr }, ?_⟩
  apply fin4_elim
  · unfold ContinuousBall3.contains; simp only [P, tuple4_0]; dsimp [cx, cy, cz, k0]
    cases S 0 <;> cases S 1 <;> cases S 2 <;> cases S 3 <;> (simp; grind)
  · unfold ContinuousBall3.contains; simp only [P, tuple4_1]; dsimp [cx, cy, cz, k0]
    cases S 0 <;> cases S 1 <;> cases S 2 <;> cases S 3 <;> (simp; grind)
  · unfold ContinuousBall3.contains; simp only [P, tuple4_2]; dsimp [cx, cy, cz, k0]
    cases S 0 <;> cases S 1 <;> cases S 2 <;> cases S 3 <;> (simp; grind)
  · unfold ContinuousBall3.contains; simp only [P, tuple4_3]; dsimp [cx, cy, cz, k0]
    cases S 0 <;> cases S 1 <;> cases S 2 <;> cases S 3 <;> (simp; grind)

/-! ### 5. 第四级严格分离（`n* = 6`, 最少 `25` 边）：`C(S³(F)) ⊊_(n*=6, |E|=25) H_4(F)` -/

def distSq4F {F : Type} [Lean.Grind.Field F] (a b : F × F × F × F) : F :=
  (a.1 - b.1) * (a.1 - b.1) + (a.2.1 - b.2.1) * (a.2.1 - b.2.1) +
  (a.2.2.1 - b.2.2.1) * (a.2.2.1 - b.2.2.1) + (a.2.2.2 - b.2.2.2) * (a.2.2.2 - b.2.2.2)

theorem distSq4F_pos_of_ne {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    {a b : F × F × F × F} (hne : a ≠ b) : (0 : F) < distSq4F a b := by
  unfold distSq4F
  have sq_pos : ∀ x : F, x ≠ 0 → (0 : F) < x * x := fun x hx => by
    by_cases hp : (0 : F) < x
    · exact mul_pos_F hp hp
    · have hn : (0 : F) < -x := by grind
      have := mul_pos_F hn hn; grind
  have s1 := sq_nonneg_F (a.1 - b.1); have s2 := sq_nonneg_F (a.2.1 - b.2.1)
  have s3 := sq_nonneg_F (a.2.2.1 - b.2.2.1); have s4 := sq_nonneg_F (a.2.2.2 - b.2.2.2)
  by_cases e1 : a.1 = b.1
  · by_cases e2 : a.2.1 = b.2.1
    · by_cases e3 : a.2.2.1 = b.2.2.1
      · have e4 : a.2.2.2 - b.2.2.2 ≠ 0 := fun h => hne (Prod.ext e1 (Prod.ext e2 (Prod.ext e3 (by grind))))
        have p4 := sq_pos _ e4; clear sq_pos; grind
      · have d3 : a.2.2.1 - b.2.2.1 ≠ 0 := by grind
        have p3 := sq_pos _ d3; clear sq_pos; grind
    · have d2 : a.2.1 - b.2.1 ≠ 0 := by grind
      have p2 := sq_pos _ d2; clear sq_pos; grind
  · have d1 : a.1 - b.1 ≠ 0 := by grind
    have p1 := sq_pos _ d1; clear sq_pos; grind

/-- 任意有序域 `F` 上的四维单位球面极点引理：单位球面 `S³(F)` 上任意互异点集中，没有任何单点能落入其余 5 点的凸锥！ -/
theorem sphere_4d_no_singleton_in_coneF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (q0 q1 q2 q3 q4 q5 : F × F × F × F)
    (l0 l1 l2 l3 l4 l5 : F)
    (hl0 : (0 : F) < l0)
    (hl1 : (0 : F) ≤ l1) (hl2 : (0 : F) ≤ l2) (hl3 : (0 : F) ≤ l3) (hl4 : (0 : F) ≤ l4) (hl5 : (0 : F) ≤ l5)
    (hne1 : q0 ≠ q1) (hne2 : q0 ≠ q2) (hne3 : q0 ≠ q3) (hne4 : q0 ≠ q4) (hne5 : q0 ≠ q5)
    (hs0 : onUnitSphere4 q0) (hs1 : onUnitSphere4 q1) (hs2 : onUnitSphere4 q2)
    (hs3 : onUnitSphere4 q3) (hs4 : onUnitSphere4 q4) (hs5 : onUnitSphere4 q5)
    (h1 : l0 = l1 + l2 + l3 + l4 + l5)
    (hx : l0 * q0.1 = l1 * q1.1 + l2 * q2.1 + l3 * q3.1 + l4 * q4.1 + l5 * q5.1)
    (hy : l0 * q0.2.1 = l1 * q1.2.1 + l2 * q2.2.1 + l3 * q3.2.1 + l4 * q4.2.1 + l5 * q5.2.1)
    (hz : l0 * q0.2.2.1 = l1 * q1.2.2.1 + l2 * q2.2.2.1 + l3 * q3.2.2.1 + l4 * q4.2.2.1 + l5 * q5.2.2.1)
    (hw : l0 * q0.2.2.2 = l1 * q1.2.2.2 + l2 * q2.2.2.2 + l3 * q3.2.2.2 + l4 * q4.2.2.2 + l5 * q5.2.2.2) :
    False := by
  have h_dist_sum0 :
      l1 * distSq4F q0 q1 + l2 * distSq4F q0 q2 + l3 * distSq4F q0 q3 + l4 * distSq4F q0 q4 + l5 * distSq4F q0 q5 = 0 := by
    unfold onUnitSphere4 at hs0 hs1 hs2 hs3 hs4 hs5
    unfold distSq4F; clear hne1 hne2 hne3 hne4 hne5; grind
  have d1 := distSq4F_pos_of_ne hne1; have d2 := distSq4F_pos_of_ne hne2; have d3 := distSq4F_pos_of_ne hne3
  have d4 := distSq4F_pos_of_ne hne4; have d5 := distSq4F_pos_of_ne hne5
  clear hs0 hs1 hs2 hs3 hs4 hs5 hx hy hz hw hne1 hne2 hne3 hne4 hne5
  have t1 := mul_nonneg_F hl1 (show (0 : F) ≤ distSq4F q0 q1 by grind)
  have t2 := mul_nonneg_F hl2 (show (0 : F) ≤ distSq4F q0 q2 by grind)
  have t3 := mul_nonneg_F hl3 (show (0 : F) ≤ distSq4F q0 q3 by grind)
  have t4 := mul_nonneg_F hl4 (show (0 : F) ≤ distSq4F q0 q4 by grind)
  have t5 := mul_nonneg_F hl5 (show (0 : F) ≤ distSq4F q0 q5 by grind)
  by_cases c1 : (0 : F) < l1; · have := mul_pos_F c1 d1; grind
  · by_cases c2 : (0 : F) < l2; · have := mul_pos_F c2 d2; grind
    · by_cases c3 : (0 : F) < l3; · have := mul_pos_F c3 d3; grind
      · by_cases c4 : (0 : F) < l4; · have := mul_pos_F c4 d4; grind
        · have c5 : (0 : F) < l5 := by grind
          have := mul_pos_F c5 d5; grind

/-- 单个球冠在仿射依赖向量 `w` 的正支撑集 `S_+ = {w_i > 0}` 上不可能被精确切出！ -/
theorem cap_cannot_cut_pos_support6 {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (Q : Fin 6 → F × F × F × F) (w : Fin 6 → F) (C : SphericalCap4 F)
    (i_pos : Fin 6) (hi_pos : (0 : F) < w i_pos)
    (hw1 : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 0)
    (hwx : w 0 * (Q 0).1 + w 1 * (Q 1).1 + w 2 * (Q 2).1 + w 3 * (Q 3).1 + w 4 * (Q 4).1 + w 5 * (Q 5).1 = 0)
    (hwy : w 0 * (Q 0).2.1 + w 1 * (Q 1).2.1 + w 2 * (Q 2).2.1 + w 3 * (Q 3).2.1 + w 4 * (Q 4).2.1 + w 5 * (Q 5).2.1 = 0)
    (hwz : w 0 * (Q 0).2.2.1 + w 1 * (Q 1).2.2.1 + w 2 * (Q 2).2.2.1 + w 3 * (Q 3).2.2.1 + w 4 * (Q 4).2.2.1 + w 5 * (Q 5).2.2.1 = 0)
    (hww : w 0 * (Q 0).2.2.2 + w 1 * (Q 1).2.2.2 + w 2 * (Q 2).2.2.2 + w 3 * (Q 3).2.2.2 + w 4 * (Q 4).2.2.2 + w 5 * (Q 5).2.2.2 = 0)
    (hC : ∀ i : Fin 6, C.contains (Q i) ↔ decide ((0 : F) < w i) = true) :
    False := by
  let L (q : F × F × F × F) : F := C.ax * q.1 + C.ay * q.2.1 + C.az * q.2.2.1 + C.aw * q.2.2.2 - C.thresh
  have h_sum0 :
      w 0 * L (Q 0) + w 1 * L (Q 1) + w 2 * L (Q 2) + w 3 * L (Q 3) + w 4 * L (Q 4) + w 5 * L (Q 5) = 0 := by
    dsimp [L]; clear hC; grind
  have h_term : ∀ i : Fin 6, (0 : F) ≤ w i * L (Q i) ∧ ((0 : F) < w i → (0 : F) < w i * L (Q i)) := by
    intro i
    by_cases hp : (0 : F) < w i
    · have hin : C.contains (Q i) := (hC i).mpr (decide_eq_true hp)
      have hL : (0 : F) < L (Q i) := by unfold SphericalCap4.contains at hin; dsimp [L]; clear hC; grind
      have hmul := mul_pos_F hp hL
      exact ⟨by clear hC; grind, fun _ => hmul⟩
    · have hout : ¬ C.contains (Q i) := fun hc => hp (of_decide_eq_true ((hC i).mp hc))
      have hL : L (Q i) ≤ 0 := by unfold SphericalCap4.contains at hout; dsimp [L]; clear hC; grind
      have hmul := mul_nonneg_F (show (0 : F) ≤ -w i by clear hC; grind) (show (0 : F) ≤ -L (Q i) by clear hC; grind)
      exact ⟨by clear hC; grind, fun h => False.elim (hp h)⟩
  have t0 := (h_term 0).1; have t1 := (h_term 1).1; have t2 := (h_term 2).1
  have t3 := (h_term 3).1; have t4 := (h_term 4).1; have t5 := (h_term 5).1
  have tp := (h_term i_pos).2 hi_pos
  obtain ⟨np0, np1, np2, np3, np4, np5⟩ := nonneg6_sum0_all_le0_F t0 t1 t2 t3 t4 t5 h_sum0
  clear hC h_term
  revert tp hi_pos i_pos
  apply fin6_elim
  · intro _ tp; exact np0 tp
  · intro _ tp; exact np1 tp
  · intro _ tp; exact np2 tp
  · intro _ tp; exact np3 tp
  · intro _ tp; exact np4 tp
  · intro _ tp; exact np5 tp

/-- **定理 32.4(4a) 无参数全称不可实现侧**：
    单位球面 `S³(F)` 上**任意** 6 个点（含重合点与退化点！）绝不可能由开球冠同时切出 `E_25` 的全部 25 条超边！ -/
theorem universal_no_6pts_on_S3_realizes_E25F {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (Q : Fin 6 → F × F × F × F)
    (h_sphere : ∀ i : Fin 6, onUnitSphere4 (Q i)) :
    ¬ (∀ S : Fin 6 → Bool, isEdge25 S → ∃ C : SphericalCap4 F, ∀ i : Fin 6, C.contains (Q i) ↔ S i = true) := by
  intro h_real
  -- 若存在重合点 Q a = Q b (a ≠ b)，取第三点 c ∉ {a, b}，双元集 {a, c} ∈ E_25 直接矛盾！
  by_cases h_all_distinct : ∀ a b : Fin 6, a ≠ b → Q a ≠ Q b
  · -- 6 点两两互异：调用 5×6 构造性高斯消元！
    let A56 : Fin 5 → Fin 6 → F := fun r j =>
      match r.1 with
      | 0 => 1
      | 1 => (Q j).1
      | 2 => (Q j).2.1
      | 3 => (Q j).2.2.1
      | _ => (Q j).2.2.2
    obtain ⟨v, ⟨j_nz, hj_nz⟩, hv_ker⟩ := exists_nonzero_kernel_vec (F := F) 5 6 (by omega) A56
    have hv1 : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 = 0 := by have h := hv_ker ⟨0, by omega⟩; simp only [finSum, A56] at h; grind
    have hvx : v 0 * (Q 0).1 + v 1 * (Q 1).1 + v 2 * (Q 2).1 + v 3 * (Q 3).1 + v 4 * (Q 4).1 + v 5 * (Q 5).1 = 0 := by
      have h := hv_ker ⟨1, by omega⟩; simp only [finSum, A56] at h; grind
    have hvy : v 0 * (Q 0).2.1 + v 1 * (Q 1).2.1 + v 2 * (Q 2).2.1 + v 3 * (Q 3).2.1 + v 4 * (Q 4).2.1 + v 5 * (Q 5).2.1 = 0 := by
      have h := hv_ker ⟨2, by omega⟩; simp only [finSum, A56] at h; grind
    have hvz : v 0 * (Q 0).2.2.1 + v 1 * (Q 1).2.2.1 + v 2 * (Q 2).2.2.1 + v 3 * (Q 3).2.2.1 + v 4 * (Q 4).2.2.1 + v 5 * (Q 5).2.2.1 = 0 := by
      have h := hv_ker ⟨3, by omega⟩; simp only [finSum, A56] at h; grind
    have hvw : v 0 * (Q 0).2.2.2 + v 1 * (Q 1).2.2.2 + v 2 * (Q 2).2.2.2 + v 3 * (Q 3).2.2.2 + v 4 * (Q 4).2.2.2 + v 5 * (Q 5).2.2.2 = 0 := by
      have h := hv_ker ⟨4, by omega⟩; simp only [finSum, A56] at h; grind
    let Spos : Fin 6 → Bool := fun i => decide ((0 : F) < v i)
    let Sneg : Fin 6 → Bool := fun i => decide ((0 : F) < -(v i))
    -- 任何符号翻转 w ∈ {v, -v} 的正支撑个数绝不可能为 0，也绝不可能为 1（由球面极点引理！）
    have h_not_0_or_1 : ∀ sgn : F, (sgn = 1 ∨ sgn = -1) →
        let S : Fin 6 → Bool := fun i => decide ((0 : F) < sgn * v i)
        2 ≤ countTrue6 S := by
      intro sgn hsgn S
      have h_ex_pos : ∃ i0 : Fin 6, (0 : F) < sgn * v i0 := Classical.byContradiction fun h_no => by
        have l0 : sgn * v 0 ≤ 0 := Classical.byContradiction fun h => h_no ⟨0, by clear hv_ker h_real h_all_distinct h_sphere; grind⟩
        have l1 : sgn * v 1 ≤ 0 := Classical.byContradiction fun h => h_no ⟨1, by clear hv_ker h_real h_all_distinct h_sphere; grind⟩
        have l2 : sgn * v 2 ≤ 0 := Classical.byContradiction fun h => h_no ⟨2, by clear hv_ker h_real h_all_distinct h_sphere; grind⟩
        have l3 : sgn * v 3 ≤ 0 := Classical.byContradiction fun h => h_no ⟨3, by clear hv_ker h_real h_all_distinct h_sphere; grind⟩
        have l4 : sgn * v 4 ≤ 0 := Classical.byContradiction fun h => h_no ⟨4, by clear hv_ker h_real h_all_distinct h_sphere; grind⟩
        have l5 : sgn * v 5 ≤ 0 := Classical.byContradiction fun h => h_no ⟨5, by clear hv_ker h_real h_all_distinct h_sphere; grind⟩
        have hsgn_ne : sgn ≠ 0 := by
          have : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
          clear hv_ker h_real h_all_distinct h_sphere hj_nz; rcases hsgn with rfl | rfl <;> grind
        have h_ssum : sgn * v 0 + sgn * v 1 + sgn * v 2 + sgn * v 3 + sgn * v 4 + sgn * v 5 = 0 := by
          clear hv_ker h_real h_all_distinct h_sphere hj_nz; grind
        obtain ⟨es0, es1, es2, es3, es4, es5⟩ := nonpos6_sum0_eq0_F l0 l1 l2 l3 l4 l5 h_ssum
        have z0 : v 0 = 0 := mul_eq_zero_of_ne_zero_F hsgn_ne es0
        have z1 : v 1 = 0 := mul_eq_zero_of_ne_zero_F hsgn_ne es1
        have z2 : v 2 = 0 := mul_eq_zero_of_ne_zero_F hsgn_ne es2
        have z3 : v 3 = 0 := mul_eq_zero_of_ne_zero_F hsgn_ne es3
        have z4 : v 4 = 0 := mul_eq_zero_of_ne_zero_F hsgn_ne es4
        have z5 : v 5 = 0 := mul_eq_zero_of_ne_zero_F hsgn_ne es5
        clear hv_ker h_real h_all_distinct h_sphere
        revert hj_nz j_nz; apply fin6_elim <;> (intro hj; simp [*] at hj)
      obtain ⟨i_p, hi_p⟩ := h_ex_pos
      have h_ge1 : 1 ≤ countTrue6 S := countTrue6_ge1_of_true S i_p (decide_eq_true hi_p)
      by_cases h_eq1 : countTrue6 S = 1
      · exfalso
        -- 恰有一个 i_p 使 sgn * v i_p > 0，其余 5 个均满足 -(sgn * v j) ≥ 0！代入 sphere_4d_no_singleton_in_coneF！
        have h_others_nonpos : ∀ j : Fin 6, j ≠ i_p → sgn * v j ≤ 0 := by
          intro j hne
          exact Classical.byContradiction fun hgt =>
            hne (countTrue6_eq1_unique S i_p j h_eq1 (decide_eq_true hi_p)
              (decide_eq_true (by clear hv_ker h_real h_all_distinct h_sphere hj_nz; grind)))
        have e1 := fin6_sum_split_skipFin i_p (fun idx => sgn * v idx)
        have ex := fin6_sum_split_skipFin i_p (fun idx => (sgn * v idx) * (Q idx).1)
        have ey := fin6_sum_split_skipFin i_p (fun idx => (sgn * v idx) * (Q idx).2.1)
        have ez := fin6_sum_split_skipFin i_p (fun idx => (sgn * v idx) * (Q idx).2.2.1)
        have ew := fin6_sum_split_skipFin i_p (fun idx => (sgn * v idx) * (Q idx).2.2.2)
        have nr0 := h_others_nonpos (skipFin i_p 0) (skipFin_ne i_p 0)
        have nr1 := h_others_nonpos (skipFin i_p 1) (skipFin_ne i_p 1)
        have nr2 := h_others_nonpos (skipFin i_p 2) (skipFin_ne i_p 2)
        have nr3 := h_others_nonpos (skipFin i_p 3) (skipFin_ne i_p 3)
        have nr4 := h_others_nonpos (skipFin i_p 4) (skipFin_ne i_p 4)
        exact sphere_4d_no_singleton_in_coneF
          (Q i_p) (Q (skipFin i_p 0)) (Q (skipFin i_p 1)) (Q (skipFin i_p 2)) (Q (skipFin i_p 3)) (Q (skipFin i_p 4))
          (sgn * v i_p) (-(sgn * v (skipFin i_p 0))) (-(sgn * v (skipFin i_p 1)))
          (-(sgn * v (skipFin i_p 2))) (-(sgn * v (skipFin i_p 3))) (-(sgn * v (skipFin i_p 4)))
          hi_p
          (neg_nonneg_of_nonpos_F nr0)
          (neg_nonneg_of_nonpos_F nr1)
          (neg_nonneg_of_nonpos_F nr2)
          (neg_nonneg_of_nonpos_F nr3)
          (neg_nonneg_of_nonpos_F nr4)
          (h_all_distinct _ _ (Ne.symm (skipFin_ne i_p 0)))
          (h_all_distinct _ _ (Ne.symm (skipFin_ne i_p 1)))
          (h_all_distinct _ _ (Ne.symm (skipFin_ne i_p 2)))
          (h_all_distinct _ _ (Ne.symm (skipFin_ne i_p 3)))
          (h_all_distinct _ _ (Ne.symm (skipFin_ne i_p 4)))
          (h_sphere i_p) (h_sphere (skipFin i_p 0)) (h_sphere (skipFin i_p 1))
          (h_sphere (skipFin i_p 2)) (h_sphere (skipFin i_p 3)) (h_sphere (skipFin i_p 4))
          (cone6_eq_of_split_F hv1 e1)
          (cone6_weq_of_split_F hvx ex)
          (cone6_weq_of_split_F hvy ey)
          (cone6_weq_of_split_F hvz ez)
          (cone6_weq_of_split_F hvw ew)
      · omega
    have h_pos_ge2 : 2 ≤ countTrue6 Spos := by
      have h := h_not_0_or_1 1 (Or.inl rfl)
      have heq : (fun i => decide ((0 : F) < 1 * v i)) = Spos := by
        funext i; dsimp [Spos]; rw [one_mul_F_helper]
      rw [heq] at h; exact h
    have h_neg_ge2 : 2 ≤ countTrue6 Sneg := by
      have h := h_not_0_or_1 (-1) (Or.inr rfl)
      have heq : (fun i => decide ((0 : F) < (-1) * v i)) = Sneg := by
        funext i; dsimp [Sneg]; rw [neg_one_mul_F]
      rw [heq] at h; exact h
    -- Spos 与 Sneg 处处互斥，故 countTrue6 Spos + countTrue6 Sneg ≤ 6！
    have h_disj : ∀ i : Fin 6, ¬ (Spos i = true ∧ Sneg i = true) := by
      intro i ⟨hp, hn⟩
      have p1 := of_decide_eq_true hp; have n1 := of_decide_eq_true hn
      clear hv_ker h_real h_all_distinct h_sphere h_not_0_or_1; grind
    have h_tot_le6 : countTrue6 Spos + countTrue6 Sneg ≤ 6 := by
      have h_pair : ∀ i : Fin 6, (if Spos i then 1 else 0) + (if Sneg i then 1 else 0) ≤ 1 := by
        intro i; have di := h_disj i; cases hp : Spos i <;> cases hn : Sneg i <;> simp_all
      have p0 := h_pair 0; have p1 := h_pair 1; have p2 := h_pair 2
      have p3 := h_pair 3; have p4 := h_pair 4; have p5 := h_pair 5
      dsimp [countTrue6]; omega
    -- 由此必有 Spos ∈ E_25 或 Sneg ∈ E_25！
    have h_either_in_E25 : isEdge25 Spos ∨ isEdge25 Sneg := by
      unfold isEdge25
      by_cases hp2 : countTrue6 Spos = 2
      · exact Or.inl (Or.inl hp2)
      · by_cases hn2 : countTrue6 Sneg = 2
        · exact Or.inr (Or.inl hn2)
        · have hp3 : countTrue6 Spos = 3 := by omega
          have hn3 : countTrue6 Sneg = 3 := by omega
          cases h5p : Spos 5
          · exact Or.inl (Or.inr ⟨hp3, rfl⟩)
          · have h5n : Sneg 5 = false := by
              cases h5n' : Sneg 5
              · rfl
              · exact False.elim (h_disj 5 ⟨h5p, h5n'⟩)
            exact Or.inr (Or.inr ⟨hn3, h5n⟩)
    -- 提取正点见证辅助函数
    have h_get_pos : ∀ S : Fin 6 → Bool, 2 ≤ countTrue6 S → ∃ i : Fin 6, S i = true := by
      intro S h2; dsimp [countTrue6] at h2
      cases h0 : S 0 <;> cases h1 : S 1 <;> cases h2' : S 2 <;> cases h3 : S 3 <;> cases h4 : S 4 <;> cases h5 : S 5
      all_goals (simp [h0, h1, h2', h3, h4, h5] at h2)
      all_goals (first | exact ⟨0, h0⟩ | exact ⟨1, h1⟩ | exact ⟨2, h2'⟩ | exact ⟨3, h3⟩ | exact ⟨4, h4⟩ | exact ⟨5, h5⟩)
    rcases h_either_in_E25 with h_pos_in | h_neg_in
    · obtain ⟨C, hC⟩ := h_real Spos h_pos_in
      obtain ⟨ip, hip⟩ := h_get_pos Spos h_pos_ge2
      exact cap_cannot_cut_pos_support6 Q v C ip (of_decide_eq_true hip) hv1 hvx hvy hvz hvw hC
    · obtain ⟨C, hC⟩ := h_real Sneg h_neg_in
      obtain ⟨ip, hip⟩ := h_get_pos Sneg h_neg_ge2
      exact cap_cannot_cut_pos_support6 Q (fun i => -(v i)) C ip (of_decide_eq_true hip)
        (by clear hv_ker h_real h_all_distinct h_sphere h_not_0_or_1 hC; grind)
        (by clear hv_ker h_real h_all_distinct h_sphere h_not_0_or_1 hC; grind)
        (by clear hv_ker h_real h_all_distinct h_sphere h_not_0_or_1 hC; grind)
        (by clear hv_ker h_real h_all_distinct h_sphere h_not_0_or_1 hC; grind)
        (by clear hv_ker h_real h_all_distinct h_sphere h_not_0_or_1 hC; grind)
        hC
  · -- 存在一对重合点 a ≠ b, Q a = Q b：取第三点 c ∉ {a, b}，则 {a, c} ∈ E_25 不可实现！
    have h_dup : ∃ a b : Fin 6, a ≠ b ∧ Q a = Q b :=
      Classical.byContradiction fun h_nd =>
        h_all_distinct (fun a b hne heq => h_nd ⟨a, b, hne, heq⟩)
    obtain ⟨a, b, hab, hQab⟩ := h_dup
    obtain ⟨c, hca, hcb⟩ := exists_third_fin6 a b hab
    let S2 : Fin 6 → Bool := fun i => decide (i = a ∨ i = c)
    have hS2_in : isEdge25 S2 := pair_isEdge25 a b c hab hca hcb
    obtain ⟨C, hC⟩ := h_real S2 hS2_in
    have ha_in : C.contains (Q a) := (hC a).mpr (by dsimp [S2]; simp)
    rw [hQab] at ha_in
    have hb_true : S2 b = true := (hC b).mp ha_in
    have hb_or : b = a ∨ b = c := of_decide_eq_true hb_true
    rcases hb_or with rfl | rfl
    · exact hab rfl
    · exact hcb rfl

/-- **定理 32.4(4b) 连续空间正面实现侧（4 行闭合代数公式！）**：
    `F⁴` 中 4-维单纯形 + 重心 6 点由四维开半空间 `100%` 精确实现 `E_25` 全部 25 条超边！ -/
theorem exists_6pts_in_F4_realizing_E25_by_halfspacesF {F : Type}
    [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] :
    ∃ Q : Fin 6 → F × F × F × F,
      ∀ S : Fin 6 → Bool, isEdge25 S →
        ∃ H : SphericalCap4 F, ∀ i : Fin 6, H.contains (Q i) ↔ S i = true := by
  have h1_pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  let Q : Fin 6 → F × F × F × F :=
    tuple6 (5, 0, 0, 0) (0, 5, 0, 0) (0, 0, 5, 0) (0, 0, 0, 5) (0, 0, 0, 0) (1, 1, 1, 1)
  refine ⟨Q, fun S hE25 => ?_⟩
  let thresh : F := if S 4 then -5 else 0
  let coeff (b : Bool) : F :=
    if S 4 then
      if S 5 then -1
      else (if b then 1 else -10)
    else
      if S 5 then (if b then 10 else -1)
      else (if b then 1 else -10)
  refine ⟨{ ax := coeff (S 0), ay := coeff (S 1), az := coeff (S 2), aw := coeff (S 3), thresh := thresh }, ?_⟩
  unfold isEdge25 countTrue6 at hE25
  -- 先按 S 0..S 5 的 64 种布尔组合剪除 39 种非法情形，仅在 25 条合法边上逐点检验不等式
  intro i
  unfold SphericalCap4.contains
  cases h0 : S 0 <;> cases h1 : S 1 <;> cases h2 : S 2 <;> cases h3 : S 3 <;> cases h4 : S 4 <;> cases h5 : S 5
  all_goals (simp [h0, h1, h2, h3, h4, h5] at hE25)
  all_goals (
    revert i; apply fin6_elim <;>
      (simp only [Q, tuple6_0, tuple6_1, tuple6_2, tuple6_3, tuple6_4, tuple6_5];
       dsimp [coeff, thresh]; simp [h0, h1, h2, h3, h4, h5]; grind))

end EpsNets3D
