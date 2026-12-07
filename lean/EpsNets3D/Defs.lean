/-
  笔记 32 / 第一篇独立论文 Lean 4 形式化基础模块：`EpsNets3D.Defs`
  定义：
  1. 任意线性有序域 `OrderedField F`（涵盖有理数域 ℚ 与实数域 ℝ，零外部依赖）；
  2. 二维/三维连续空间中的开圆盘、开轴平行椭圆、c-胖椭圆、三维有界开球与 S³ 开球冠；
  3. 整数缩放见证球 `ScaledBall3`、平衡二叉搜索集合 `NatBST`、带单位传播与不交边打包剪枝的
     分支定界横截下界证明树 `HittingTree`，以及有界开球 Farkas-抛物面 Radon 阻碍核 `RadonCoreCert`。
-/
module

@[expose] public section

namespace EpsNets3D

/-- 三维整数格点坐标 (x, y, z) ∈ ℤ³ -/
abbrev IntPt3 := Int × Int × Int

/-- 二维整数格点坐标 (x, y) ∈ ℤ² -/
abbrev IntPt2 := Int × Int

/-- 缩放有理三维开球 (D, Cx, Cy, Cz, M)：表示实球心 c = (Cx/D, Cy/D, Cz/D) ∈ F³，半径平方 R² = M / D² > 0 -/
abbrev ScaledBall3 := Int × Int × Int × Int × Int

/-- 有界开球 Farkas-抛物面不可分阻碍核：(内侧正整数权重表 [(u, λ_u)], 外侧正整数权重表 [(v, μ_v)]) -/
abbrev RadonCoreCert := List (Nat × Nat) × List (Nat × Nat)

/-- 点集子集迹（顶点下标列表）的字典序严格比较（用于平衡二叉查找树路由，健全性证明完全不依赖有序性不变量！） -/
def lexLtList : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true
    else if b < a then false
    else lexLtList as bs

/-- 见证球迹（关联缩放整数球参数与精确切出的顶点下标列表）平衡二叉搜索树 -/
inductive TraceBST where
  | empty : TraceBST
  | node (trace : List Nat) (ball : ScaledBall3) (left : TraceBST) (right : TraceBST)
  deriving Repr

/-- 在 `TraceBST` 中按字典序 O(log M) 检索指定顶点子集迹 `tr` 是否存在 -/
def TraceBST.contains (t : TraceBST) (tr : List Nat) : Bool :=
  match t with
  | .empty => false
  | .node v _ l r =>
    if tr == v then true
    else if lexLtList tr v then l.contains tr
    else r.contains tr

/-- 对 `TraceBST` 中存储的每一对 `(trace, ball)` 逐一核验谓词 `P`（全树仅遍历一次，共 M 步） -/
def TraceBST.allValid (t : TraceBST) (P : List Nat → ScaledBall3 → Bool) : Bool :=
  match t with
  | .empty => true
  | .node v b l r => P v b && l.allValid P && r.allValid P

/-- 分支定界横截数下界证明树（仅含 3 个极简构造子：单边矛盾叶、不交边打包剪枝叶、顶点二分分支；
    单位传播自动编码为 `branch v child (.leaf forcedTrace)`，使健全性证明极度精简且零位运算依赖！） -/
inductive HittingTree where
  | leaf (trace : List Nat) : HittingTree
  | pack (traces : List (List Nat)) : HittingTree
  | branch (v : Nat) (ifTaken : HittingTree) (ifSkipped : HittingTree) : HittingTree
  deriving Repr

/-- 任意线性有序域公理类（实数域 ℝ 与有理数域 ℚ 均满足本公理类；用于在不引入重型外部依赖的前提下
    直接在连续空间 F² / F³ / F⁴ 上陈述并机器证明几何不可分与横截定理） -/
class OrderedField (F : Type) extends Add F, Sub F, Mul F, Neg F, Div F, LT F, LE F where
  zero : F
  one : F
  ofInt : Int → F
  -- 加法交换群公理
  add_assoc : ∀ a b c : F, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : F, a + b = b + a
  zero_add : ∀ a : F, zero + a = a
  add_zero : ∀ a : F, a + zero = a
  add_neg_cancel : ∀ a : F, a + (-a) = zero
  sub_eq_add_neg : ∀ a b : F, a - b = a + (-b)
  -- 乘法交换幺半群与分配律
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : F, a * b = b * a
  one_mul : ∀ a : F, one * a = a
  mul_one : ∀ a : F, a * one = a
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : F, (a + b) * c = a * c + b * c
  div_mul_cancel : ∀ a b : F, lt zero b → (a / b) * b = a
  -- 整数环同态公理
  ofInt_zero : ofInt 0 = zero
  ofInt_one : ofInt 1 = one
  ofInt_add : ∀ x y : Int, ofInt (x + y) = ofInt x + ofInt y
  ofInt_neg : ∀ x : Int, ofInt (-x) = -(ofInt x)
  ofInt_sub : ∀ x y : Int, ofInt (x - y) = ofInt x - ofInt y
  ofInt_mul : ∀ x y : Int, ofInt (x * y) = ofInt x * ofInt y
  ofInt_lt : ∀ x y : Int, x < y ↔ lt (ofInt x) (ofInt y)
  ofInt_le : ∀ x y : Int, x ≤ y ↔ le (ofInt x) (ofInt y)
  -- 全序与有序环相容公理
  lt_irrefl : ∀ a : F, ¬ lt a a
  lt_trans : ∀ a b c : F, lt a b → lt b c → lt a c
  lt_of_lt_of_le : ∀ a b c : F, lt a b → le b c → lt a c
  lt_of_le_of_lt : ∀ a b c : F, le a b → lt b c → lt a c
  le_trans : ∀ a b c : F, le a b → le b c → le a c
  le_refl : ∀ a : F, le a a
  le_of_lt : ∀ a b : F, lt a b → le a b
  not_lt_iff_le : ∀ a b : F, (¬ lt a b) ↔ le b a
  add_lt_add_right : ∀ a b c : F, lt a b → lt (a + c) (b + c)
  add_le_add : ∀ a b c d : F, le a b → le c d → le (a + c) (b + d)
  add_lt_add_of_lt_of_le : ∀ a b c d : F, lt a b → le c d → lt (a + c) (b + d)
  mul_pos : ∀ a b : F, lt zero a → lt zero b → lt zero (a * b)
  mul_nonneg : ∀ a b : F, le zero a → le zero b → le zero (a * b)
  mul_lt_mul_of_pos_right : ∀ a b c : F, lt a b → lt zero c → lt (a * c) (b * c)

/-- 域元素平方缩写 -/
def sqF {F : Type} [Mul F] (x : F) : F := x * x

/-- 连续三维空间 F³ 中的有界开球结构（任意连续球心 (cx, cy, cz) ∈ F³ 与严格正半径平方 rSq > 0） -/
structure OpenBall3F (F : Type) [OrderedField F] where
  cx : F
  cy : F
  cz : F
  rSq : F
  rSq_pos : OrderedField.zero < rSq

/-- 连续三维点 (x, y, z) ∈ F³ 严格位于有界开球 B 内部 -/
def OpenBall3F.containsPt {F : Type} [OrderedField F] (B : OpenBall3F F) (p : F × F × F) : Prop :=
  sqF (p.1 - B.cx) + sqF (p.2.1 - B.cy) + sqF (p.2.2 - B.cz) < B.rSq

/-- 三维整数点 p ∈ ℤ³（嵌入 F³）严格位于连续有界开球 B 内部 -/
def OpenBall3F.containsIntPt {F : Type} [OrderedField F] (B : OpenBall3F F) (p : IntPt3) : Prop :=
  B.containsPt (OrderedField.ofInt p.1, OrderedField.ofInt p.2.1, OrderedField.ofInt p.2.2)

/-- 连续二维空间 F² 中的轴平行开椭圆：{ (x, y) | alpha*(x - x0)² + beta*(y - y0)² < rSq } (alpha > 0, beta > 0, rSq > 0) -/
structure OpenAxisEllipseF (F : Type) [OrderedField F] where
  alpha : F
  beta : F
  x0 : F
  y0 : F
  rSq : F
  alpha_pos : OrderedField.zero < alpha
  beta_pos : OrderedField.zero < beta
  rSq_pos : OrderedField.zero < rSq

/-- 二维点 p ∈ F² 严格位于轴平行开椭圆 E 内部 -/
def OpenAxisEllipseF.containsPt {F : Type} [OrderedField F] (E : OpenAxisEllipseF F) (p : F × F) : Prop :=
  E.alpha * sqF (p.1 - E.x0) + E.beta * sqF (p.2 - E.y0) < E.rSq

/-- 连续二维空间 F² 中的正圆盘（即 alpha = beta = 1 的开圆） -/
structure OpenDisk2F (F : Type) [OrderedField F] where
  cx : F
  cy : F
  rSq : F
  rSq_pos : OrderedField.zero < rSq

/-- 二维点 p ∈ F² 严格位于正圆盘 D 内部 -/
def OpenDisk2F.containsPt {F : Type} [OrderedField F] (D : OpenDisk2F F) (p : F × F) : Prop :=
  sqF (p.1 - D.cx) + sqF (p.2 - D.cy) < D.rSq

end EpsNets3D
