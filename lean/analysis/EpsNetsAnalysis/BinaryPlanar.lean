module

public import EpsNetsAnalysis.BinaryMargins

@[expose] public section

namespace EpsNets3D.BinaryGrid
noncomputable section
open scoped Classical
open Finset

structure Triangle where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b

def Triangle.contains (T : Triangle) (p : ℝ × ℝ) : Prop :=
  0 < p.1 ∧ p.1 < T.a ∧ 0 < p.2 ∧ p.2 < T.b ∧ 1 < p.1/T.a + p.2/T.b

def Triangle.trimmed (T : {T : Triangle // 1 ≤ T.a ∧ T.a < 2}) (p : ℝ × ℝ) : Prop :=
  0 < p.1 ∧ p.1 < T.val.a ∧ 0 < p.2 ∧ 4*p.2 ≤ T.val.b ∧ 1 < p.1/T.val.a + p.2/T.val.b

def trianglePoint (d : ℕ) (r : Label) := (X d r,Y d r)
def ellipsePoint (d : ℕ) (r : Label) := (X d r,Y d r ^ 2)

def testTriangle (d : ℕ) (q : Cell) : Triangle :=
  ⟨A d q.1, B d q.2, lt_of_lt_of_le zero_lt_one (A_range d q.1).1, B_pos _ _⟩

theorem triangle_iff {d : ℕ} {r : Label} {q : Cell} (hr : r ∈ labels d) (hq : q ∈ cells d) :
    ((testTriangle d q).contains (trianglePoint d r) ↔ hit d q r) ∧
    (Triangle.trimmed ⟨testTriangle d q,A_range d q.1⟩ (trianglePoint d r) ↔ hit d q r) := by
  let a := A d q.1
  let b := B d q.2
  let x := X d r
  let y := Y d r
  have ha : 1 ≤ a ∧ a < 2 := A_range _ _
  have ha' : 0 < a := by linarith
  have hb : 0 < b := B_pos _ _
  have hx : 0 < x := by dsimp [x]; linarith [(X_range d r).1]
  have hy : 0 < y := Y_pos _ _
  have h : 0 < y/b := by positivity
  have diag : 1 < x/a + y/b ↔ a-x < a*(y/b) := by
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ ha']
    constructor <;> intro h' <;> linarith
  have fwd : hit d q r → x < a ∧ 4*y < b ∧ 1 < x/a + y/b := by
    intro hh
    have hh' : 0 < a-x ∧ a-x ≤ y/b/2 ∧ 4*(y/b) < 1 := (margins hr hq).1 hh
    refine ⟨by linarith,?_,diag.mpr ?_⟩
    · have e := hh'.2.2
      rw [← mul_div_assoc,div_lt_iff₀ hb] at e
      linarith
    · nlinarith [mul_le_mul_of_nonneg_right ha.1 h.le]
  have rev : x < a → y < b → 1 < x/a + y/b → hit d q r := by
    intro ex ey ez
    have ed := diag.mp ez
    by_contra miss
    have out : 2 ≤ y/b ∨ a-x ≤ -(2*(y/b)) ∨ 2*(y/b) ≤ a-x := (margins hr hq).2 miss
    rcases out with e|e|e
    · rw [le_div_iff₀ hb] at e; linarith
    · linarith
    · linarith [mul_lt_mul_of_pos_right ha.2 h]
  constructor
  · exact ⟨fun z => rev z.2.1 z.2.2.2.1 z.2.2.2.2,fun hh =>
      ⟨hx,(fwd hh).1,hy,show y < b by linarith [(fwd hh).2.1],(fwd hh).2.2⟩⟩
  · exact ⟨fun z => rev z.2.1 (by have : 4*y ≤ b := z.2.2.2.1; linarith) z.2.2.2.2,fun hh =>
      ⟨hx,(fwd hh).1,hy,(fwd hh).2.1.le,(fwd hh).2.2⟩⟩

theorem triangle_rep (d : ℕ) : Represents Triangle.contains d (trianglePoint d) :=
  fun q hq => ⟨testTriangle d q,fun _ hr => (triangle_iff hr hq).1⟩

theorem trimmed_rep (d : ℕ) : Represents Triangle.trimmed d (trianglePoint d) :=
  fun q hq => ⟨⟨testTriangle d q,A_range d q.1⟩,fun _ hr => (triangle_iff hr hq).2⟩

def V (d t : ℕ) := B d t ^ 2
def v (d t : ℕ) := 1 / V d t

theorem V_one (d t : ℕ) : 1 ≤ V d t := one_le_pow₀ (B_one _ _)
theorem v_range (d t : ℕ) : 0 < v d t ∧ v d t ≤ 1 := by
  have h := V_one d t
  exact ⟨one_div_pos.mpr (by linarith),one_div_le_one_div_of_le zero_lt_one h |>.trans (by norm_num)⟩

/-- 水平半轴为一，纵半轴等于中心高度，故与横轴相切。 -/
def tangentEllipse (a b : ℝ) (hb : 0 < b) : ContinuousAxisEllipse2 ℝ :=
  ⟨1,(1/b)^2,a,b,1,by norm_num,by positivity,by norm_num⟩

def testEllipse (d : ℕ) (q : Cell) :=
  tangentEllipse (A d q.1) (V d q.2) (zero_lt_one.trans_le (V_one _ _))

def disc (a b x y : ℝ) := (x-a)^2 + b^2*y^2 - 2*b*y

theorem tangent_iff {a b x y : ℝ} (hb : 0 < b) :
    (tangentEllipse a b hb).contains (x,y) ↔ disc a (1/b) x y < 0 := by
  simp only [ContinuousAxisEllipse2.contains,tangentEllipse,disc]
  field_simp
  constructor <;> intro h <;> linarith

theorem disc_eq (d : ℕ) (q : Cell) (r : Label) :
    disc (A d q.1) (v d q.2) (X d r) (Y d r ^ 2) =
    (A d q.1-X d r)^2 + (Y d r/B d q.2)^4 - 2*(Y d r/B d q.2)^2 := by
  unfold disc v V
  rw [div_pow,div_pow]
  ring

private theorem signs {Δ h : ℝ} (hp : 0 < h)
    (hi : 0 < Δ ∧ Δ ≤ h/2 ∧ 4*h < 1) :
    Δ^2 + h^4 - 2*h^2 < -(h^2/2) := by
  have e : h^2 < 1 := by nlinarith [hi.2.2]
  have e' := mul_lt_mul_of_pos_right e (sq_pos_of_pos hp)
  nlinarith [sq_nonneg h,hi.1,hi.2.1,mul_self_le_mul_self hi.1.le hi.2.1]

private theorem outside {Δ h : ℝ} (hp : 0 < h)
    (ho : 2 ≤ h ∨ Δ ≤ -(2*h) ∨ 2*h ≤ Δ) :
    0 < Δ^2 + h^4 - 2*h^2 := by
  have h2 := sq_pos_of_pos hp
  have h4 := sq_nonneg (h^2)
  rcases ho with e|e|e
  · have f : 2 < h^2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right f h2,sq_nonneg Δ]
  · nlinarith [mul_self_le_mul_self (show 0 ≤ 2*h by positivity) (show 2*h ≤ -Δ by linarith)]
  · nlinarith [mul_self_le_mul_self (show 0 ≤ 2*h by positivity) e]

theorem ellipse_signs {d : ℕ} {r : Label} {q : Cell} (hr : r ∈ labels d) (hq : q ∈ cells d) :
    let D := disc (A d q.1) (v d q.2) (X d r) (Y d r ^ 2)
    (hit d q r → D < -((Y d r/B d q.2)^2/2)) ∧ (¬ hit d q r → 0 < D) := by
  have hp := div_pos (Y_pos d r) (B_pos d q.2)
  dsimp only
  rw [disc_eq]
  exact ⟨fun h => signs hp ((margins hr hq).1 h),fun h => outside hp ((margins hr hq).2 h)⟩

theorem ellipse_iff {d : ℕ} {r : Label} {q : Cell} (hr : r ∈ labels d) (hq : q ∈ cells d) :
    (testEllipse d q).contains (ellipsePoint d r) ↔ hit d q r := by
  unfold testEllipse ellipsePoint
  rw [tangent_iff]
  have h := ellipse_signs hr hq
  exact ⟨fun e => by_contra fun hn => (h.2 hn).not_ge e.le,
    fun e => (h.1 e).trans_le (neg_nonpos.mpr (by positivity))⟩

theorem ellipse_rep (d : ℕ) : Represents ContinuousAxisEllipse2.contains d (ellipsePoint d) :=
  fun q hq => ⟨testEllipse d q,fun _ hr => ellipse_iff hr hq⟩

end
end EpsNets3D.BinaryGrid
