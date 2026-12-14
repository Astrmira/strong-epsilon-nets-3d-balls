module

public import EpsNetsAnalysis.Transversals.Profile.Fraction
public import EpsNetsAnalysis.Transversals.Omit.Plane

@[expose] public section

namespace EpsNets3D.Transversals.Profile
noncomputable section
open scoped Classical
open Finset


open Real Grid Shallow
variable {α ρ : Type} {R : ρ → α → Prop} {N d r : ℕ} {t x y z : ℝ}

abbrev Pt (d : ℕ) := Fin d → ℝ
def sqDist (x y : Pt d) := ∑ i, (x i-y i)^2
def normSq (x : Pt d) := ∑ i, (x i)^2

structure Plane (d : ℕ) where
  w : Pt d
  bias : ℝ
  closed : Bool

structure Ball (d : ℕ) where
  c : Pt d
  rad2 : ℝ
  pos : 0 < rad2
  closed : Bool

def affine (q : Plane d) (p : Pt d) :=
  0 < q.bias + ∑ i, p i*q.w i ∨ (q.closed = true ∧ q.bias + ∑ i, p i*q.w i = 0)

def contains (q : Ball d) (p : Pt d) :=
  sqDist p q.c < q.rad2 ∨ (q.closed = true ∧ sqDist p q.c = q.rad2)

def unit (q : {q : Ball d // q.rad2 = 1 ∧ contains q 0}) (p : Pt d) := contains q.val p
def openUnit (q : {q : Ball d // q.rad2 = 1 ∧ contains q 0 ∧ q.closed = false})
    (p : Pt d) := contains q.val p

theorem plane_lift (d : ℕ) : Lifted (affine (d:=d)) d := by
  refine ⟨row, param 1 0,row_one,fun q => ⟨param q.bias q.w,q.closed,?_⟩⟩
  intro i
  rw [row_apply]
  rfl

theorem norm_expand (p c : Pt d) :
    sqDist p c = normSq p+normSq c-∑ i, p i*(2*c i) := by
  unfold sqDist normSq
  rw [←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem parabola (q : Ball d) (p : Pt d) :
    row (param (normSq p) p) (param (q.rad2-normSq q.c)
      (param (-1) (fun i => 2*q.c i))) = q.rad2 - sqDist p q.c := by
  rw [row_apply,Fin.sum_univ_succ,norm_expand]
  simp only [param,Fin.cons_zero,Fin.cons_succ]
  ring

theorem ball_lift (d : ℕ) : Lifted (contains (d:=d)) (d+1) := by
  refine ⟨fun p => row (param (normSq p) p),param 1 0,fun _ => row_one _,
    fun q => ⟨param (q.rad2-normSq q.c) (param (-1) (fun i => 2*q.c i)),q.closed,?_⟩⟩
  intro p
  rw [parabola,sub_pos,sub_eq_zero,eq_comm (a:=q.rad2)]
  rfl

theorem unit_lift (d : ℕ) : Lifted (unit (d:=d)) (d+1) :=
  Omit.sublift (ball_lift d) (fun q : {q : Ball d // q.rad2 = 1 ∧ contains q 0} => q.val)

theorem open_unit_lift (d : ℕ) : Lifted (openUnit (d:=d)) (d+1) :=
  Omit.sublift (ball_lift d)
    (fun q : {q : Ball d // q.rad2 = 1 ∧ contains q 0 ∧ q.closed = false} => q.val)

end
end EpsNets3D.Transversals.Profile
