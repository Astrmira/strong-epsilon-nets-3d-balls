module

public import EpsNetsAnalysis.Transversals.Sphere.Hit

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

variable {A B : Type} {m k e : ℕ}

namespace Wire

open Filter Topology Real

namespace Sphere
open Profile
variable {d b : ℕ}

open Shallow

abbrev OpenCenter (d : ℕ) :=
  {B : Ball d // B.rad2 = 1 ∧ contains B 0 ∧ B.closed = false}

theorem base_tables (h : 0 < b) : Implements (openUnit (d:=2*b+1)) b := by
  intro A I J _ _ _ G l j z
  obtain ⟨c,u⟩ := l.code
  have w := eventually_all.mpr fun a : Fin b ↪ J => eventually_all.mpr fun x : A =>
    eventually_all.mpr fun y : Fin b → A => eventually_all.mpr fun i : I =>
      ball_iff h u a x y (j i) (z i) (number i)
  have p := eventually_all.mpr fun a : Fin b ↪ J => eventually_all.mpr fun x : A =>
    eventually_all.mpr fun y : Fin b → A => group_origin c a x y
  obtain ⟨t,f,v,e⟩ := ((c.site_inj z numbers).and (p.and w)).exists
  refine ⟨fun i => param (c.site (z i) (number i) t)
    (curve b (ordinate c (j i) (G.move (z i)) t)),?_,?_⟩
  · intro i k q
    apply f
    simpa only [param,Fin.cons_zero] using congrFun q 0
  intro a x y
  exact ⟨⟨_,rfl,v a x y,rfl⟩,e a x y⟩

theorem param_inj (v : Pt d → ℝ) : Function.Injective (fun p => param (v p) p) := by
  intro x y h
  funext i
  simpa only [param,Fin.cons_succ] using congrFun h i.succ

theorem pad_dist (x y : Pt d) :
    sqDist (param 0 x) (param 0 y) = sqDist x y := by
  rw [sqDist,Fin.sum_univ_succ]
  simp [param,sqDist]

def padBall (q : Ball d) : Ball (d+1) := ⟨param 0 q.c,q.rad2,q.pos,q.closed⟩

theorem pad_equiv (q : Ball d) (x : Pt d) :
    contains (padBall q) (param 0 x) ↔ contains q x := by simp [contains,padBall,pad_dist]

def padOrigin (q : OpenCenter d) : OpenCenter (d+1) :=
  ⟨padBall q.val,q.property.1,by
    have e : (0 : Pt (d+1))=param 0 (0:Pt d) := by
      funext i
      cases i using Fin.cases <;> simp [param]
    rw [e,pad_equiv]
    exact q.property.2.1,q.property.2.2⟩

theorem open_tables (h : 0 < b) (n : 2*b+1 ≤ d) : Implements (openUnit (d:=d)) b := by
  induction n with
  | refl => exact base_tables h
  | step _ ih =>
    exact Implements.map (T:=openUnit) ih (param 0) (param_inj (fun _ => 0)) padOrigin
      (fun Q x => (pad_equiv Q.val x).symm)

theorem unit_tables (h : 0 < b) (n : 2*b+1 ≤ d) : Implements (unit (d:=d)) b :=
  Implements.extend (T:=unit) (open_tables h n) (fun Q => ⟨Q.val,Q.property.1,Q.property.2.1⟩) fun _ _ => Iff.rfl

theorem ball_tables (h : 0 < b) (n : 2*b+1 ≤ d) : Implements (contains (d:=d)) b :=
  Implements.extend (T:=contains) (open_tables h n) (fun Q => Q.val) fun _ _ => Iff.rfl

def tangentPlane (q : Ball d) : Profile.Plane (d+1) :=
  ⟨param (-1) (fun i => 2*q.c i),q.rad2-normSq q.c,q.closed⟩

theorem plane_equiv (q : Ball d) (x : Pt d) :
    contains q x ↔ affine (tangentPlane q) (param (normSq x) x) := by
  have a := parabola q x
  rw [row_apply] at a
  change (q.rad2 - normSq q.c) + ∑ i, param (normSq x) x i * param (-1) (fun j => 2*q.c j) i =
    q.rad2 - sqDist x q.c at a
  simp only [affine,tangentPlane,a,sub_pos,sub_eq_zero,contains,eq_comm (a:=q.rad2)]

theorem plane_tables (h : 0 < b) (n : 2*b+2 ≤ d) : Implements (affine (d:=d)) b := by
  cases d with
  | zero => omega
  | succ d =>
    exact Implements.map (T:=affine) (ball_tables h (d:=d) (by omega))
      (fun x => param (normSq x) x) (param_inj normSq) tangentPlane plane_equiv

end Sphere

end Wire

end
end EpsNets3D.Transversals.Switch
