module

public import EpsNetsAnalysis.Transversals.Profile.Space
public import EpsNetsAnalysis.Transversals.Wire.Lead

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

def inner (x y : Pt d) := ∑ i, x i*y i

theorem itself (x : Pt d) : inner x x = normSq x := by simp [inner,normSq,pow_two]

theorem swap (x y : Pt d) : inner x y = inner y x := by
  simp only [inner, mul_comm]

theorem scale (x y : Pt d) (u : ℝ) : inner (fun i => u*x i) y = u*inner x y := by
  simp only [inner,mul_sum,mul_assoc]

theorem scale_right (x y : Pt d) (u : ℝ) : inner x (fun i => u*y i) = u*inner x y := by
  rw [swap,scale,swap]

theorem minus (x y z : Pt d) : inner (fun i => x i-y i) z = inner x z-inner y z := by
  simp only [inner,sub_mul,sum_sub_distrib]

theorem inner_cont {x y : ℝ → Pt d} (p : ∀ i, Continuous (fun t => x t i))
    (q : ∀ i, Continuous (fun t => y t i)) : Continuous (fun t => inner (x t) (y t)) :=
  continuous_finsetSum _ fun i _ => (p i).mul (q i)

theorem inner_at {x y : ℝ → Pt d} (p : ∀ i, ContinuousAt (fun t => x t i) 0)
    (q : ∀ i, ContinuousAt (fun t => y t i) 0) :
    ContinuousAt (fun t => inner (x t) (y t)) 0 := by
  unfold inner
  exact tendsto_finsetSum _ fun i _ => ((p i).mul (q i)).tendsto

theorem norm_at {x : ℝ → Pt d} (p : ∀ i, ContinuousAt (fun t => x t i) 0) :
    ContinuousAt (fun t => normSq (x t)) 0 := by
  simp only [←itself]
  exact inner_at p p

def reflect (v x : Pt d) : Pt d := fun i => x i - (2*inner v x / inner v v)*v i

theorem minus_right (x y z : Pt d) : inner z (fun i => x i-y i) = inner z x-inner z y := by
  simp only [inner,mul_sub,sum_sub_distrib]

theorem reflect_dot (v x y : Pt d) (a : 0 < inner v v) :
    inner (reflect v x) (reflect v y) = inner x y := by
  unfold reflect
  rw [minus,scale,minus_right,scale_right,minus_right,scale_right,swap x v]
  field_simp
  ring

def liftNormal (a : Pt (d+1)) : Pt (d+1) :=
  Fin.cons (a 0 + √(inner a a)) (fun i => a i.succ)

theorem lift_dot (a x : Pt (d+1)) :
    inner (liftNormal a) x = inner a x + √(inner a a)*x 0 := by
  have step (v : Pt (d+1)) : inner v x = v 0*x 0 + ∑ i : Fin d,v i.succ*x i.succ :=
    Fin.sum_univ_succ _
  rw [step,step a]
  simp only [liftNormal,Fin.cons_zero,Fin.cons_succ]
  ring

theorem lift_norm (a : Pt (d+1)) (p : 1 < inner a a) :
    inner (liftNormal a) (liftNormal a) = 2*√(inner a a)*(a 0 + √(inner a a)) := by
  rw [lift_dot,swap a,lift_dot,show liftNormal a 0=a 0+√(inner a a) by simp [liftNormal]]
  nlinarith [sq_sqrt (show 0 ≤ inner a a by linarith)]

theorem reflect_zero (a x : Pt (d+1)) (p : 1 < inner a a) (q : 0 ≤ a 0) :
    reflect (liftNormal a) x 0 = -inner a x / √(inner a a) := by
  have pos : 0 < inner a a := by linarith
  have r := sqrt_pos.mpr pos
  have v : 0 < a 0+√(inner a a) := by positivity
  unfold reflect
  rw [lift_norm a p,lift_dot,show liftNormal a 0=a 0+√(inner a a) by simp [liftNormal]]
  field_simp
  ring

/-- 反射把公共法向量转到首坐标轴，删去首坐标后恰好节省一个维度。 -/
def trim (a x : Pt (d+1)) : Pt d := fun i => reflect (liftNormal a) x i.succ

theorem trim_dot (a x y : Pt (d+1)) (p : 1 < inner a a) (q : 0 ≤ a 0) :
    inner (trim a x) (trim a y) = inner x y - inner a x * inner a y / inner a a := by
  have pos : 0 < inner a a := by linarith
  have l : 0 < inner (liftNormal a) (liftNormal a) := by rw [lift_norm a p];positivity
  have e := reflect_dot (liftNormal a) x y l
  rw [inner,Fin.sum_univ_succ,reflect_zero _ _ p q,reflect_zero _ _ p q,
    div_mul_div_comm,←pow_two,sq_sqrt pos.le,neg_mul_neg] at e
  exact eq_sub_of_add_eq' e

theorem trim_cont {a : Pt (d+1)} {x : ℝ → Pt (d+1)}
    (h : ∀ i,Continuous (fun t => x t i)) (i : Fin d) :
    Continuous (fun t => trim a (x t) i) := by
  have e := inner_cont (x:=fun _ => liftNormal a) (fun _ => continuous_const) h
  exact (h _).sub (((continuous_const.mul e).div_const _).mul continuous_const)

end Sphere

end Wire

end
end EpsNets3D.Transversals.Switch
