module

public import EpsNetsAnalysis.Transversals.Probability.Product
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace EpsNets3D.Transversals.Prob
noncomputable section
open scoped Classical
open Finset

structure Bias where
  p : ℝ
  half : 1/2 ≤ p
  lt : p < 1

namespace Bias
variable (a : Bias)

theorem pos : 0 < a.p := by linarith [a.half]
theorem room : 0 < 1-a.p := sub_pos.mpr a.lt

def law := bern a.p ⟨a.pos.le,a.lt.le⟩
def theta := 2*a.p-1
def root := Real.sqrt (a.p*(1-a.p))
def amp := Real.sqrt ((1-a.p)/a.p)
def beta := a.amp^3
def t (x : Bool) := (sign x - a.theta)/(2*a.root)
def eta (x : Bool) := if x then (1-a.p)/a.p else -1

theorem amp_pos : 0 < a.amp := Real.sqrt_pos.mpr (div_pos a.room a.pos)

theorem beta_pos : 0 < a.beta := pow_pos a.amp_pos _

theorem root_eq : a.root = a.amp * a.p := by
  have h : (a.amp*a.p)^2 = a.p*(1-a.p) := by
    rw [mul_pow,amp,Real.sq_sqrt (div_pos a.room a.pos).le]
    have := a.pos
    field_simp
  rw [root,← h,Real.sqrt_sq (mul_pos a.amp_pos a.pos).le]

theorem eta_eq (x : Bool) : a.eta x = a.amp * a.t x := by
  have := a.amp_pos
  have := a.pos
  cases x <;> simp only [eta,t,root_eq,theta,sign,Bool.false_eq_true,↓reduceIte] <;>
    field_simp <;> ring

theorem eta_bound (x : Bool) : |a.eta x| ≤ 1 := by
  cases x
  · simp [eta]
  simp only [eta,↓reduceIte,abs_of_pos (div_pos a.room a.pos)]
  rw [div_le_one a.pos]
  linarith [a.half]

theorem eta_zero : a.law.avg a.eta = 0 := by
  rw [law,bern_avg]
  have := a.pos
  simp [eta]
  field_simp
  ring

theorem eta_square : a.law.avg (fun x => a.eta x^2) = a.amp^2 := by
  rw [law,bern_avg,amp,Real.sq_sqrt (div_pos a.room a.pos).le]
  have := a.pos
  simp [eta]
  field_simp
  ring

theorem sign_zero : a.law.avg (fun x => sign x-a.theta) = 0 := by
  rw [law,bern_avg]
  simp [sign,theta]
  ring

theorem joint_sign : a.law.avg (fun x => a.eta x*(sign x-a.theta)) = 2*(1-a.p) := by
  rw [law,bern_avg]
  have := a.pos
  simp [eta,sign,theta]
  field_simp
  ring

theorem eta_one : a.law.avg (fun x => a.eta x^1) = 0 := by simpa only [pow_one] using a.eta_zero

end Bias

end
end EpsNets3D.Transversals.Prob
