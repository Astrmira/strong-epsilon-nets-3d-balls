module

public import EpsNetsAnalysis.Transversals.Grid.Fixed
public import EpsNetsAnalysis.Transversals.Shallow.Refine
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace EpsNets3D.Transversals.Profile
noncomputable section
open scoped Classical
open Finset


open Real Grid Shallow
variable {α ρ : Type} {R : ρ → α → Prop} {N d r : ℕ} {t x y z : ℝ}

def b (d : ℕ) := ((d/2:ℕ):ℝ)-1
def slack (t : ℝ) := 1000*(1+log (log t))/log t
def frac (x : ℝ) := 1-exp (-x)
def gain (d r : ℕ) (t : ℝ) := b d*log t/r
def error (t : ℝ) := (1+slack t)*(1+2/log t)

theorem dim (D : 4 ≤ d) : 1 ≤ b d ∧ b d ≤ (d:ℝ) ∧ (d:ℝ) ≤ 5*b d := by
  have a : (2:ℝ) ≤ ↑(d/2:ℕ) := by exact_mod_cast (show 2 ≤ d/2 by omega)
  have c : (↑(d/2:ℕ):ℝ) ≤ d := by exact_mod_cast (show d/2 ≤ d by omega)
  have e : (d:ℝ)+5 ≤ 5*↑(d/2:ℕ) := by exact_mod_cast (show d+5 ≤ 5*(d/2) by omega)
  unfold b
  exact ⟨by linarith,by linarith,by linarith⟩

theorem big (T : 8 ≤ t) : 2 ≤ log t := by
  have a := log_le_log (by norm_num : (0:ℝ)<8) T
  rw [show (8:ℝ)=2^3 by norm_num,log_pow] at a
  norm_num at a
  linarith [Real.log_two_gt_d9]

theorem pos (T : 8 ≤ t) : 0 < log t := by linarith [big T]

theorem nonneg (T : 8 ≤ t) : 0 ≤ log (log t) :=
  log_nonneg (by linarith [big T])

theorem slack_pos (T : 8 ≤ t) : 0 ≤ slack t := by
  have l := pos T
  have p := nonneg T
  unfold slack
  positivity

theorem gain_pos (D : 4 ≤ d) (T : 8 ≤ t) (u : 0 < r) :
    0 < gain d r t := div_pos (mul_pos (one_pos.trans_le (dim D).1) (pos T)) (by positivity)

theorem frac_pos (u : 0 < x) : 0 < frac x :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

theorem frac_low (u : 0 < x) : x ≤ frac x*(1+x) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [←exp_add,neg_add_cancel,exp_zero] at h
  unfold frac
  linarith

theorem frac_upper (u : 0 < x) : frac x ≤ x := by
  unfold frac
  linarith [Real.add_one_le_exp (-x)]

theorem frac_scale (u : 0 < x) (v : 0 ≤ y) :
    frac ((1+y)*x) ≤ (1+y)*frac x := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-(y*x))) (exp_pos (-x)).le
  rw [←exp_add,show -x+ -(y*x) = -((1+y)*x) by ring] at h
  have t := mul_le_mul_of_nonneg_left (frac_low u) v
  unfold frac at t ⊢
  linarith

theorem frac_one (u : 0 < x) (p : 0 ≤ z) (l : 1 ≤ x*z) : 1 ≤ frac x*(1+z) := by
  have h := mul_le_mul_of_nonneg_right (frac_low u) p
  have e := mul_le_mul_of_nonneg_right l (exp_pos (-x)).le
  unfold frac at h ⊢
  linarith

end
end EpsNets3D.Transversals.Profile
