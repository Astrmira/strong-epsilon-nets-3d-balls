module

public import EpsNetsAnalysis.Transversals.Profile.Fraction

@[expose] public section

namespace EpsNets3D.Transversals.Profile
noncomputable section
open scoped Classical
open Finset


open Real Grid Shallow
variable {α ρ : Type} {R : ρ → α → Prop} {N d r : ℕ} {t x y z : ℝ}

def lead (d : ℕ) (t : ℝ) := b d*log t
def budget (d : ℕ) (t : ℝ) := (1+slack t)*lead d t

theorem budget_eq (d : ℕ) (T : 8 ≤ t) :
    budget d t = b d*log t + 1000*b d*(1+log (log t)) := by
  have q := pos T
  unfold budget lead slack
  field_simp

theorem log_gap (T : 8 ≤ t) : log (log (4*t)) ≤ 1+log (log t) := by
  have q := pos T
  have e : log (4*t) ≤ 2*log t := by
    rw [log_mul (by norm_num) (by linarith : t ≠ 0),log_four_eq]
    linarith [big T,log_two_lt_d9]
  have w := log_le_log (log_pos (by linarith : 1 < 4*t)) e
  rw [log_mul (by norm_num) q.ne'] at w
  linarith [log_two_lt_d9]

theorem cost_le (D : 4 ≤ d) (T : 8 ≤ t) :
    upper d t ≤ t*budget d t := by
  rw [budget_eq d T,upper]
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ t)
  change b d*log t+_ ≤ _
  apply add_le_add le_rfl
  have q := nonneg T
  have c := (dim D).2.2
  have a := (dim D).1
  linarith only [mul_le_mul_of_nonneg_left (log_gap T) (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_right c (by linarith : 0 ≤ 2+log (log t)),
    mul_nonneg (zero_le_one.trans a) q,zero_le_one.trans a]

theorem maximum (h : Lifted R d) (D : 4 ≤ d) (T : 8 ≤ t) :
    extremalStrongNetSize R (1/t) ≤ (↑(t*budget d t) : EReal) :=
  (h.extremal D (by linarith)).trans (EReal.coe_le_coe_iff.mpr (cost_le D T))

theorem dense [Infinite α] (h : Lifted R d) (D : 4 ≤ d) (T : 8 ≤ t)
    (p : 0 < N) (u : 0 < r) (e : t=(N:ℝ)/r) :
    (H R N r:ℝ) ≤ N*((1+slack t)*gain d r t) := by
  obtain ⟨P,c,f⟩ := H_witness R p u
  have g := h.minimum D (by linarith : 1 ≤ t) (P:=P) (card_pos.mp (p.trans_eq c.symm))
  rw [show 1/t=(r:ℝ)/N by rw [e,one_div,inv_div],f] at g
  apply (g.trans (cost_le D T)).trans_eq
  rw [budget,lead,gain,e]
  ring

theorem large_bound [Infinite α] (h : Lifted R d) (D : 4 ≤ d) (T : 8 ≤ t)
    (p : 0 < N) (u : 0 < r) (e : t=(N:ℝ)/r) (l : gain d r t ≤ 1/log t) :
    (H R N r:ℝ) ≤ N*(frac (gain d r t)*error t) := by
  apply (dense h D T p u e).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have y := gain_pos D T u
  have j := slack_pos T
  have g := pos T
  rw [error,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (frac_low y).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (l.trans (by gcongr; norm_num))) (frac_pos y).le)

theorem small_bound [Infinite α] (R : ρ → α → Prop) (D : 4 ≤ d) (T : 8 ≤ t)
    (p : 0 < N) (u : 0 < r) (l : (r:ℝ) ≤ b d) :
    (H R N r:ℝ) ≤ N*(frac (gain d r t)*error t) := by
  have y := gain_pos D T u
  have j := slack_pos T
  have g := pos T
  have o : 1 ≤ gain d r t * (1/log t) := by
    rw [gain,div_mul_div_comm,mul_one]
    exact (one_le_div (by positivity)).mpr (mul_le_mul_of_nonneg_right l g.le)
  have w : 1+1/log t ≤ error t := by
    rw [error]
    calc
      _ ≤ 1+2/log t := by gcongr; norm_num
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
  apply (Nat.cast_le.mpr (H_cap R p u) : (H R N r:ℝ) ≤ N).trans
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) ((frac_one y (by positivity) o).trans
    (mul_le_mul_of_nonneg_left w (frac_pos y).le))

end
end EpsNets3D.Transversals.Profile
