module

public import EpsNetsAnalysis.Transversals.SwitchLine.Volume
public import EpsNetsAnalysis.Transversals.SwitchLine.Tail

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset


variable {A B C Ω Ω' : Type}

open Mark Prob
variable [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
  {t r k : ℕ} {a b h p q ε η : ℝ} {w : Mark → ℝ}

variable [DecidableEq A] {m l u j i d : ℕ} {θ α v : ℝ}

variable {X : Draw A Ω}

variable {Y : Draw (Fin m) Ω} {z y : Fin m}

namespace Window

variable (W : Window m θ p)

theorem shifted (Y : Draw (Fin m) Ω) (pθ : θ ≤ 1) (e : 0 < ε) (h : ε ≤ 1) (i : Fin W.J) (d : ℕ) :
    W.height + volume Y ε d ≤
    ∑ y : Fin m,∑ j ∈ Finset.range (d+m),trim ε (Y.tail (W.index y i) (j+1-W.score y i)) := by
  have q : W.k ≤ m := by
    have a : (W.M:ℝ) < m := by exact_mod_cast W.fits
    have b : (W.J:ℝ) ≤ W.M := by exact_mod_cast W.range
    have c : (W.k:ℝ) ≤ m := by
      linarith [W.lower,W.pos,mul_le_of_le_one_right (sub_nonneg.mpr b) pθ,
        show 0 ≤ (W.J:ℝ) by positivity]
    exact_mod_cast c
  rw [volume,←Equiv.sum_comp (turn (W.short i))]
  apply (add_le_add (W.total_score i) le_rfl).trans
  rw [←sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  apply slide (f:=fun t => trim ε (Y.tail (W.index y i) t)) _ _ (by unfold score;split <;> omega)
  · exact fun t => le_min (div_nonneg (Y.tail_pos ..) e.le) zero_le_one
  rw [Y.tail_zero,trim,min_eq_right ((le_div_iff₀ e).mpr (by linarith))]

theorem advance (r : Y.uniform θ p) (e : 0 < ε) (h : ε ≤ 1)
    (s : (m:ℝ)^2 * ε ≤ 2) (d : ℕ) :
    W.height + volume Y ε d ≤ volume (Y.after (sweep m)) ε (d+m) := by
  apply le_of_mul_le_mul_left _ (by exact_mod_cast W.size : (0:ℝ) < W.J)
  have v : θ ≤ 1 := by
    let i : Fin m := ⟨W.M,W.fits⟩
    have a : 0 ≤ Y.blankP i := Law.pr_pos ..
    rw [(r i).2] at a
    linarith
  have t := sum_le_sum (s:=univ) (fun i _ => W.shifted Y v e h i d)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at t
  refine t.trans ?_
  rw [volume,mul_sum]
  apply sum_le_sum
  intro y _
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun j _ => W.advance_tail r e s y (j+1)

end Window

end
end EpsNets3D.Transversals.Switch
