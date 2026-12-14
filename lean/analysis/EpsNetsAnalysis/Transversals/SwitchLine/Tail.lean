module

public import EpsNetsAnalysis.Transversals.SwitchLine.Recovery
public import EpsNetsAnalysis.Transversals.SwitchLine.Window
public import EpsNetsAnalysis.Transversals.FiniteLaw.Truncate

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

theorem joint_le {a b : Fin m} (e : a ≠ b) (t l u : ℕ) :
    Y.joint.pr (fun x => wins Y y a t l x ∧ wins Y y b t u x) ≤
      Y.tail a (t-l)*Y.tail b (t-u) := by
  apply le_trans _ (two_events Y.dist e (fun v => t-l ≤ Y.points a v)
    (fun v => t-u ≤ Y.points b v)).le
  exact Law.pr_mono _ fun _ q => ⟨q.1.1,q.2.1⟩

theorem advance_tail (r : Y.uniform θ p) (e : 0 < ε)
    (s : (m:ℝ)^2 * ε ≤ 2) (y : Fin m) (t : ℕ) :
    (∑ i,trim ε (Y.tail (W.index y i) (t-W.score y i))) ≤
      (W.J:ℝ)*trim ε ((Y.after (sweep m)).tail y t) := by
  let : NeZero W.J := ⟨W.size.ne'⟩
  have l : (Fintype.card (Fin W.J):ℝ)^2*ε ≤ 2 := by
    rw [Fintype.card_fin]
    apply le_trans _ s
    have := W.range.trans W.fits.le
    gcongr
  have a := Y.joint.truncate
    (fun x i => wins Y y (W.index y i) t (W.score y i) x)
    (fun x => t ≤ (Y.after (sweep m)).points y x)
    (fun i => Y.tail (W.index y i) (t-W.score y i)) e l
    (fun _ => Y.tail_pos ..)
    (fun i => by
      rw [Fintype.card_fin,wins_pr,mul_left_comm (W.J:ℝ),mul_comm 2]
      exact mul_le_mul_of_nonneg_left (W.piece r y i) (Y.tail_pos ..))
    (fun i j h => joint_le ((W.unique y).ne h) _ _ _) (fun _ _ => wins_bound)
  rw [Fintype.card_fin] at a
  exact a

end Window

end
end EpsNets3D.Transversals.Switch
