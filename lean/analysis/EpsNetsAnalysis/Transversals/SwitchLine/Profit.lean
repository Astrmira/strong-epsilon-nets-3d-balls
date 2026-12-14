module

public import EpsNetsAnalysis.Transversals.SwitchLine.Progress
public import EpsNetsAnalysis.Transversals.SwitchLine.Actual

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

/-- 从整数层累加的截断尾量回到实际绿色起点的加权收益。 -/
theorem progress.actual {G : Chip A} (g : progress G m l)
    (W : Window m θ p) (r : X.uniform θ p) (e : 0 < ε) (h : ε ≤ 1)
    (s : (m:ℝ)^2*ε ≤ 2) (u : ε ≤ θ*p) :
    θ*p*((Fintype.card A:ℝ)*W.rate*(l-(ε*light θ p^m)⁻¹)) ≤
      X.joint.avg (fun x => G.earned (X.inks x) (X.scores x)) := by
  obtain ⟨d,a⟩ := X.large
  have k := mul_le_mul_of_nonneg_left (g W e h s u X r d).2 (e.le.trans u)
  rw [mul_add,X.layer_cake r (e.trans_le u),a,Draw.layer_cake (r.after G) (e.trans_le u)] at k
  rw [X.difference]
  linarith only [k,(X.after G).portion_le (d+l*m)]

def rewardMean (θ p : ℝ) (w : Mark → ℝ) :=
  θ*p*w green+θ*(1-p)*w red+(1-θ)*w blank

/-- 只需要在收益为正时给出窗口，所有层数用共同的截断高度。 -/
structure Ready (m : ℕ) (θ ε : ℝ) (w : Mark → ℝ) : Prop where
  width : 0 < ε
  one : ε ≤ 1
  thin : (m:ℝ)^2*ε ≤ 2
  witness : ∀ p,0 ≤ p → p ≤ 1 → 0 < rewardMean θ p w →
    ε ≤ θ*p ∧ ∃ W : Window m θ p,rewardMean θ p w ≤ θ*p*W.rate

def delay (m : ℕ) (ε : ℝ) := (ε*ε^m)⁻¹

theorem progress.homogeneous [Nonempty A] {G : Chip A} (g : progress G m l)
    (q : Ready m θ ε w) (r : X.uniform θ p) (v : 0 ≤ p) (b : p ≤ 1)
    (s : delay m ε ≤ l) :
    Fintype.card A*(l-delay m ε)*rewardMean θ p w ≤
      X.joint.avg (fun x => G.earned (X.inks x) (X.scores x)) := by
  by_cases u : 0 < rewardMean θ p w
  · obtain ⟨t,W,a⟩ := q.witness p v b u
    apply le_trans _ (g.actual W r q.width q.one q.thin t)
    have n := q.width
    obtain ⟨i⟩ := ‹Nonempty A›
    have h : ε ≤ light θ p := by
      rw [←r.live_eq i,X.nonbad,(r i).1]
      exact t.trans (le_add_of_nonneg_right (Law.pr_pos ..))
    have d : (ε*light θ p^m)⁻¹ ≤ delay m ε := by
      unfold delay
      apply inv_anti₀ (by positivity)
      gcongr
    have y := sub_nonneg.mpr s
    calc
      _ ≤ Fintype.card A*(l-delay m ε)*(θ*p*W.rate) := by gcongr
      _ ≤ Fintype.card A*(l-(ε*light θ p^m)⁻¹)*(θ*p*W.rate) :=
        mul_le_mul_of_nonneg_right (by gcongr) (u.le.trans a)
      _ = _ := by ring
  exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity)
    (sub_nonneg.mpr s)) (le_of_not_gt u)).trans
    (sum_nonneg fun i _ => mul_nonneg (Law.nonneg _ _) (Chip.earned_pos ..))

end
end EpsNets3D.Transversals.Switch
