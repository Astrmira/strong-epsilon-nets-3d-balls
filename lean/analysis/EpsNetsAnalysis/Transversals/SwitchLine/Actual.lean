module

public import EpsNetsAnalysis.Transversals.SwitchLine.Volume
public import EpsNetsAnalysis.Transversals.Switch.Funds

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

theorem tail_count (x d : ℕ) :
    (∑ j ∈ range d,if j+1 ≤ x then (1:ℝ) else 0)=↑(min x d) := by
  rw [sum_boole,show (range d).filter (fun j => j+1 ≤ x)=range (min x d) by
    ext;simp;omega,card_range]

namespace Draw

def total (X : Draw A Ω) := ∑ i,(X.dist i).avg fun u =>
  if X.color i u=green then (X.points i u:ℝ) else 0

def portion (X : Draw A Ω) (d : ℕ) := ∑ i,(X.dist i).avg fun u =>
  if X.color i u=green then (min (X.points i u) d:ℕ) else (0:ℝ)

theorem layer_cake (r : X.uniform θ p) (e : 0 < θ*p) (d : ℕ) :
    θ*p*measured X d = X.portion d := by
  rw [measured,mul_sum,portion]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  have t (j) : θ*p*X.raw i (j+1)=(X.dist i).pr (X.success i (j+1)) := by
    rw [X.success_pr i _ (by rw [(r i).1];exact e),(r i).1]
  simp_rw [t,Law.pr]
  rw [←Law.avg_sum]
  congr 1
  ext x
  by_cases h : X.color i x=green
  · simp only [success,h,true_and,↓reduceIte]
    convert tail_count (X.points i x) d using 1
  simp [success,h]

omit [DecidableEq A] in
theorem portion_le (X : Draw A Ω) (d : ℕ) : X.portion d ≤ X.total := by
  apply sum_le_sum
  intro i _
  apply Law.avg_le
  intro u
  split
  · exact Nat.cast_le.mpr (min_le_left ..)
  exact le_rfl

omit [DecidableEq A] in
theorem large (X : Draw A Ω) : ∃ d,X.portion d=X.total := by
  let d := univ.sup (fun v : A × Ω => X.points v.1 v.2)
  have h (i : A) (u : Ω) : min (X.points i u) d=X.points i u :=
    min_eq_left (le_sup (f:=fun v : A × Ω => X.points v.1 v.2) (mem_univ (i,u)))
  refine ⟨d,?_⟩
  simp only [portion,h,total]

theorem difference (X : Draw A Ω) (G : Chip A) :
    X.joint.avg (fun x => G.earned (X.inks x) (X.scores x))=(X.after G).total-X.total := by
  simp only [earned_eq,Law.avg_sub,funds,Law.avg_sum]
  congr 1
  unfold total
  exact sum_congr rfl fun i _ => at_one X.dist i
    (fun u => if X.color i u=green then (X.points i u:ℝ) else 0)

end Draw

end
end EpsNets3D.Transversals.Switch
