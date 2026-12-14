module

public import EpsNetsAnalysis.Transversals.SwitchLine.Paid
public import EpsNetsAnalysis.Transversals.DigitSwitch.Identity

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

namespace Draw

variable (X : Draw A Ω) (G : Chip A)

def after (X : Draw A Ω) (G : Chip A) : Draw A (A → Ω) where
  dist _ := X.joint
  color i x := G.paint (X.inks x) i
  points i x := G.flow (X.inks x) (X.scores x) i

theorem after_green (i : A) :
    (X.after G).greenP i=X.greenP (G.move.symm i) :=
  X.project _ (fun z => X.color (G.move.symm i) z=green)

theorem after_blank (i : A) :
    (X.after G).blankP i=X.blankP (G.move.symm i) :=
  X.project _ (fun z => X.color (G.move.symm i) z=blank)

theorem uniform.after {X : Draw A Ω} (u : X.uniform θ p) (G : Chip A) :
    (X.after G).uniform θ p := by
  intro i
  rw [after_green,after_blank]
  exact u _

end Draw

variable {Y : Draw (Fin m) Ω} {i' y : Fin m}

theorem payoff_dep (S : Finset A) (i : A) (n : i ∉ S) (X : Draw A Ω) (k : ℕ)
    (x z : A → Ω) (e : ∀ j,j ≠ i → x j=z j) :
    Pay (X.inks x) S k ↔ Pay (X.inks z) S k := by
  have v (j : A) (g : j ∈ S) : X.inks x j = X.inks z j :=
    congrArg (X.color _) (e _ (fun r => n (r ▸ g)))
  have u : gain (X.inks x) S=gain (X.inks z) S := congrArg card (filter_congr (fun j h => by rw [v j h]))
  have h : Clear (X.inks x) S ↔ Clear (X.inks z) S :=
    forall_congr' fun j => forall_congr' fun l => by rw [v j l]
  rw [Pay,Pay,u,h]

def wins (Y : Draw (Fin m) Ω) (y : Fin m) (i : Fin m) (t k : ℕ) (x : Fin m → Ω) :=
  t-k ≤ Y.points i (x i) ∧ Pay (Y.inks x) (Ioc i y) k

theorem wins_pr (Y : Draw (Fin m) Ω) (y i : Fin m) (t k : ℕ) :
    Y.joint.pr (wins Y y i t k) =
      Y.tail i (t-k) * Y.joint.pr (fun x => Pay (Y.inks x) (Ioc i y) k) :=
  independent_event Y.dist i (fun z => t-k ≤ Y.points i z) _
    (payoff_dep _ _ (by simp) Y k)

theorem wins_bound {x : Fin m → Ω} (g : wins Y y i' t k x) :
    t ≤ (Y.after (sweep m)).points y x := by
  have v := interval_score (Y.scores x) g.2.1
  exact le_trans (by
    have a : t-k ≤ Y.scores x i' := g.1
    have b := g.2.2
    omega) v

end
end EpsNets3D.Transversals.Switch
