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

namespace Draw

variable (D : Draw (A × B) Ω) (G : B → Chip A) (F : A → Chip B)

def along (D : Draw (A × B) Ω) (b : B) : Draw A Ω :=
  ⟨fun i => D.dist (i,b),fun i => D.color (i,b),fun i => D.points (i,b)⟩

def cross (D : Draw (A × B) Ω) (G : B → Chip A) (a : A) : Draw B (A → Ω) where
  dist b := (D.along b).joint
  color b := ((D.along b).after (G b)).color a
  points b := ((D.along b).after (G b)).points a

theorem uniform.along {D : Draw (A × B) Ω} (u : D.uniform θ p) (b : B) :
    (D.along b).uniform θ p := fun i => u (i,b)

theorem uniform.cross {D : Draw (A × B) Ω} (u : D.uniform θ p) (G : B → Chip A) (a : A) :
    (D.cross G a).uniform θ p := fun b => (u.along b).after (G b) a

variable [DecidableEq B]

theorem regroup_pr (P : (A × B → Ω) → Prop) :
    D.joint.pr P = (product fun b => (D.along b).joint).pr
      (fun x => P (fun v => x v.2 v.1)) :=
  regroup D.dist (fun x => if P x then 1 else 0)

theorem tail_chain (a : A) (b : B) (t : ℕ) :
    (D.after (chain G F)).tail (a,b) t =
      ((D.cross G a).after (F a)).tail b t := by
  exact D.regroup_pr (fun x => t ≤ (D.after (chain G F)).points (a,b) x)

theorem raw_chain (a : A) (b : B) (t : ℕ) :
    (D.after (chain G F)).raw (a,b) t =
      ((D.cross G a).after (F a)).raw b t := by
  unfold raw greenP
  exact congrArg₂ (· / ·) (D.regroup_pr ((D.after (chain G F)).success (a,b) t))
    (D.regroup_pr (fun x => (D.after (chain G F)).color (a,b) x = green))

theorem chain_volume (ε : ℝ) (d : ℕ) :
    volume (D.after (chain G F)) ε d =
      ∑ a,volume ((D.cross G a).after (F a)) ε d := by
  simp only [volume,Fintype.sum_prod_type,tail_chain]

theorem chain_measured (d : ℕ) :
    measured (D.after (chain G F)) d =
      ∑ a,measured ((D.cross G a).after (F a)) d := by
  simp only [measured,Fintype.sum_prod_type,raw_chain]

theorem cross_volume (ε : ℝ) (d : ℕ) :
    ∑ a,volume (D.cross G a) ε d =
      ∑ b,volume ((D.along b).after (G b)) ε d := by
  unfold volume
  rw [sum_comm]
  rfl

theorem cross_measured (d : ℕ) :
    ∑ a,measured (D.cross G a) d =
      ∑ b,measured ((D.along b).after (G b)) d := by
  unfold measured
  rw [sum_comm]
  rfl

theorem along_volume (ε : ℝ) (d : ℕ) : ∑ b,volume (D.along b) ε d=volume D ε d := by
  unfold volume
  rw [sum_comm,Fintype.sum_prod_type]
  rfl

theorem along_measured (d : ℕ) : ∑ b,measured (D.along b) d=measured D d := by
  unfold measured
  rw [sum_comm,Fintype.sum_prod_type]
  rfl

end Draw

end
end EpsNets3D.Transversals.Switch
