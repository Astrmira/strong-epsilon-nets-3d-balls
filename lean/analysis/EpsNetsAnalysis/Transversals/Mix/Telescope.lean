module

public import EpsNetsAnalysis.Transversals.Mix.Cross

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Prob

variable {A B Ω Ψ I : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ψ]
  [DecidableEq A] [DecidableEq B] {m l k : ℕ} {ρ θ p ε δ γ T C : ℝ} {w : Mark → ℝ}

namespace Stage

variable {Ω' : Type} [Fintype Ω'] (G : Stage A Ω) (F : Stage B Ω') (X : Draw (A × B) Ψ)

theorem beside_avg (i : A) (f : (B → Mark) → (B → ℕ) → ℝ) :
    (product fun _ : B => G.law).avg (fun x => X.joint.avg
      (fun z => f (mid (G.chip ∘ x) (X.inks z) i) (step (G.chip ∘ x) (X.inks z) (X.scores z) i))) =
    (G.beside X i).joint.avg (fun z => f ((G.beside X i).inks z) ((G.beside X i).scores z)) := by
  let H := G.beside X i
  let u := fun z => f (H.inks z) (H.scores z)
  have e := paired (fun _ : B => G.law) (fun b => (X.along b).joint) u
  apply Eq.trans _ e.symm
  apply congrArg (product fun _ : B => G.law).avg
  ext x
  rw [Draw.joint,regroup]
  rfl

theorem front_revenue (b : B) :
    (product fun _ : B => G.law).avg (fun x => X.joint.avg
      (fun z => G.payout (row (X.inks z) b) (row (X.scores z) b) (x b))) =
      G.revenue (X.along b) := by
  rw [Draw.joint]
  simp_rw [regroup X.dist]
  have eq (x : Ω) := at_one (fun b => (X.along b).joint) b (fun z =>
    G.payout ((X.along b).inks z) ((X.along b).scores z) x)
  apply Eq.trans _ (at_one (fun _ : B => G.law) b
    (fun x => (X.along b).joint.avg (fun z =>
      G.payout ((X.along b).inks z) ((X.along b).scores z) x)))
  exact congrArg (product fun _ : B => G.law).avg (funext fun x => eq (x b))

theorem back_revenue (i : A) :
    (product fun _ : B => G.law).avg (fun x => (product fun _ : A => F.law).avg
      (fun y => X.joint.avg (fun z => F.payout (mid (G.chip ∘ x) (X.inks z) i)
        (step (G.chip ∘ x) (X.inks z) (X.scores z) i) (y i)))) =
      F.revenue (G.beside X i) := by
  rw [Law.avg_swap]
  apply Eq.trans _ (at_one (fun _ : A => F.law) i
    (fun y => (G.beside X i).joint.avg
      (fun z => F.payout ((G.beside X i).inks z) ((G.beside X i).scores z) y)))
  exact congrArg (product fun _ : A => F.law).avg (funext fun y =>
    G.beside_avg X i (fun c s => F.payout c s (y i)))

/-- 先把随机选择和输入律按前驱子表配对，再对新列分别取期望。
同一子表的不同输出之间不要求独立。 -/
theorem join_revenue : (G.join F).revenue X =
    (∑ b,G.revenue (X.along b)) + ∑ i,F.revenue (G.beside X i) := by
  rw [revenue,show (G.join F).law =
    (product fun _ : B => G.law).both (product fun _ : A => F.law) from rfl,Law.both_avg]
  simp only [join_payout,Law.avg_add,Law.avg_sum,Law.avg_const]
  exact congrArg₂ (· + ·) (sum_congr rfl (fun b _ => G.front_revenue X b))
    (sum_congr rfl (fun i _ => G.back_revenue F X i))

theorem Guard.join {G : Stage A Ω} {F : Stage B Ω'} {D : ℝ}
    (g : G.Guard D l w) (f : F.Guard D k w) :
    (G.join F).Guard D (l+k) w := by
  intro Ψ _ X
  have s := sum_le_sum (s:=univ) fun b _ => g (X.along b)
  have t := sum_le_sum (s:=univ) fun i _ => f (G.beside X i)
  rw [←mul_sum,sum_promise,sum_add_distrib,←mul_sum] at s
  rw [←mul_sum,beside_promise,sum_add_distrib,←mul_sum] at t
  rw [Nat.cast_add,join_revenue,join_drop]
  linarith only [s,t]

def sourceDraw (c : A → Mark) (s : A → ℕ) : Draw A Unit where
  dist _ := Law.pureAt ()
  color i _ := c i
  points i _ := s i

theorem Guard.expected {G : Stage A Ω} {D : ℝ}
    (g : G.Guard D l w) (z : 0 ≤ D) (lrg : D ≤ l*δ) :
    G.Expected l (debit w δ) := by
  intro c s
  let X := sourceDraw c s
  have a := g X
  have b := mul_le_mul_of_nonneg_left
    (show G.dropEnergy X ≤ Fintype.card A by
      unfold dropEnergy;exact (sub_le_self _ (G.feed X).energy_nonneg).trans X.energy_le) z
  have y : X.promise w=reward c w := X.joint.avg_const (reward c w)
  have t : G.revenue X=G.law.avg (G.payout c s) := by
    rw [revenue]
    exact congrArg G.law.avg (funext fun x => X.joint.avg_const (G.payout c s x))
  rw [y,t] at a
  have e : reward c (debit w δ)=reward c w-(Fintype.card A:ℝ)*δ := by
    simp [reward,debit,sum_sub_distrib]
  rw [e]
  linarith only [a,b,mul_le_mul_of_nonneg_right lrg (Nat.cast_nonneg (α:=ℝ) (Fintype.card A))]

end Stage

end
end EpsNets3D.Transversals.Switch
