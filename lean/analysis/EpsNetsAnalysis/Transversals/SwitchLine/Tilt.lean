module

public import EpsNetsAnalysis.Transversals.SwitchLine.Draw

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

theorem pr_avg (P : Law Ω) (f : Ω → Prop) [DecidablePred f] :
    P.pr f = P.avg (fun x => if f x then 1 else 0) := by
  unfold Law.pr
  congr 1
  ext x
  by_cases h : f x <;> simp [h]

def compensate (p : ℝ) (c : Mark) :=
  (if c=green then p⁻¹ else 0) + (if c=blank then 1 else 0)

theorem compensate_pos (g : 0 < p) (c : Mark) :
    0 ≤ compensate p c := by cases c <;> simp [compensate,g.le]

omit [Fintype A] [DecidableEq A] in
theorem compensate_avg (g : 0 < p) (h : X.uniform θ p) (i : A) :
    (X.dist i).avg (fun z => compensate p (X.color i z))=1 := by
  have q (c : Mark) : compensate p c = (if c=green then (1:ℝ) else 0)*p⁻¹ +
      (if c=blank then 1 else 0) := by cases c <;> simp [compensate]
  simp_rw [q]
  rw [Law.avg_add,Law.avg_right]
  rw [←pr_avg _ (fun x => X.color i x=green),←pr_avg _ (fun x => X.color i x=blank)]
  change X.greenP i*p⁻¹+X.blankP i=_
  rw [(h i).1,(h i).2,mul_assoc,mul_inv_cancel₀ g.ne']
  ring

omit [Fintype A] [DecidableEq A] in
theorem tilted_green (g : 0 < p) (h : X.uniform θ p) (i : A) :
    (weightAt (X.dist i) (fun z => compensate p (X.color i z))
      (fun _ => compensate_pos g _) (compensate_avg g h i)).pr (fun z => X.color i z=green) = θ := by
  rw [pr_avg,weight_avg]
  have q (z : Ω) : compensate p (X.color i z)*(if X.color i z=green then 1 else 0) =
      (if X.color i z=green then (1:ℝ) else 0)*p⁻¹ := by
    cases X.color i z <;> simp [compensate]
  simp_rw [q]
  rw [Law.avg_right]
  rw [←pr_avg _ (fun x => X.color i x=green)]
  change X.greenP i*p⁻¹=_
  rw [(h i).1,mul_assoc,mul_inv_cancel₀ g.ne',mul_one]

omit [Fintype A] [DecidableEq A] in
theorem compensation (c : A → Mark) (S : Finset A) (p : ℝ) :
    (∏ i ∈ S,compensate p (c i)) = if Clear c S then (p⁻¹)^(gain c S) else 0 := by
  split
  next h =>
    have q : ∀ i ∈ S,compensate p (c i) = if c i=green then p⁻¹ else 1 := by
      intro i v
      have u := h i v
      cases e : c i <;> simp [e,compensate] at u ⊢
    rw [prod_congr rfl q,←prod_filter,prod_const,gain]
  next h =>
    unfold Clear at h
    push Not at h
    obtain ⟨i,v,g⟩ := h
    exact prod_eq_zero v (by simp [g,compensate])

end
end EpsNets3D.Transversals.Switch
