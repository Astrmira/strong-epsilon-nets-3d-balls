module

public import EpsNetsAnalysis.Transversals.Mix.Near

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Prob

variable {A B Ω Ψ I : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ψ]
  [DecidableEq A] [DecidableEq B] {m l k : ℕ} {ρ θ p ε δ γ T C : ℝ} {w : Mark → ℝ}

/-- 保留集的二次偏差。它只读取保留位，整张表固定后仍可单独平均。 -/
def penalty (ρ C : ℝ) (l : ℕ) (z : A → Bool) :=
  (16*C*l/(Fintype.card A*ρ^2)) * (active z - Fintype.card A*ρ)^2

omit [DecidableEq A] in
theorem penalty_pos (c : 0 < C) (ρ : ℝ) (l : ℕ) (z : A → Bool) :
    0 ≤ penalty ρ C l z := by unfold penalty;positivity

theorem active_moments (h : 0 ≤ ρ ∧ ρ ≤ 1) :
    (product fun _ : A => bern ρ h).avg active=Fintype.card A*ρ ∧
    (product fun _ : A => bern ρ h).var active=Fintype.card A*(ρ*(1-ρ)) := by
  let P := fun _ : A => bern ρ h
  have e : ∀ i ∈ (univ:Finset A),(P i).pr (fun x => x=true)=ρ := by
    intro i _
    unfold P
    rw [Law.pr,bern_avg]
    simp
  have v : (fun z => (tally univ (fun _ : A => fun x : Bool => x=true) z:ℝ))=active := by
    ext z
    rw [tally_eq]
    unfold active
    apply sum_congr rfl
    intro i _
    cases z i <;> simp [obs]
  obtain ⟨t,u⟩ := frequency P univ (fun _ x => x=true) e
  rw [v,card_univ] at t u
  exact ⟨t,u⟩

theorem penalty_charge [Nonempty A] (h : 0 ≤ ρ ∧ ρ ≤ 1) (a : 0 < ρ)
    (c : 0 < C) (b : 16*C ≤ δ*Fintype.card A*ρ) (l : ℕ) :
    (product fun _ : A => bern ρ h).avg (penalty ρ C l) ≤ δ*l*Fintype.card A := by
  let P := fun _ : A => bern ρ h
  obtain ⟨t,u⟩ := active_moments (A:=A) h
  change (product P).avg (fun z => (16*C*l/(Fintype.card A*ρ^2)) *
    (active z - Fintype.card A*ρ)^2) ≤ _
  rw [Law.avg_mul,←t,←Law.var,u,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have w : (0:ℝ) ≤ Fintype.card A := by positivity
  linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ (l:ℝ)*Fintype.card A*ρ by positivity),
    show 0 ≤ (l:ℝ)*Fintype.card A*C*ρ^2 by positivity]

namespace Draw

variable (X : Draw A Ω)

def expense (ρ C : ℝ) (l : ℕ) :=
  X.joint.avg (fun x => penalty ρ C l (holds (X.inks x)))

theorem expense_pos (c : 0 < C) (ρ : ℝ) (l : ℕ) : 0 ≤ X.expense ρ C l :=
  sum_nonneg fun _ _ => mul_nonneg (Law.nonneg ..) (penalty_pos c ..)

/-- 若平均保留率离标称值太远，则只用保留位就能支付整块的报酬。 -/
theorem atypical [Nonempty A] (a : 0 < ρ) (c : 0 < C) (h : ¬X.typical ρ) (l : ℕ) :
    (l:ℝ)*(Fintype.card A*C) ≤ X.expense ρ C l := by
  let n : ℝ := Fintype.card A
  have n0 : 0 < n := by unfold n;positivity
  let f := fun x => active (holds (X.inks x))-n*ρ
  have low : (n*(ρ/4))^2 ≤ (X.joint.avg f)^2 := by
    rw [←sq_abs (X.joint.avg f)]
    unfold f
    rw [Law.avg_sub,Law.avg_const]
    exact pow_le_pow_left₀ (by positivity) (le_of_not_ge h) _
  have p : 0 ≤ X.joint.var f :=
    sum_nonneg fun _ _ => mul_nonneg (Law.nonneg ..) (sq_nonneg _)
  rw [Law.var_eq] at p
  change (l:ℝ)*(n*C) ≤ X.joint.avg (fun x => (16*C*l/(n*ρ^2))*f x^2)
  rw [Law.avg_mul]
  exact le_trans (le_of_eq (show (l:ℝ)*(n*C)=16*C*l/(n*ρ^2)*(n*(ρ/4))^2 by
    field_simp
    ring)) (mul_le_mul_of_nonneg_left (low.trans (sub_nonneg.mp p)) (by positivity))

end Draw

end
end EpsNets3D.Transversals.Switch
