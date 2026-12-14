module

public import EpsNetsAnalysis.Transversals.Mix.Toll

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Prob

variable {A B Ω Ψ I : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ψ]
  [DecidableEq A] [DecidableEq B] {m l k : ℕ} {ρ θ p ε δ γ T C : ℝ} {w : Mark → ℝ}

/-- 先固定整个开关表，再从独立保留律选一份保留集，费用与点数偏差同时受控。 -/
theorem choose_retention (h : 0 ≤ ρ ∧ ρ ≤ 1) (d : 0 < δ) (n : 0 < l)
    (fee : (A → Bool) → ℝ) (pos : ∀ z,0 ≤ fee z)
    (cost : (product fun _ => bern ρ h).avg fee ≤ δ*l*Fintype.card A) :
    ∃ z : A → Bool,fee z ≤ 2*δ*l*Fintype.card A ∧
      (active z-Fintype.card A*ρ)^2 ≤ 2*Fintype.card A := by
  let P := product fun _ : A => bern ρ h
  obtain ⟨t,u⟩ := active_moments (A:=A) h
  rw [Law.var,t] at u
  have v : P.avg (fun z => fee z + δ*l*(active z-Fintype.card A*ρ)^2) ≤
      2*δ*l*Fintype.card A := by
    rw [Law.avg_add,Law.avg_mul,u]
    have a : ρ*(1-ρ) ≤ 1 := by nlinarith [h.1,h.2]
    linarith only [cost,mul_le_mul_of_nonneg_left a
      (show 0 ≤ δ*l*Fintype.card A by positivity)]
  obtain ⟨z,p⟩ := P.avg_exists v
  exact ⟨z,by linarith only [p,show 0 ≤ δ*l*(active z-Fintype.card A*ρ)^2 by positivity],
    le_of_mul_le_mul_left (by linarith only [p,pos z]) (show 0 < δ*l by positivity)⟩

theorem full_retention (fee : (A → Bool) → ℝ) :
    (product fun _ : A => bern 1 ⟨zero_le_one,le_rfl⟩).avg fee = fee (fun _ => true) := by
  rw [Law.avg,sum_eq_single (fun _ : A => true)]
  · simp [product,bern,chance]
  · intro z _ h
    obtain ⟨i,g⟩ := Function.ne_iff.mp h
    show (∏ i, (bern 1 _).mass (z i)) * fee z = 0
    rw [prod_eq_zero (mem_univ i) (by simp [bern,chance,g]),zero_mul]
  simp

def paintSet (P S : Finset A) (i : A) :=
  if i ∈ P then (if i ∈ S then green else red) else blank

def tableSum (G : Chip A) (P S : Finset A) :=
  ∑ i ∈ S,(G.best (paintSet P S) i:ℝ)

omit [Fintype A] in
theorem hold_set (P S : Finset A) :
    holds (paintSet P S) = fun i => decide (i ∈ P) := by
  ext i
  by_cases p : i ∈ P <;> by_cases s : i ∈ S <;> simp [holds,paintSet,p,s]

omit [Fintype A] in
theorem green_set {P S : Finset A} (h : S ⊆ P) (i : A) :
    paintSet P S i=green ↔ i ∈ S := by
  by_cases a : i ∈ S
  · simp [paintSet,a,h a]
  by_cases b : i ∈ P <;> simp [paintSet,a,b]

theorem table_eq {P S : Finset A} (G : Chip A) (h : S ⊆ P) :
    totalGood G (paintSet P S)=tableSum G P S := by
  simp only [totalGood,green_set h,←sum_filter,filter_mem_eq_inter,univ_inter,tableSum]

theorem wage_set {P S : Finset A} (h : S ⊆ P) (w : Mark → ℝ) (z : w blank=0) :
    reward (paintSet P S) w = (S.card:ℝ)*(w green-w red)+P.card*w red := by
  have eq (i : A) : w (paintSet P S i) = (if i ∈ S then w green-w red else 0) +
      (if i ∈ P then w red else 0) := by
    by_cases a : i ∈ S
    · simp [paintSet,h a,a]
    by_cases b : i ∈ P <;> simp [paintSet,a,b,z]
  simp only [reward,eq,sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]

end
end EpsNets3D.Transversals.Switch
