module

public import EpsNetsAnalysis.Transversals.Mix.AllInputs
public import EpsNetsAnalysis.Transversals.Mix.Retention

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Prob

variable {A B Ω Ψ I : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ψ]
  [DecidableEq A] [DecidableEq B] {m l k : ℕ} {ρ θ p ε δ γ T C : ℝ} {w : Mark → ℝ}

open Filter Real

namespace Dense

theorem wage_le {K ξ : ℝ} (h : 1 < K) (x : 0 < ξ) (j : Mark) :
    wage K ξ j ≤ 2*K := by
  have k : 0 < K := by linarith
  have g : 0 < beta K := div_pos (log_pos h) k
  have u : 0 < 1/beta K := by positivity
  cases j <;> simp only [wage,reduceCtorEq,↓reduceIte] <;> nlinarith

theorem sum_wage (K ξ : ℝ) (S : Finset A) :
    reward (paintSet univ S) (wage K ξ) =
      K*((Fintype.card A:ℝ)*(2-ξ)-(Fintype.card A-S.card:ℝ)/beta K) := by
  rw [wage_set (subset_univ S) _ (by simp [wage]),card_univ]
  simp [wage]
  ring

/-- 第九章的稠密估计。证明甚至只对绿色起点求和。 -/
theorem switch_estimate {ξ : ℝ} (x : 0 < ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ l : ℕ in atTop,
      ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A) (G : Chip A),
        Fintype.card A=(radix k)^l ∧ G.legal ∧ G.Bounded (l*radix k) ∧
        ∀ S : Finset A,(l:ℝ)*k*((Fintype.card A:ℝ)*(2-ξ)-
          ((Fintype.card A:ℝ)-S.card)/beta k) ≤ tableSum G univ S := by
  have x0 : 0 < ξ/2 := by positivity
  filter_upwards [eventually_gt_atTop 1,ready_eventually x0] with k k0 r
  have k1 : 1 < (k:ℝ) := by exact_mod_cast k0
  have m0 := r.1
  have e : 0 < width (radix k) := by unfold width;positivity
  have w : Band (radix k) 1 (width (radix k)) (wage k (ξ/2)) :=
    fun _ a _ b => r.2 _ a b
  have f := all_inputs m0 one_pos le_rfl e (fun _ : Unit => wage k (ξ/2))
    (by positivity : 0 < 2*(k:ℝ)) (fun _ => wage_le k1 x0) (fun _ => w)
    (by positivity : 0 < ξ*k/16)
  filter_upwards [f] with l u
  obtain ⟨A,F,E,N,G,fee,c⟩ := u
  refine ⟨A,F,E,N,G,c.card,c.legal,c.bound,fun S => ?_⟩
  have cost := c.cost
  rw [full_retention] at cost
  have t := c.always () (paintSet univ S)
  rw [sum_wage,table_eq G (subset_univ S),hold_set] at t
  simp only [mem_univ,decide_true] at t
  linarith only [t,cost]

end Dense

end
end EpsNets3D.Transversals.Switch
