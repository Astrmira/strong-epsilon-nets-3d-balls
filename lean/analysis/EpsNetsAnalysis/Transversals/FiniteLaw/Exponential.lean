module

public import EpsNetsAnalysis.Transversals.FiniteLaw.Laplace

@[expose] public section

namespace EpsNets3D.Transversals.Prob
noncomputable section
open scoped Classical
open Finset


variable {A B U V Ω Ω' I J : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
    [Fintype I] [Fintype J]

namespace Law

variable {θ ε u B T X : ℝ}

theorem frac_adequate (e : 0 < θ) (p : 0 < u) (l : 0 ≤ X) (v : T ≤ X)
    (s : T ≤ B) (y : 0 < ε) (q : θ*B^2 ≤ ε*u) :
    θ*(T-ε) ≤ θ*X/(1+θ*X/u) := by
  rcases lt_or_ge T 0 with h|h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos e.le (by linarith)) (by positivity)
  have g : θ*T^2 ≤ ε*u := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h s 2) e.le).trans q
  calc
    _ ≤ θ*T/(1+θ*T/u) := by
      rw [le_div_iff₀ (by positivity)]
      have w : θ*T^2/u ≤ ε := (div_le_iff₀ p).mpr g
      have a : (T-ε)*(1+θ*T/u) ≤ T := by
        calc
          _ ≤ T-ε+θ*T^2/u := by
            rw [mul_add,mul_one]
            apply add_le_add le_rfl
            exact (mul_le_mul_of_nonneg_right (sub_le_self _ y.le) (by positivity)).trans_eq (by ring)
          _ ≤ T := by linarith
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left a e.le
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      simp only [div_eq_mul_inv]
      linarith [mul_le_mul_of_nonneg_left v e.le]

/-- 在有限原子空间中，以最小正原子给出统一指数矩。分数增量无需事先截断。 -/
theorem exponential (P : Law Ω) (B : ℝ) (y : 0 < ε) :
    ∃ θ : ℝ,0 < θ ∧ ∀ (T : ℝ) (Z : Ω → ℝ),
      T ≤ B → (∀ i,0 ≤ Z i) → T ≤ P.avg Z →
      P.avg (fun i => Real.exp (θ*(T-ε-Z i))) ≤ 1 := by
  obtain ⟨u,p,b⟩ := P.atom_floor
  let θ := ε*u/(1+B^2)
  have e : 0 < θ := by unfold θ;positivity
  have q : θ*B^2 ≤ ε*u := by
    unfold θ;rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨θ,e,fun T Z h z f => ?_⟩
  have l : 0 ≤ P.avg Z := sum_nonneg fun i _ => mul_nonneg (P.nonneg _) (z i)
  have m := frac_adequate e p l f h y q
  have g := (P.laplace Z z e.le p b).trans (show
      1-θ*P.avg Z/(1+θ*P.avg Z/u) ≤ Real.exp (-(θ*(T-ε))) by
      linarith [Real.add_one_le_exp (-(θ*(T-ε)))])
  simp_rw [mul_sub θ (T-ε),sub_eq_add_neg (θ*(T-ε)),Real.exp_add]
  rw [avg_mul]
  exact (mul_le_mul_of_nonneg_left g (Real.exp_pos _).le).trans_eq
    (by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero])

end Law

end
end EpsNets3D.Transversals.Prob
