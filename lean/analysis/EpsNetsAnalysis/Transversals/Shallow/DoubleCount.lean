module

public import EpsNetsAnalysis.Transversals.Shallow.Draw

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Prob

variable {I : Type} {d : ℕ} [DecidableEq I] {A : I → Test d}
variable [Fintype I]
variable {p z : ℝ}

theorem count_plane (q : 0 ≤ p ∧ p ≤ 1) (K : ℕ) :
    (planes A K).card * (p^d * (1-p)^K) ≤
      (draws I q).avg (fun y => (((planes A K).filter (supports (chosen y))).card:ℝ)) := by
  have f (y : I → Bool) : (((planes A K).filter (supports (chosen y))).card:ℝ) =
      ∑ F ∈ planes A K, if supports (chosen y) F then (1:ℝ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [f]
  rw [Law.avg_sum _ _ (fun F y => if supports (chosen y) F then (1:ℝ) else 0),←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro F m
  obtain ⟨r,c⟩ := (mem_filter.mp m).2
  apply le_trans _ (plane_pr q r.disj).ge
  rw [r.1]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (sub_nonneg.mpr q.2) (sub_le_self _ q.1) c) (pow_nonneg q.1 _)

theorem double_count (h : Regular A univ) (n : d < Fintype.card I)
    (q : 0 ≤ p ∧ p ≤ 1) (K : ℕ) (l : 0 ≤ z) (u : z ≤ 1) :
    (planes A K).card * (p^d * (1-p)^K) * z^(d/2) ≤
      2 * (1+p*z)^Fintype.card I := by
  apply (mul_le_mul_of_nonneg_right (count_plane q K) (pow_nonneg l _)).trans
  rw [←Law.avg_right,←gen_mean q,←Law.avg_mul]
  apply Law.avg_le
  intro y
  have m := support_bound h n ((planes A K).filter (supports (chosen y))) (by
    intro F e
    obtain ⟨w,g⟩ := mem_filter.mp e
    exact ⟨(mem_filter.mp w).2.1,g⟩)
  have b : (((planes A K).filter (supports (chosen y))).card:ℝ) ≤ 2*(small (chosen y) (d/2)).card :=
    by exact_mod_cast m
  apply (mul_le_mul_of_nonneg_right b (pow_nonneg l _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (gen_bound _ _ l u) (by norm_num)

/-- 这一步只用 0 ≤ p ≤ 1/2 时的指数界。 -/
theorem term_bound {m d K : ℕ} (q : 0 ≤ p ∧ p ≤ 1/2)
    (l : 0 ≤ z) (a : p*K ≤ (d:ℝ)/2) (b : p*z*m ≤ d) :
    (1+p*z)^m ≤ (1-p)^K * (Real.exp 1)^(2*d) := by
  have lp : 0 ≤ 1+p*z := by linarith [mul_nonneg q.1 l]
  have exp : Real.exp (-2*p) ≤ 1-p := by
    rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have t := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*p))
      (show 0 ≤ 1-p by linarith [q.2])
    nlinarith [q.1,q.2]
  apply (pow_le_pow_left₀ lp (show 1+p*z ≤ Real.exp (p*z) by rw [add_comm];exact Real.add_one_le_exp _) m).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le exp K) (by positivity : 0 ≤ Real.exp 1 ^ (2*d)))
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith

end
end EpsNets3D.Transversals.Shallow
