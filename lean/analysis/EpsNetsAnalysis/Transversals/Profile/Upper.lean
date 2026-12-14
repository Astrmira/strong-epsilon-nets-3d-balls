module

public import EpsNetsAnalysis.Transversals.Profile.Count

@[expose] public section

namespace EpsNets3D.Transversals.Profile
noncomputable section
open scoped Classical
open Finset


open Real Grid Shallow
variable {α ρ : Type} {R : ρ → α → Prop} {N d r : ℕ} {t x y z : ℝ}

theorem thin_cost (D : 4 ≤ d) (T : 8 ≤ t)
    (u : 0 < r) (e : t=(N:ℝ)/r) (l : 1/log t ≤ gain d r t) :
    shallowSize d N r * (exp (-((1+slack t)*gain d r t)))^r ≤ N/(log t^2) := by
  have c := middle_size D T u e l
  have g := pos T
  have h : (r:ℝ) * -((1+slack t)*gain d r t) = -budget d t := by
    rw [budget,lead,gain]
    field_simp
  rw [←exp_nat_mul,h,exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity)]
  exact c

theorem frac_cost (T : 8 ≤ t) (l : 1/log t ≤ x) :
    frac ((1+slack t)*x)+1/(log t^2) ≤ frac x * error t := by
  have p := pos T
  have s := slack_pos T
  have y := lt_of_lt_of_le (by positivity : 0 < 1/log t) l
  have a : 1 ≤ frac x*(1+log t) := frac_one y p.le ((div_le_iff₀ p).mp l)
  have e : 1/log t^2 ≤ frac x*(2/log t) := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) p]
    have v : 1 ≤ frac x*(2*log t) := a.trans (mul_le_mul_of_nonneg_left
      (by linarith [big T]) (frac_pos y).le)
    linarith only [mul_le_mul_of_nonneg_right v p.le]
  have w := mul_nonneg (mul_nonneg (frac_pos y).le s) (by positivity : 0 ≤ 2/log t)
  rw [error]
  linarith only [e,frac_scale y s,w]

theorem middle [Infinite α] (h : Lifted R d) (D : 4 ≤ d) (T : 8 ≤ t)
    (p : 0 < N) (u : 0 < r) (e : t=(N:ℝ)/r) (v : b d ≤ r) (l : 1/log t ≤ gain d r t) :
    (H R N r:ℝ) ≤ N*(frac (gain d r t)*error t) := by
  have a : (8:ℝ)*r ≤ N := (le_div_iff₀ (by positivity : (0:ℝ)<r)).mp (e ▸ T)
  have rr : (0:ℝ) < r := by positivity
  have n1 : d < N := by
    exact_mod_cast (show (d:ℝ) < N by linarith [(dim D).2.2])
  have n2 : r ≤ N := by exact_mod_cast (show (r:ℝ) ≤ N by linarith)
  let q := exp (-((1+slack t)*gain d r t))
  have vq : q ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (by linarith [slack_pos T]) (gain_pos D T u).le))
  have f : (H R N r:ℝ) ≤ N*(1-q) + shallowSize d N r*q^r := by
    apply H_le p u
    intro P w
    subst N
    exact h.finite (by omega) n1 u n2 (exp_pos _).le vq
  change (H R N r:ℝ) ≤ N*frac ((1+slack t)*gain d r t) + _ at f
  have c := mul_le_mul_of_nonneg_left (frac_cost T l) (Nat.cast_nonneg (α:=ℝ) N)
  rw [mul_add,mul_one_div] at c
  exact f.trans ((add_le_add le_rfl (thin_cost D T u e l)).trans c)

/-- 对所有整数门槛给出同一个相对误差，维数与门槛都允许增长。 -/
theorem upper_profile [Infinite α] (h : Lifted R d) (D : 4 ≤ d) (p : 0 < N) (u : 0 < r)
    (T : 8 ≤ (N:ℝ)/r) :
    let t := (N:ℝ)/r
    (H R N r:ℝ) ≤ N*(frac (gain d r t)*error t) := by
  rcases le_total (r:ℝ) (b d) with l|l
  · exact small_bound R D T p u l
  rcases le_total (gain d r ((N:ℝ)/r)) (1/log ((N:ℝ)/r)) with w|w
  · exact large_bound h D T p u rfl w
  exact middle h D T p u rfl l w

end
end EpsNets3D.Transversals.Profile
