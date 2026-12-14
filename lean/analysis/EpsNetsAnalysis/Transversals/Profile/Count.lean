module

public import EpsNetsAnalysis.Transversals.Profile.Dense

@[expose] public section

namespace EpsNets3D.Transversals.Profile
noncomputable section
open scoped Classical
open Finset


open Real Grid Shallow
variable {α ρ : Type} {R : ρ → α → Prop} {N d r : ℕ} {t x y z : ℝ}

theorem roll (D : 4 ≤ d) (T : 8 ≤ t) :
    (64:ℝ)^d*t^(d/2)*(log t^2)^d * log t^2 ≤ t*exp (budget d t) := by
  have p : 0 < t := by linarith
  have l := pos T
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul p.ne' (exp_pos _).ne',log_exp,log_pow,
    log_pow,log_pow,log_pow,budget_eq d T]
  have a := nonneg T
  have v := dim D
  have w : log 64 ≤ 6 := by
    rw [show (64:ℝ)=2^6 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have e : ((d/2:ℕ):ℝ) = b d+1 := by rw [b]; ring
  rw [e]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) d),
    v.1,v.2.2,mul_le_mul_of_nonneg_right v.2.2 a,mul_le_mul_of_nonneg_right v.1 a,a]

theorem middle_size (D : 4 ≤ d) (T : 8 ≤ t)
    (u : 0 < r) (e : t=(N:ℝ)/r) (l : 1/log t ≤ gain d r t) :
    shallowSize d N r * log t^2 ≤ N*exp (budget d t) := by
  have v := dim D
  have dr : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have lp := pos T
  have tp : 0 < t := by linarith
  have n : (N:ℝ) = t*r := by rw [e,div_mul_cancel₀ _ (by positivity)]
  have q : (r:ℝ) ≤ (log t)^2*d := by
    have g := (div_le_div_iff₀ lp (by positivity : 0 < (r:ℝ))).mp l
    linarith only [g,mul_le_mul_of_nonneg_right v.2.1 (sq_nonneg (log t))]
  have l1 : (↑(max d r):ℝ)/d ≤ log t^2 := by
    apply (div_le_iff₀ dr).mpr
    rw [Nat.cast_max]
    exact max_le (le_mul_of_one_le_left dr.le (by nlinarith [big T])) q
  have l2 : (N:ℝ)/d ≤ t*log t^2 := by
    apply (div_le_iff₀ dr).mpr
    rw [n,mul_assoc]
    exact mul_le_mul_of_nonneg_left q tp.le
  have top : t ≤ (N:ℝ) := by
    rw [n]
    exact le_mul_of_one_le_right tp.le (by exact_mod_cast (u : 1 ≤ r))
  apply le_trans _ ((roll D T).trans (mul_le_mul_of_nonneg_right top (exp_pos _).le))
  rw [shallowSize]
  calc
    _ ≤ 64^d*(t*log t^2)^(d/2)*(log t^2)^(d-d/2) * log t^2 := by gcongr
    _ = _ := by
      rw [mul_pow,←mul_assoc ((64:ℝ)^d) (t^(d/2)),
        mul_assoc ((64:ℝ)^d*t^(d/2)),←pow_add,Nat.add_sub_of_le (Nat.div_le_self d 2)]

end
end EpsNets3D.Transversals.Profile
