module

public import EpsNetsAnalysis.Transversals.Shallow.Parameters

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Real
variable {t : ℝ} {d : ℕ}

def upper (d : ℕ) (t : ℝ) :=
  t * ((((d/2:ℕ):ℝ)-1)*log t + 80*d*(1+log (log (4*t))))

theorem delta_log (T : 1 ≤ t) : delta t * log t ≤ 1 := by
  have a : 0 < t := by linarith
  rw [delta,one_div,inv_mul_le_iff₀ (ell_pos T),mul_one]
  exact log_le_log a (by linarith : t ≤ 4*t)

theorem cut_bound (D : 4 ≤ d) (T : 1 ≤ t) :
    t * cut d t / (1-delta t) + t ≤ upper d t := by
  let k := ((d/2:ℕ):ℝ)-1
  have kp : 0 ≤ k := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ d/2 by omega))
  have ku : k ≤ d := by
    unfold k
    linarith [(Nat.cast_le.mpr (Nat.div_le_self d 2) : ((d/2:ℕ):ℝ) ≤ d)]
  have p := ell_pos T
  have lp := log_nonneg (ell_one T)
  have dp : 4 ≤ (d:ℝ) := by exact_mod_cast D
  have te : 0 < t := by linarith
  have e : 1/5 ≤ 1-delta t := by linarith [(delta_bounds T).2]
  have f : log (2^20*ell t^3) ≤ 14+3*log (ell t) := by
    rw [log_mul (by norm_num) (by positivity),log_pow,log_pow]
    push_cast
    linarith [log_two_lt_d9]
  have cap : cut d t ≤ (k*log t+80*d*(1+log (ell t))-1)*(1-delta t) := by
    have h : 0 ≤ 80*d*(1+log (ell t))-1 := by nlinarith
    have z := mul_le_mul_of_nonneg_left e h
    have g := mul_le_mul_of_nonneg_left f (Nat.cast_nonneg d : 0 ≤ (d:ℝ))
    have w := mul_le_mul_of_nonneg_left (delta_log T) kp
    change k*log t + d*log (2^20*ell t^3) ≤ _
    linarith only [ku,dp,z,g,w,mul_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ)) lp]
  change t * cut d t / (1-delta t) + t ≤ t*(k*log t+80*d*(1+log (ell t)))
  rw [←le_sub_iff_add_le,div_le_iff₀ (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left cap te.le]

end
end EpsNets3D.Transversals.Shallow
