module

public import EpsNetsAnalysis.Transversals.Shallow.Parameters

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Real
variable {t : ℝ} {d : ℕ}

def envelope (d : ℕ) (t : ℝ) := (2^18*ell t^3)^d * t^(d/2)
def rate (d : ℕ) (t : ℝ) := 2^d * exp (-cut d t)

theorem exp_cut (d : ℕ) (T : 1 ≤ t) :
    exp (cut d t) * t = t^(d/2)*(2^20*ell t^3)^d := by
  have p : 0 < t := by linarith
  have l := ell_pos T
  unfold cut
  rw [sub_mul,one_mul,exp_add,exp_sub,exp_log p,exp_nat_mul,exp_nat_mul,exp_log p,exp_log (by positivity)]
  field_simp

theorem cost_limit (D : 4 ≤ d) (T : 1 ≤ t) :
    envelope d t * (2*rate d t) ≤ t := by
  have p : 0 < t := by linarith
  have l := ell_pos T
  unfold envelope rate
  rw [exp_neg,←mul_assoc _ _ (exp _ )⁻¹,←mul_assoc _ _ (exp _ )⁻¹,←div_eq_mul_inv,
    div_le_iff₀ (exp_pos _),mul_comm t,exp_cut _ T]
  have e : (2:ℝ) ≤ 2^d :=
    (pow_one _).ge.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have r : (2^18*ell t^3)^d * (2 * (2:ℝ)^d) ≤ (2^20*ell t^3)^d := by
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (2:ℝ)^d)) (by positivity :
      0 ≤ (2^18*ell t^3)^d)).trans
    rw [←mul_pow,←mul_pow]
    exact (congrArg (· ^ d) (show (2:ℝ)^18 * ell t ^ 3 * (2 * 2) = 2 ^ 20 * ell t ^ 3 by ring)).le
  linarith only [mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ t^(d/2))]

theorem rate_low (d : ℕ) (t : ℝ) : 0 < rate d t := by unfold rate;positivity

theorem rate_high (D : 4 ≤ d) (T : 1 ≤ t) : rate d t ≤ 1/2 := by
  have p : 0 < t := by linarith
  have a : 1 ≤ (2:ℝ)^18 * ell t ^ 3 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (ell_one T))
  have b : t ≤ t^(d/2) := (pow_one _).ge.trans (pow_le_pow_right₀ T (by omega))
  have h : t ≤ envelope d t := b.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ a))
  have k := (mul_le_mul_of_nonneg_right h (by have := rate_low d t;positivity : 0 ≤ 2*rate d t)).trans
    (cost_limit D T)
  have := (mul_le_mul_iff_right₀ p).mp (k.trans_eq (mul_one t).symm)
  linarith

theorem geometric {r : ℝ} (l : 0 ≤ r) (u : r ≤ 1/2)
    (U : Finset ℕ) (j : ℕ) (h : ∀ i ∈ U, j ≤ i) :
    ∑ i ∈ U, r^i ≤ 2 * r^j := by
  induction U using Finset.strongInductionOn generalizing j with
  | _ U ih =>
    by_cases ne : U.Nonempty
    · let k := U.min' ne
      have m : k ∈ U := min'_mem _ _
      have v := ih _ (erase_ssubset m) (k+1) (by
        intro i a
        obtain ⟨e,t⟩ := mem_erase.mp a
        exact Nat.succ_le_of_lt (lt_of_le_of_ne (min'_le _ _ t) e.symm))
      rw [←add_sum_erase U (fun i => r^i) m]
      rw [pow_succ] at v
      have a := pow_le_pow_of_le_one l (by linarith) (h _ m)
      nlinarith [mul_le_mul_of_nonneg_left u (pow_nonneg l k)]
    rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    positivity

end
end EpsNets3D.Transversals.Shallow
