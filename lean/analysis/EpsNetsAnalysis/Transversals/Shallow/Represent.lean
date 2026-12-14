module

public import EpsNetsAnalysis.Transversals.Shallow.Estimate
public import EpsNetsAnalysis.Transversals.Shallow.Parameters
public import EpsNetsAnalysis.Transversals.Shallow.Relative

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Real
variable {t : ℝ} {d : ℕ}

theorem room (d : ℕ) (T : 1 ≤ t) :
    (2^18 * t * (ell t)^3)^d < exp (delta t ^ 2 * batch d t / (16*t)) := by
  have a : 0 < t := by linarith
  have l := ell_pos T
  have u : log t ≤ ell t := log_le_log a (by linarith : t ≤ 4*t)
  have v : 2*log 2 ≤ ell t := by rw [←log_four_eq];exact log_le_log (by norm_num) (by linarith : 4 ≤ 4*t)
  have w : log (2^18 * t * (ell t)^3) ≤ 13 * ell t := by
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) a.ne',log_pow,log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos l]
  rw [← log_lt_log_iff (by positivity) (exp_pos _),log_exp,log_pow]
  apply (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg d)).trans_lt
  have k : 64*((d:ℝ)+1)*ell t ≤ delta t^2 * batch d t / (16*t) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (batch_low _ _) (sq_nonneg _))
    apply le_of_eq
    unfold delta
    field_simp
    ring
  apply lt_of_lt_of_le _ k
  nlinarith [mul_nonneg (Nat.cast_nonneg d) l.le]

open Prob

variable {I : Type} [DecidableEq I] [Fintype I] {A : I → Test d}

omit [Fintype I] in
theorem growth_pool (D : 4 ≤ d) (T : 1 ≤ t) (H : Finset (Finset I))
    (h : ∀ S ∈ H, Strict A S) (z : Pair I (batch d t)) :
    ((H.image (panel (pool z))).card:ℝ) ≤ (2^18 * t * (ell t)^3)^d := by
  let J := Bool × Fin (batch d t)
  have c : Fintype.card J = 2 * batch d t := by simp [J]
  have n : d < Fintype.card J := by rw [c];have := batch_big d T;omega
  have a : 0 < d := by omega
  apply le_trans (shallow (A := A ∘ pool z) n a n.le le_rfl (by
    intro S m
    obtain ⟨U,v,rfl⟩ := mem_image.mp m
    exact ⟨panel_strict _ (h U v),card_le_univ _⟩))
  rw [mul_assoc,←pow_add,Nat.add_sub_of_le (Nat.div_le_self d 2),←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [c,Nat.cast_mul,Nat.cast_ofNat,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [batch_high D T]

theorem represent (D : 4 ≤ d) (T : 1 ≤ t) (P : Law I) (H : Finset (Finset I))
    (h : ∀ S ∈ H, Strict A S) :
    ∃ x : Word I (batch d t), ∀ S ∈ H, 1/t ≤ mass P S → beta d t ≤ (panel x S).card :=
  relative_sample P H (delta_bounds T).1 (by linarith [(delta_bounds T).2])
    (by linarith) (growth_pool D T H h) (room d T)

end
end EpsNets3D.Transversals.Shallow
