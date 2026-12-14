module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Real
variable {t : ℝ} {d : ℕ}

def ell (t : ℝ) := log (4*t)
def delta (t : ℝ) := 1/ell t
def batch (d : ℕ) (t : ℝ) := ⌈1024*((d:ℝ)+1)*t*(ell t)^3⌉₊
def beta (d : ℕ) (t : ℝ) := (1-delta t)*(batch d t)/t
def cut (d : ℕ) (t : ℝ) := (((d/2:ℕ):ℝ)-1)*log t + d*log (2^20*(ell t)^3)
def drawsNeeded (d : ℕ) (t : ℝ) := ⌈t*cut d t/(1-delta t)⌉₊

theorem log_floor (T : 1 ≤ t) : 5/4 ≤ ell t := by
  apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ) < 4) (by linarith : 4 ≤ 4*t))
  rw [log_four_eq]
  linarith [log_two_gt_d9]

theorem ell_one (T : 1 ≤ t) : 1 ≤ ell t := by linarith [log_floor T]
theorem ell_pos (T : 1 ≤ t) : 0 < ell t := by linarith [ell_one T]

theorem delta_bounds (T : 1 ≤ t) : 0 < delta t ∧ delta t ≤ 4/5 := by
  exact ⟨div_pos one_pos (ell_pos T),(div_le_iff₀ (ell_pos T)).mpr (by linarith [log_floor T])⟩

theorem batch_low (d : ℕ) (t : ℝ) :
    1024*((d:ℝ)+1)*t*(ell t)^3 ≤ batch d t := Nat.le_ceil _

theorem batch_min (T : 1 ≤ t) (d : ℕ) : 1024*((d:ℝ)+1)*t ≤ batch d t := by
  have a : 0 < t := by linarith
  exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (ell_one T))).trans (batch_low d t)

theorem batch_high (D : 4 ≤ d) (T : 1 ≤ t) :
    (batch d t:ℝ) ≤ 2048*d*t*(ell t)^3 := by
  have a : 0 < t := by linarith
  have r := ell_pos T
  have b : 4 ≤ (d:ℝ) := by exact_mod_cast D
  apply le_trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1024*((d:ℝ)+1)*t*(ell t)^3)).le
  have high : 1 ≤ t * (ell t)^3 := one_le_mul_of_one_le_of_one_le T (one_le_pow₀ (ell_one T))
  nlinarith [mul_le_mul_of_nonneg_right b (by linarith : 0 ≤ t*(ell t)^3)]

theorem beta_lower (d : ℕ) (T : 1 ≤ t) : d+1 ≤ beta d t := by
  have a : 0 < t := by linarith
  apply (le_div_iff₀ a).mpr
  have h : 1/5 ≤ 1-delta t := by linarith [(delta_bounds T).2]
  have k := mul_le_mul h (batch_min T d) (by positivity) (by linarith)
  linarith [mul_nonneg (Nat.cast_nonneg d) a.le]

theorem batch_big (d : ℕ) (T : 1 ≤ t) : d < batch d t := by
  have e := batch_min T d
  have g := mul_le_mul_of_nonneg_left T (Nat.cast_nonneg d : 0 ≤ (d:ℝ))
  exact_mod_cast (show (d:ℝ) < batch d t by linarith [Nat.cast_nonneg (α := ℝ) d])

theorem cut_pos (D : 4 ≤ d) (T : 1 ≤ t) : 0 < cut d t := by
  have l : (1:ℝ) ≤ ((d/2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ d/2 by omega)
  have a : (1:ℝ) < 2^20 * ell t ^ 3 :=
    one_lt_mul_of_lt_of_le (by norm_num) (one_le_pow₀ (ell_one T))
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr l) (log_nonneg T))
    (mul_pos (by exact_mod_cast (show 0 < d by omega)) (log_pos a))

end
end EpsNets3D.Transversals.Shallow
