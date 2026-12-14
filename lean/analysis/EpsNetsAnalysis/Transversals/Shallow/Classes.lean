module

public import EpsNetsAnalysis.Transversals.Shallow.Estimate
public import EpsNetsAnalysis.Transversals.Shallow.Costs

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Real
variable {t : ℝ} {d : ℕ}

def grade (d : ℕ) (t : ℝ) {I : Type} (S : Finset I) := ⌊(S.card:ℝ)/beta d t⌋₊

theorem beta_pos (d : ℕ) (T : 1 ≤ t) : 0 < beta d t := by
  linarith [beta_lower d T,Nat.cast_nonneg (α := ℝ) d]

theorem beta_high (D : 4 ≤ d) (T : 1 ≤ t) :
    beta d t ≤ 2048*d*(ell t)^3 := by
  have a : 0 < t := by linarith
  rw [beta,div_le_iff₀ a]
  have h := mul_le_mul_of_nonneg_right (sub_le_self (1:ℝ) (delta_bounds T).1.le)
    (Nat.cast_nonneg (batch d t) : (0:ℝ) ≤ batch d t)
  linarith only [batch_high D T,h]

theorem grade_mem {I : Type} (d : ℕ) (T : 1 ≤ t) (S : Finset I) :
    (grade d t S:ℝ)*beta d t ≤ S.card ∧ (S.card:ℝ) < (grade d t S+1)*beta d t := by
  have b := beta_pos d T
  exact ⟨(le_div_iff₀ b).mp (Nat.floor_le (by positivity)),(div_lt_iff₀ b).mp (Nat.lt_floor_add_one _)⟩

theorem grade_one {I : Type} (T : 1 ≤ t) (S : Finset I) (h : beta d t ≤ S.card) :
    1 ≤ grade d t S :=
  Nat.le_floor (by rw [Nat.cast_one];exact (one_le_div (beta_pos _ T)).mpr h)

theorem class_limit (D : 4 ≤ d) (T : 1 ≤ t) (j : ℕ)
    {A : Fin (batch d t) → Test d} {H : Finset (Finset (Fin (batch d t)))}
    (h : ∀ S ∈ H, Strict A S ∧ grade d t S = j) :
    (H.card:ℝ) ≤ envelope d t * ((2:ℝ)^j)^d := by
  let K := min (batch d t) ⌊((j:ℝ)+1)*beta d t⌋₊
  have b := beta_pos d T
  have m := batch_big d T
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have l : d ≤ K := le_min m.le (Nat.le_floor (by
    nlinarith [beta_lower d T,mul_nonneg (Nat.cast_nonneg j) b.le]))
  have a : ∀ S ∈ H, Strict A S ∧ S.card ≤ K := by
    intro S e
    obtain ⟨r,v⟩ := h S e
    have u := (grade_mem d T S).2
    rw [v] at u
    exact ⟨r,le_min (by simpa using card_le_univ S) (Nat.le_floor u.le)⟩
  have n : Fintype.card (Fin (batch d t)) = batch d t := Fintype.card_fin _
  have est := shallow (by rwa [n]) (by omega) l (by rw [n];exact min_le_left ..) a
  rw [n] at est
  let L := 2048*ell t^3
  have pos := ell_pos T
  have lp : 0 < L := by unfold L;positivity
  have tp : 0 < t := by linarith
  have up : (batch d t:ℝ)/d ≤ L*t :=
    (div_le_iff₀ dp).mpr (by unfold L;linarith only [batch_high D T])
  have v : (j:ℝ)+1 ≤ 2^j := by
    exact_mod_cast (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
  have low : (K:ℝ)/d ≤ L*2^j := by
    apply (div_le_iff₀ dp).mpr
    have c : K ≤ ⌊((j:ℝ)+1)*beta d t⌋₊ := min_le_right ..
    apply le_trans ((Nat.cast_le.mpr c).trans (Nat.floor_le (by positivity)))
    apply (mul_le_mul v (beta_high D T) b.le (by positivity)).trans
    exact le_of_eq (by unfold L;ring)
  apply est.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) up (d/2))
    (by positivity : 0 ≤ (64:ℝ)^d)) (pow_le_pow_left₀ (by positivity) low (d-d/2))
    (by positivity) (by positivity)).trans
  have l2 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  rw [mul_pow,mul_pow]
  calc
    _ = (64:ℝ)^d * (L^(d/2)*L^(d-d/2)) * t^(d/2) * (2^j)^(d-d/2) := by ring
    _ ≤ envelope d t * ((2:ℝ)^j)^d := by
      rw [←pow_add,Nat.add_sub_of_le (Nat.div_le_self d 2),←mul_pow]
      have x : (64:ℝ)*L ≤ 2^18*ell t^3 := by unfold L;nlinarith [pow_nonneg pos.le 3]
      unfold envelope
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) x _)
        (by positivity : 0 ≤ t^(d/2))) (pow_le_pow_right₀ l2 (Nat.sub_le ..)) (by positivity) (by positivity)

end
end EpsNets3D.Transversals.Shallow
