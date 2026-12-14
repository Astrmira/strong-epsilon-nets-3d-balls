module

public import EpsNetsAnalysis.Transversals.Shallow.DoubleCount
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Prob

variable {I : Type} {d : ℕ} [DecidableEq I] {A : I → Test d}
variable [Fintype I]
variable {p z : ℝ}

theorem geom_arithmetic {m K : ℝ} {d : ℕ} (a : 0 < (d:ℝ)) (b : 0 < K) (c : 0 < m) :
    (64:ℝ)^d * (m/d)^(d/2) * (K/d)^(d-d/2) * (d/(2*K))^d * (K/m)^(d/2) = 32^d := by
  calc
    _ = 64^d * ((m/d)^(d/2) * (K/m)^(d/2)) * (K/d)^(d-d/2) * (d/(2*K))^d := by ring
    _ = 64^d * ((K/d)^(d/2) * (K/d)^(d-d/2)) * (d/(2*K))^d := by
      rw [←mul_pow,show m/d * (K/m) = K/d by field_simp]
      ring
    _ = 32^d := by
      rw [←pow_add,Nat.add_sub_of_le (Nat.div_le_self d 2),←mul_pow,←mul_pow,
        show 64 * (K/d) * (d/(2*K)) = 32 by field_simp;ring]

theorem exp_control {d : ℕ} (u : 0 < d) :
    2 * Real.exp 1^(2*d) * 2^d ≤ (32:ℝ)^d := by
  have e : Real.exp 1 ^ 2 ≤ 8 := by
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
  have v : (2:ℝ) ≤ 2^d := (pow_one (2:ℝ)).ge.trans (pow_le_pow_right₀ (by norm_num) u)
  rw [pow_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul v
    (pow_le_pow_left₀ (sq_nonneg _) e d) (by positivity) (by positivity))
    (by positivity : (0:ℝ) ≤ 2^d)).trans
  rw [←mul_pow,←mul_pow]
  norm_num

theorem regular_bound {H : Finset (Finset I)} {K : ℕ} (h : Regular A univ)
    (n : d < Fintype.card I) (u : 0 < d) (l : d ≤ K) (top : K ≤ Fintype.card I)
    (trace : ∀ S ∈ H, Strict A S ∧ S.card ≤ K) :
    (H.card:ℝ) ≤ (64:ℝ)^d * ((Fintype.card I:ℝ)/d)^(d/2) * ((K:ℝ)/d)^(d-d/2) := by
  let p := (d:ℝ)/(2*K)
  let z := (K:ℝ)/Fintype.card I
  have a : 0 < (d:ℝ) := by exact_mod_cast u
  have b : 0 < (K:ℝ) := by exact_mod_cast u.trans_le l
  have c : 0 < (Fintype.card I:ℝ) := by exact_mod_cast u.trans n
  have l' : (d:ℝ) ≤ K := by exact_mod_cast l
  have t : (K:ℝ) ≤ Fintype.card I := by exact_mod_cast top
  have pp : 0 < p := by unfold p; positivity
  have pq : p ≤ 1/2 := by unfold p;rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
  have zp : 0 < z := by unfold z; positivity
  have zu : z ≤ 1 := (div_le_one c).mpr t
  have g : p*K ≤ (d:ℝ)/2 := by unfold p;apply le_of_eq;field_simp
  have r : p*z*Fintype.card I ≤ d := by
    have e : p*z*Fintype.card I = (d:ℝ)/2 := by unfold p z;field_simp
    linarith
  have w := double_count h n ⟨pp.le,by linarith⟩ K zp.le zu
  have v := w.trans (mul_le_mul_of_nonneg_left (term_bound ⟨pp.le,pq⟩ zp.le g r) (by norm_num))
  have e : (planes A K).card * p^d * z^(d/2) ≤ 2 * Real.exp 1^(2*d) := by
    apply le_of_mul_le_mul_right _ (pow_pos (show 0 < 1-p by linarith) K)
    linarith only [v]
  have count : (H.card:ℝ) ≤ (planes A K).card * (2:ℝ)^d := by
    exact_mod_cast sites_bound h n trace
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos pp d) (pow_pos zp (d/2)))
  conv_rhs => rw [←mul_assoc,geom_arithmetic a b c]
  have useful := mul_le_mul_of_nonneg_right e (show (0:ℝ) ≤ 2^d by positivity)
  apply (mul_le_mul_of_nonneg_right count (mul_pos (pow_pos pp d) (pow_pos zp (d/2))).le).trans
  apply le_trans _ (exp_control u)
  linarith only [useful]

/-- 总稿的浅迹估计 S4，按带标号位置计数，允许点重合。 -/
theorem shallow {H : Finset (Finset I)} {K : ℕ}
    (n : d < Fintype.card I) (u : 0 < d) (l : d ≤ K) (top : K ≤ Fintype.card I)
    (trace : ∀ S ∈ H, Strict A S ∧ S.card ≤ K) :
    (H.card:ℝ) ≤ (64:ℝ)^d * ((Fintype.card I:ℝ)/d)^(d/2) * ((K:ℝ)/d)^(d-d/2) := by
  obtain ⟨B,h,v⟩ := preserve A H fun _ m => (trace _ m).1
  exact regular_bound h n u l top fun S m => ⟨v _ m,(trace _ m).2⟩

end
end EpsNets3D.Transversals.Shallow
