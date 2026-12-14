module

public import EpsNetsAnalysis.Transversals.SwitchLine.Advance
public import EpsNetsAnalysis.Transversals.SwitchLine.Matrix

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset


variable {A B C Ω Ω' : Type}

open Mark Prob
variable [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
  {t r k : ℕ} {a b h p q ε η : ℝ} {w : Mark → ℝ}

variable [DecidableEq A] {m l u j i d : ℕ} {θ α v : ℝ}

def Window.rate (W : Window m θ p) := W.height / m

theorem Window.full (W : Window m θ p) : 1 < m := lt_of_le_of_lt (W.size.trans_le W.range) W.fits

theorem Window.rate_pos (W : Window m θ p) : 0 ≤ W.rate := by
  have v : (W.M:ℝ) ≤ m := Nat.cast_le.mpr W.fits.le
  exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr v)) (by positivity)

theorem Window.total_rate (W : Window m θ p) :
    (m:ℝ)*W.rate=W.height := mul_div_cancel₀ _ (by have := W.full;positivity)

def progress (G : Chip A) (m L : ℕ) :=
  ∀ {p θ ε : ℝ} (W : Window m θ p), 0 < ε → ε ≤ 1 → (m:ℝ)^2*ε ≤ 2 →
    ε ≤ θ*p → ∀ {Ω : Type} [Fintype Ω] (X : Draw A Ω), X.uniform θ p → ∀ d,
    volume X ε d + (Fintype.card A:ℝ)*W.rate*L ≤
      volume (X.after G) ε (d+L*m) ∧
    measured X d + (Fintype.card A:ℝ)*W.rate*(L-(ε*light θ p^m)⁻¹) ≤
      measured (X.after G) (d+L*m)

theorem step_measure {c a b v t : ℝ} (p : 0 < c) (l : c ≤ 1)
    (x : a+t*(v-c⁻¹) ≤ b) {B : ℝ} (y : a+t*v ≤ B) :
    a+t*(v+1-c⁻¹) ≤ b+c*(B-b) := by
  have eq : a+t*(v+1-c⁻¹)=(1-c)*(a+t*(v-c⁻¹))+c*(a+t*v) := by
    field_simp;ring
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left x (sub_nonneg.mpr l),mul_le_mul_of_nonneg_left y p.le]

theorem step_volume (X : Draw (A × Fin m) Ω) (G : Chip A) (W : Window m θ p)
    (r : X.uniform θ p) (e : 0 < ε) (h : ε ≤ 1) (s : (m:ℝ)^2*ε ≤ 2) (d : ℕ) :
    (Fintype.card A:ℝ)*W.height+
      (∑ i,volume ((X.along i).after G) ε d) ≤
      volume (X.after (chain (fun _ => G) (fun _ => sweep m))) ε (d+m) := by
  rw [Draw.chain_volume,←X.cross_volume (fun _ => G),←nsmul_eq_mul,←card_univ,
    ←sum_const,←sum_add_distrib]
  exact sum_le_sum fun a _ => W.advance (r.cross (fun _ => G) a) e h s _

theorem step_raw (X : Draw (A × Fin m) Ω) (G : Chip A) (r : X.uniform θ p)
    (s : 0 < θ*p) (v : 0 ≤ light θ p) (b : light θ p ≤ 1) (e : 0 < ε) (n : 1 < m) (d : ℕ) :
    (∑ i,measured ((X.along i).after G) d) + ε*light θ p^m *
      ((∑ i,volume ((X.along i).after G) ε d) - (∑ i,measured ((X.along i).after G) d)) ≤
      measured (X.after (chain (fun _ => G) (fun _ => sweep m))) (d+m) := by
  rw [Draw.chain_measured,←X.cross_volume (fun _ => G),←X.cross_measured (fun _ => G),
    ←sum_sub_distrib,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun a _ => recover_sum (r.cross (fun _ => G) a) s v b e n _

end
end EpsNets3D.Transversals.Switch
