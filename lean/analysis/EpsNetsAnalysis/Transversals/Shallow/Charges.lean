module

public import EpsNetsAnalysis.Transversals.Shallow.Swap

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Prob

variable {I : Type} [DecidableEq I] [Fintype I] {m d : ℕ} {A : I → Test d}

def score (s a b : ℝ) := (-s-2*s^2)*a + (s-2*s^2)*b

theorem bern_exp {s : ℝ} (l : 0 ≤ s) (u : s ≤ 1/2) :
    Real.exp (-s-2*s^2) + Real.exp (s-2*s^2) ≤ 2 := by
  have a : Real.exp (-s-2*s^2) ≤ 1-s := by
    rw [show -s-2*s^2 = -(s+2*s^2) by ring,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s+2*s^2)) (show 0 ≤ 1-s by linarith)
    nlinarith [mul_le_mul_of_nonneg_right u (sq_nonneg s)]
  have b : Real.exp (s-2*s^2) ≤ 1+s := by
    rw [show s-2*s^2 = -(-s+2*s^2) by ring,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-s+2*s^2)) (show 0 ≤ 1+s by linarith)
    nlinarith [pow_nonneg l 3]
  linarith

def charge (s : ℝ) (T : Finset (Bool × Fin m)) (i : Fin m) (b : Bool) :=
  Real.exp (score s (bit T (b,i)) (bit T (!b,i)))

theorem charge_avg {s : ℝ} (l : 0 ≤ s) (u : s ≤ 1/2)
    (T : Finset (Bool × Fin m)) (i : Fin m) :
    (bern (1/2) (by norm_num)).avg (charge s T i) ≤ 1 := by
  rw [bern_avg]
  have t : Real.exp ((-s-2*s^2)+(s-2*s^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  by_cases a : (true,i) ∈ T <;> by_cases b : (false,i) ∈ T <;>
    simp [charge,score,bit,a,b] <;> linarith [bern_exp l u]

def value (s : ℝ) (S : Finset I) (z : Pair I m) :=
  Real.exp (score s (panel z.1 S).card (panel z.2 S).card)

omit [Fintype I] in
theorem charge_prod (s : ℝ) (S : Finset I) (z : Pair I m) (b : Fin m → Bool) :
    value s S (swap b z) = ∏ i, charge s (panel (pool z) S) i (b i) := by
  simp only [value,charge,score,bit,panel_in,swap,panel_size,← Real.exp_sum,
    sum_add_distrib,←mul_sum]

theorem exp_sum {s : ℝ} (l : 0 ≤ s) (u : s ≤ 1/2)
    (T : Finset (Bool × Fin m)) :
    (coin m).avg (fun b => ∏ i, charge s T i (b i)) ≤ 1 := by
  rw [coin,product_avg _ (charge s T)]
  apply prod_le_one₀
  · intro i _
    rw [bern_avg]
    unfold charge
    positivity
  exact fun i _ => charge_avg l u T i

omit [Fintype I] in
theorem expected_pool {s : ℝ} (l : 0 ≤ s) (u : s ≤ 1/2) (H : Finset (Finset I))
    (f : Word I m → Finset I) (ok : ∀ x, f x ∈ H) (z : Pair I m) :
    (coin m).avg (fun b => value s (f (swap b z).1) (swap b z)) ≤
      (H.image (panel (pool z))).card := by
  let G := H.image (panel (pool z))
  let v := fun T (b : Fin m → Bool) => ∏ i, charge s T i (b i)
  have cap : (coin m).avg (fun b => ∑ T ∈ G, v T b) ≤ G.card := by
    rw [Law.avg_sum _ _ v]
    apply (sum_le_sum (s := G) fun T _ => exp_sum l u T).trans
    rw [sum_const,nsmul_eq_mul,mul_one]
  apply le_trans _ cap
  apply Law.avg_le
  intro b
  rw [charge_prod]
  exact single_le_sum (f := fun T => v T b) (fun T _ =>
    prod_nonneg fun i _ => (Real.exp_pos _).le) (mem_image_of_mem _ (ok _))

end
end EpsNets3D.Transversals.Shallow
