module

public import EpsNetsAnalysis.Transversals.FiniteLaw.Joint

@[expose] public section

namespace EpsNets3D.Transversals.Prob
noncomputable section
open scoped Classical
open Finset


variable {A B U V Ω Ω' I J : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
    [Fintype I] [Fintype J]

namespace Law

variable (P : Law Ω) {x b t θ u : ℝ}

theorem atom_floor (P : Law Ω) :
    ∃ p : ℝ,0 < p ∧ ∀ i,0 < P.mass i → p ≤ P.mass i := by
  have h : (univ.filter fun i => 0 < P.mass i).Nonempty := by
    by_contra! n
    have q : ∀ i,P.mass i ≤ 0 := by simpa using n
    have z := sum_nonpos (s:=univ) fun i _ => q i
    rw [P.total] at z;norm_num at z
  obtain ⟨i,l,r⟩ := exists_min_image _ P.mass h
  exact ⟨_,(mem_filter.mp l).2,fun j g => r j (mem_filter.mpr ⟨mem_univ _,g⟩)⟩

theorem laplace (P : Law Ω) (Z : Ω → ℝ) (z : ∀ i,0 ≤ Z i)
    (e : 0 ≤ θ) (p : 0 < u) (m : ∀ i,0 < P.mass i → u ≤ P.mass i) :
    P.avg (fun i => Real.exp (-(θ*Z i))) ≤
      1 - θ*P.avg Z/(1+θ*P.avg Z/u) := by
  have a : 0 ≤ P.avg Z := sum_nonneg fun i _ => mul_nonneg (P.nonneg _) (z i)
  have b : 0 < 1+θ*P.avg Z/u := by positivity
  have l : P.avg (fun i => θ*Z i/(1+θ*P.avg Z/u)) =
      θ*P.avg Z/(1+θ*P.avg Z/u) := by
    simp only [div_eq_mul_inv,avg_right,avg_mul]
  rw [←l,← P.avg_const 1,←avg_sub]
  apply sum_le_sum
  intro i _
  rcases (P.nonneg i).eq_or_lt with g|g
  · simp [←g]
  apply mul_le_mul_of_nonneg_left _ g.le
  have y : θ*Z i ≤ θ*P.avg Z/u := by
    rw [le_div_iff₀ p,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ e
    rw [mul_comm (Z i)]
    exact (mul_le_mul_of_nonneg_right (m i g) (z i)).trans
      (single_le_sum (f:=fun j => P.mass j*Z j)
        (fun j _ => mul_nonneg (P.nonneg _) (z j)) (mem_univ i))
  have v := mul_nonneg e (z i)
  have d : 0 < 1+θ*Z i := by positivity
  simp only [avg_const,Real.exp_neg]
  calc
    _ ≤ (1+θ*Z i)⁻¹ := (inv_le_inv₀ (Real.exp_pos _) d).mpr (by linarith [Real.add_one_le_exp (θ*Z i)])
    _ = 1-θ*Z i/(1+θ*Z i) := by field_simp;ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_left v d (by linarith)) _

end Law

end
end EpsNets3D.Transversals.Prob
