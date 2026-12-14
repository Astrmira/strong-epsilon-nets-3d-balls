module

public import EpsNetsAnalysis.Transversals.Probability.Law

@[expose] public section

namespace EpsNets3D.Transversals.Prob
noncomputable section
open scoped Classical
open Finset


/-- 实参数的一次二值试验。 -/
def chance (p : ℝ) (x : Bool) := if x then p else 1-p
def obs (x : Bool) : ℝ := if x then 1 else 0
def sign (x : Bool) : ℝ := if x then 1 else -1

def bern (p : ℝ) (h : 0 ≤ p ∧ p ≤ 1) : Law Bool where
  mass := chance p
  nonneg x := by cases x;exact sub_nonneg.mpr h.2;exact h.1
  total := by rw [Fintype.sum_bool];simp [chance]

theorem bern_avg {p : ℝ} {h : 0 ≤ p ∧ p ≤ 1} (f : Bool → ℝ) :
    (bern p h).avg f = p * f true + (1-p) * f false := by
  rw [Law.avg,Fintype.sum_bool];rfl

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

/-- 有限独立乘积，因子分布可以各不相同。 -/
def product (P : I → Law X) : Law (I → X) where
  mass x := ∏ i, (P i).mass (x i)
  nonneg x := prod_nonneg fun i _ => (P i).nonneg _
  total := by
    rw [← Fintype.prod_sum (fun i x => (P i).mass x)]
    simp only [Law.total,prod_const_one]

theorem product_avg (P : I → Law X) (f : I → X → ℝ) :
    (product P).avg (fun x => ∏ i, f i (x i)) = ∏ i, (P i).avg (f i) := by
  simp only [product,Law.avg,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (P i).mass x * f i x)).symm

theorem product_part (P : I → Law X) (S : Finset I) (f : I → X → ℝ) :
    (product P).avg (fun x => ∏ i ∈ S, f i (x i)) = ∏ i ∈ S, (P i).avg (f i) := by
  let g i y := if i ∈ S then f i y else 1
  have a (x : I → X) : (∏ i, g i (x i)) = ∏ i ∈ S, f i (x i) := by
    simpa only [univ_inter] using prod_ite_mem univ S (fun i => f i (x i))
  have b (i) : (P i).avg (g i) = if i ∈ S then (P i).avg (f i) else 1 := by
    by_cases h : i ∈ S <;> simp [g,h]
  have t := product_avg P g
  simp_rw [a,b] at t
  rwa [prod_ite_mem,univ_inter] at t

theorem bern_center {p q : ℝ} {h : 0 ≤ p ∧ p ≤ 1} :
    (bern p h).avg (fun x => obs x - q) = p-q := by
  rw [bern_avg];simp [obs];ring

theorem bern_square {p : ℝ} {h : 0 ≤ p ∧ p ≤ 1} :
    (bern p h).avg (fun x => (obs x - p)^2) = p*(1-p) := by
  rw [bern_avg];simp [obs];ring

theorem product_positive (P : I → Law X) (h : ∀ i x, 0 < (P i).mass x) (x) :
    0 < (product P).mass x := prod_pos fun i _ => h i _

end
end EpsNets3D.Transversals.Prob
