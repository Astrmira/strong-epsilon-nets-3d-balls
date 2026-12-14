module

public import EpsNetsAnalysis.Transversals.Probability.Bias

@[expose] public section

namespace EpsNets3D.Transversals.Prob
noncomputable section
open scoped Classical
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {X : Type} [Fintype X]

def restrict (S : Finset I) (f : I → X → ℝ) (i : I) (x : X) := if i ∈ S then f i x else 1

omit [Fintype X] in
theorem extend_prod (S : Finset I) (f : I → X → ℝ) (x : I → X) :
    (∏ i, restrict S f i (x i)) = ∏ i ∈ S, f i (x i) := by
  simpa only [restrict,univ_inter] using prod_ite_mem univ S (fun i => f i (x i))

theorem cross_avg (P : I → Law X) (S T : Finset I) (f g : I → X → ℝ) :
    (product P).avg (fun x => (∏ i ∈ S, f i (x i)) * ∏ i ∈ T, g i (x i)) =
      ∏ i, (P i).avg (fun x => restrict S f i x * restrict T g i x) := by
  have e := product_avg P (fun i x => restrict S f i x * restrict T g i x)
  simp_rw [prod_mul_distrib,extend_prod] at e
  exact e

theorem cross_zero (P : I → Law X) (S T : Finset I) (f g : I → X → ℝ)
    (miss : ∃ i ∈ S, i ∉ T ∧ (P i).avg (f i) = 0) :
    (product P).avg (fun x => (∏ i ∈ S, f i (x i)) * ∏ i ∈ T, g i (x i)) = 0 := by
  obtain ⟨i,hi,ni,h⟩ := miss
  rw [cross_avg]
  apply prod_eq_zero (mem_univ i)
  simpa only [restrict,ite_eq_left hi,ite_eq_right ni,mul_one] using h

theorem cross_same (P : I → Law X) (S : Finset I) (f g : I → X → ℝ) :
    (product P).avg (fun x => (∏ i ∈ S, f i (x i)) * ∏ i ∈ S, g i (x i)) =
      ∏ i ∈ S, (P i).avg (fun x => f i x * g i x) := by
  simp_rw [← prod_mul_distrib]
  exact product_part P S (fun i x => f i x * g i x)

theorem cross_disjoint (P : I → Law X) (S T : Finset I) (f g : I → X → ℝ) (d : Disjoint S T) :
    (product P).avg (fun x => (∏ i ∈ S, f i (x i)) * ∏ i ∈ T, g i (x i)) =
      (product P).avg (fun x => ∏ i ∈ S, f i (x i)) *
      (product P).avg (fun x => ∏ i ∈ T, g i (x i)) := by
  rw [cross_avg,product_part,product_part]
  have eq (i) : (P i).avg (fun x => restrict S f i x * restrict T g i x) =
      (if i ∈ S then (P i).avg (f i) else 1) * (if i ∈ T then (P i).avg (g i) else 1) := by
    by_cases a : i ∈ S
    · simp [restrict,a,disjoint_left.mp d a]
    by_cases b : i ∈ T <;> simp [restrict,a,b]
  simp_rw [eq]
  rw [prod_mul_distrib,prod_ite_mem,prod_ite_mem,univ_inter,univ_inter]

end
end EpsNets3D.Transversals.Prob
