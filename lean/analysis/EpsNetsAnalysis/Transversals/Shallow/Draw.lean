module

public import EpsNetsAnalysis.Transversals.Shallow.Support
public import EpsNetsAnalysis.Transversals.Probability.Cross

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Prob

variable {I : Type} {d h : ℕ} [DecidableEq I] [Fintype I] {p z : ℝ}

def chosen (y : I → Bool) : Finset I := univ.filter fun i => y i

omit [DecidableEq I] in
theorem chosen_mem {y : I → Bool} {i : I} : i ∈ chosen y ↔ y i = true := by simp [chosen]

def draws (I : Type) [DecidableEq I] [Fintype I] {p : ℝ} (q : 0 ≤ p ∧ p ≤ 1) :=
  product (fun _ : I => bern p q)

omit [Fintype I] [DecidableEq I] in
theorem gen_bound (U : Finset I) (h : ℕ) (l : 0 ≤ z) (u : z ≤ 1) :
    (small U h).card * z^h ≤ (1+z)^U.card := by
  have f : ∑ S ∈ U.powerset, z^S.card = (1+z)^U.card := by
    rw [← prod_const,show (∏ _ ∈ U, (1+z)) = ∏ _ ∈ U, (z+1) by simp [add_comm]]
    rw [prod_add]
    simp
  rw [←f,← nsmul_eq_mul,←sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show small U h ⊆ U.powerset from filter_subset _ _)
    (f := fun S => z^S.card) (fun _ _ _ => pow_nonneg l _))
  exact sum_le_sum fun _ m => pow_le_pow_of_le_one l u (mem_filter.mp m).2

theorem gen_mean (q : 0 ≤ p ∧ p ≤ 1) (z : ℝ) :
    (draws I q).avg (fun y => (1+z)^(chosen y).card) = (1+p*z)^Fintype.card I := by
  let f := fun _ : I => fun b : Bool => if b then 1+z else 1
  have e (y : I → Bool) : (1+z)^(chosen y).card = ∏ i, f i (y i) := by
    rw [← prod_const,chosen,prod_filter]
  have a (i : I) : (bern p q).avg (f i) = 1+p*z := by
    rw [bern_avg]
    simp [f]
    ring
  simp_rw [e]
  rw [draws,product_avg _ f]
  simp [a]

theorem plane_pr (q : 0 ≤ p ∧ p ≤ 1) {F : Plane I} (u : Disjoint F.1 F.2) :
    (draws I q).pr (fun y => supports (chosen y) F) = p^F.1.card*(1-p)^F.2.card := by
  have obs_in (y : I → Bool) : (∏ i ∈ F.1, obs (y i)) =
      if F.1 ⊆ chosen y then 1 else 0 := by
    split
    next a => exact prod_eq_one fun i m => by simp [obs,chosen_mem.mp (a m)]
    next a =>
      obtain ⟨i,m,e⟩ := not_subset.mp a
      exact prod_eq_zero m (by simp [obs,mt chosen_mem.mpr e])
  have obs_out (y : I → Bool) : (∏ i ∈ F.2, (1-obs (y i))) =
      if Disjoint F.2 (chosen y) then 1 else 0 := by
    split
    next a =>
      exact prod_eq_one fun i m => by simp [obs,mt chosen_mem.mpr (disjoint_left.mp a m)]
    next a =>
      obtain ⟨i,m,e⟩ := not_disjoint_iff.mp a
      exact prod_eq_zero m (by simp [obs,chosen_mem.mp e])
  have rep (y : I → Bool) : (if supports (chosen y) F then (1:ℝ) else 0) =
      (∏ i ∈ F.1, obs (y i)) * ∏ i ∈ F.2, (1-obs (y i)) := by
    rw [obs_in,obs_out]
    by_cases a : F.1 ⊆ chosen y <;> by_cases b : Disjoint F.2 (chosen y) <;> simp [supports,a,b]
  unfold Law.pr draws
  simp_rw [rep]
  rw [cross_disjoint _ _ _ (fun _ => obs) (fun _ x => 1-obs x) u,
    product_part _ _ (fun _ => obs),product_part _ _ (fun _ x => 1-obs x)]
  simp [bern_avg,obs]

end
end EpsNets3D.Transversals.Shallow
