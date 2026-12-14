module

public import EpsNetsAnalysis.Transversals.Sphere.Basis

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

variable {A B : Type} {m k e : ℕ}

namespace Wire

open Filter Topology Real

namespace Sphere
open Profile
variable {d b : ℕ}

abbrev Double (b : ℕ) := Fin b × Bool

def mass (s : Fin b → ℝ) (S : Finset (Double b)) :=
  ∏ j ∈ univ \ S, -s j.1

def poly (s : Fin b → ℝ) :=
  coeff (2*b) (univ : Finset (Double b)).powerset card (mass s)

def loss (s : Fin b → ℝ) (u : ℝ) := ∏ i, (u-s i)^2

theorem double_card (b : ℕ) : Fintype.card (Double b) = 2*b := by
  simp [Double, Nat.mul_comm]

theorem poly_dot (s : Fin b → ℝ) (u : ℝ) :
    inner (poly s) (point b u) = (denom b u)⁻¹ * loss s u := by
  unfold point
  rw [scale_right,poly,coeff_dot _ _ _ _ (fun j _ => by
    simpa only [double_card] using card_le_univ j)]
  congr 1
  have l : loss s u = ∏ j : Double b, (u + -s j.1) := by
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool,loss,sub_eq_add_neg,pow_two]
  rw [l,prod_add]
  apply sum_congr rfl
  intro i _
  rw [prod_const,mul_comm]
  rfl

theorem mass_nonneg {s : Fin b → ℝ} (q : ∀ i,0 < s i) (S : Finset (Double b))
    {i : ℕ} (e : S.card = 2*i) : 0 ≤ mass s S := by
  unfold mass
  rw [prod_neg,card_sdiff_of_subset (subset_univ _),card_univ,double_card,e,
    ←Nat.mul_sub_left_distrib,pow_mul]
  norm_num
  exact prod_nonneg fun j _ => (q _).le

theorem poly_even {s : Fin b → ℝ} (q : ∀ i,0 < s i) {i : Fin (2*b+1)} {k : ℕ}
    (a : i.val=2*k) : 0 ≤ poly s i := by
  unfold poly coeff
  exact div_nonneg (sum_nonneg fun j hj => mass_nonneg q _ ((mem_filter.mp hj).2.trans a))
    (root_pos i).le

theorem poly_last (s : Fin b → ℝ) : poly s (Fin.last (2*b)) = 1 := by
  unfold poly coeff
  have a : univ ∈ ((univ : Finset (Double b)).powerset.filter fun j => j.card=(Fin.last (2*b)).val) := by simp [Nat.mul_comm]
  rw [sum_eq_single_of_mem univ a]
  · simp [mass,root]
  intro j h n
  have t := (mem_filter.mp h).2
  have e : j.card = (univ : Finset (Double b)).card := by
    rw [card_univ,double_card]
    exact t
  exact (n (eq_of_subset_of_card_le (subset_univ _) e.ge)).elim

theorem poly_positive {s : Fin b → ℝ} (q : ∀ i,0 < s i) :
    0 < inner (normal b) (poly s) := by
  refine sum_pos' (fun i _ => ?_) ⟨Fin.last _,mem_univ _,?_⟩
  · by_cases h : ∃ k, i.val=2*k
    · obtain ⟨k,a⟩ := h
      exact mul_nonneg (normal_nonneg i) (poly_even q a)
    have z : normal b i=0 := by
      unfold normal coeff
      rw [sum_eq_zero,zero_div]
      intro j hj
      exact (h ⟨j,(mem_filter.mp hj).2.symm⟩).elim
    rw [z,zero_mul]
  rw [normal_last,poly_last]
  norm_num

theorem poly_cont {s : ℝ → Fin b → ℝ} (q : ∀ i, Continuous (fun t => s t i))
    (i : Fin (2*b+1)) : Continuous (fun t => poly (s t) i) := by
  unfold poly coeff mass
  exact (continuous_finsetSum _ fun j _ =>
    continuous_finsetProd _ fun k _ => (q k.1).neg).div_const _

end Sphere

end Wire

end
end EpsNets3D.Transversals.Switch
