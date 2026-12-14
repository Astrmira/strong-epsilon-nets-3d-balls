module

public import EpsNetsAnalysis.Transversals.Sphere.Rotate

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

def root (d k : ℕ) := Real.sqrt (d.choose k)
def basis (d : ℕ) (u : ℝ) : Pt (d+1) := fun i => root d i*u^i.val

theorem root_pos (i : Fin (d+1)) : 0 < root d i :=
  sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ i.isLt)))

theorem basis_dot (d : ℕ) (u : ℝ) :
    inner (basis d u) (basis d u) = (1+u^2)^d := by
  rw [add_comm 1,add_pow]
  unfold inner basis
  rw [Fin.sum_univ_eq_sum_range (fun i => root d i*u^i*(root d i*u^i))]
  apply sum_congr rfl
  intro i _
  rw [one_pow,mul_one,←pow_two,mul_pow,root,sq_sqrt (by positivity),←pow_mul,←pow_mul,Nat.mul_comm]
  ring

def denom (b : ℕ) (u : ℝ) := (1+u^2)^b

theorem denom_pos (b : ℕ) (u : ℝ) : 0 < denom b u := by unfold denom; positivity

def point (b : ℕ) (u : ℝ) : Pt (2*b+1) := fun i => (denom b u)⁻¹ * basis (2*b) u i

theorem point_norm (b : ℕ) (u : ℝ) : inner (point b u) (point b u) = 1 := by
  unfold point
  rw [scale,scale_right,basis_dot,show 2*b=b+b by omega,pow_add]
  have := (denom_pos b u).ne'
  change (denom b u)⁻¹ * ((denom b u)⁻¹ * (denom b u*denom b u))=1
  field_simp

/-- 按幂次合并同类项，除以基向量中的二项式因子。 -/
def coeff {I : Type} (d : ℕ) (U : Finset I) (n : I → ℕ) (w : I → ℝ) : Pt (d+1) :=
  fun i => (∑ j ∈ U with n j=i.val, w j)/root d i

theorem coeff_dot {I : Type} (d : ℕ) (U : Finset I) (n : I → ℕ) (w : I → ℝ)
    (h : ∀ j ∈ U,n j ≤ d) (u : ℝ) :
    inner (coeff d U n w) (basis d u) = ∑ j ∈ U, w j*u^(n j) := by
  calc
    _ = ∑ i ∈ range (d+1), ∑ j ∈ U with n j=i, w j*u^(n j) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro i _
      dsimp only [coeff,basis]
      have a := root_pos i
      rw [←mul_assoc,div_mul_cancel₀ _ a.ne',sum_mul]
      refine sum_congr rfl fun j hj => ?_
      rw [(mem_filter.mp hj).2]
    _ = _ := sum_fiberwise_of_maps_to (g:=n)
      (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (h _ hj))) _

def normal (b : ℕ) := coeff (2*b) (range (b+1)) (2*·) (fun j => (b.choose j:ℝ))

theorem normal_dot (b : ℕ) (u : ℝ) : inner (normal b) (point b u) = 1 := by
  have l : inner (normal b) (basis (2*b) u) = denom b u := by
    rw [normal,coeff_dot _ _ _ _ (by intro j h; have := mem_range.mp h;omega),
      denom,add_comm 1,add_pow]
    apply sum_congr rfl
    intro i _
    rw [one_pow,mul_one,←pow_mul,mul_comm]
  unfold point
  rw [scale_right,l,inv_mul_cancel₀ (denom_pos _ _).ne']

theorem normal_nonneg (i : Fin (2*b+1)) : 0 ≤ normal b i := by
  unfold normal coeff
  exact div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (root_pos i).le

theorem normal_at (j : ℕ) (hj : j ≤ b) :
    normal b ⟨2*j,by omega⟩ = b.choose j / root (2*b) (2*j) := by
  unfold normal coeff
  dsimp only
  have h : j ∈ (range (b+1)).filter (fun k => 2*k=2*j) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩
  rw [sum_eq_single_of_mem j h]
  intro i hi ne
  have := (mem_filter.mp hi).2
  omega

theorem normal_zero (b : ℕ) : normal b 0 = 1 := by
  simpa [root] using normal_at (b:=b) 0 (by omega)

theorem normal_last (b : ℕ) : normal b (Fin.last (2*b)) = 1 := by
  simpa [root,Fin.last] using normal_at (b:=b) b le_rfl

theorem normal_large (p : 0 < b) : 1 < inner (normal b) (normal b) := by
  rw [inner,Fin.sum_univ_succ,normal_zero,one_mul]
  refine lt_add_of_pos_right _ (sum_pos' (fun _ _ => mul_nonneg
    (normal_nonneg _) (normal_nonneg _)) ?_)
  refine ⟨⟨2*b-1,by omega⟩,mem_univ _,?_⟩
  rw [show (⟨2*b-1,by omega⟩ : Fin (2*b)).succ=Fin.last (2*b) from Fin.ext (by simp;omega),
    normal_last]
  norm_num

end Sphere

end Wire

end
end EpsNets3D.Transversals.Switch
