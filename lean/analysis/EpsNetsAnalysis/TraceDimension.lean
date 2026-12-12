module

public import EpsNetsAnalysis.SamplePairs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace EpsNets3D.SampleBound
noncomputable section
open scoped Classical
open Finset

variable {α ρ : Type} {m k : ℕ}

/-- 严格线性分类器。边界可有零值，无一般位置前提。 -/
def LinearTest (R : ρ → α → Prop) (k : ℕ) :=
  ∃ v : α → Fin k → ℝ, ∀ A, ∃ L : (Fin k → ℝ) →ₗ[ℝ] ℝ, ∀ p, R A p ↔ 0 < L (v p)

private theorem nonpositive {ι : Type} [Fintype ι] {v : ι → Fin k → ℝ}
    (g : ι → ℝ) (eq : ∑ i, g i • v i = 0)
    (L : (Fin k → ℝ) →ₗ[ℝ] ℝ) (e : ∀ i, 0 < L (v i) ↔ 0 < g i) (a : ι) :
    g a ≤ 0 := by
  by_contra! ha
  have h := congrArg L eq
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at h
  apply (ne_of_gt (show 0 < ∑ i, g i * L (v i) from ?_)) h
  apply sum_pos'
  · intro i _
    rcases le_or_gt (g i) 0 with hi|hi
    · exact mul_nonneg_of_nonpos_of_nonpos hi (le_of_not_gt fun h' => hi.not_gt ((e i).mp h'))
    exact (mul_pos hi ((e i).mpr hi)).le
  exact ⟨a,mem_univ _,mul_pos ha ((e a).mpr ha)⟩

theorem LinearTest.vc {R : ρ → α → Prop} (t : LinearTest R k) (x : Word α m) :
    (traces R x).vcDim ≤ k := by
  obtain ⟨v,hv⟩ := t
  apply Finset.sup_le
  intro S hS
  have hs := mem_shatterer.mp hS
  let V : S → Fin k → ℝ := fun i => v (x i.val)
  have cut (g : S → ℝ) : ∃ L : (Fin k → ℝ) →ₗ[ℝ] ℝ, ∀ i, 0 < L (V i) ↔ 0 < g i := by
    let B := (univ.filter (fun i : S => 0 < g i)).image Subtype.val
    have sub : B ⊆ S := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact i.property
    obtain ⟨T,hT,e⟩ := hs sub
    obtain ⟨A,rfl⟩ := (mem_filter.mp hT).2
    obtain ⟨L,hL⟩ := hv A
    refine ⟨L,?_⟩
    intro i
    have he : i.val ∈ S ∩ mask (R A) x ↔ i.val ∈ B := by rw [e]
    simpa [B,mask,i.property,hL,V] using he
  have li : LinearIndependent ℝ V := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg a
    obtain ⟨L,e⟩ := cut g
    obtain ⟨M,f⟩ := cut (-g)
    have h := nonpositive g hg L e a
    have h' := nonpositive (-g) (by simp only [Pi.neg_apply,neg_smul,sum_neg_distrib,hg,neg_zero]) M f a
    exact le_antisymm h (neg_nonpos.mp h')
  simpa [Module.finrank_pi] using li.fintype_card_le_finrank

theorem LinearTest.bound {R : ρ → α → Prop} (t : LinearTest R k) (x : Word α m) :
    (traces R x).card ≤ (k+1) * (m+1)^k := by
  let T := traces R x
  have h := T.card_le_card_shatterer.trans card_shatterer_le_sum_vcDim
  have hv : T.vcDim ≤ k := t.vc x
  apply h.trans
  rw [Fintype.card_fin]
  calc
    _ ≤ ∑ _i ∈ Iic T.vcDim, (m+1)^k := by
      apply sum_le_sum
      intro i hi
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ m) i).trans
        (Nat.pow_le_pow_right (by omega) ((mem_Iic.mp hi).trans hv)))
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,Nat.card_Iic]
      exact Nat.mul_le_mul_right _ (by omega)

theorem intersection_bound {R S : ρ → α → Prop} (x : Word α m) :
    (traces (fun A p => R A p ∧ S A p) x).card ≤ (traces R x).card*(traces S x).card := by
  let T := traces R x ×ˢ traces S x
  have sub : traces (fun A p => R A p ∧ S A p) x ⊆ T.image (fun t => t.1 ∩ t.2) := by
    intro s hs
    obtain ⟨A,rfl⟩ := (mem_filter.mp hs).2
    refine mem_image.mpr ⟨(mask (R A) x,mask (S A) x),mem_product.mpr ⟨mem_traces R _ A,mem_traces S _ A⟩,?_⟩
    ext i
    simp [mask]
  exact (card_le_card sub).trans (card_image_le.trans (le_of_eq (card_product _ _)))

theorem complement_bound {R : ρ → α → Prop} (x : Word α m) :
    (traces (fun A p => ¬ R A p) x).card ≤ (traces R x).card := by
  have sub : traces (fun A p => ¬ R A p) x ⊆ (traces R x).image (fun s => sᶜ) := by
    intro s hs
    obtain ⟨A,rfl⟩ := (mem_filter.mp hs).2
    refine mem_image.mpr ⟨_,mem_traces R _ A,?_⟩
    ext i
    simp [mask]
  exact (card_le_card sub).trans card_image_le

end
end EpsNets3D.SampleBound
