module

public import EpsNetsAnalysis.Transversals.Shallow.Bound
public import EpsNetsAnalysis.Transversals.Shallow.Represent
public import EpsNetsAnalysis.Transversals.Shallow.Layers

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Prob

variable {I : Type} [DecidableEq I] [Fintype I] {m d : ℕ} {A : I → Test d}

variable {t : ℝ}

theorem strict_net (D : 4 ≤ d) (T : 1 ≤ t) (P : Law I) (A : I → Test d) :
    ∃ U : Finset I, (U.card:ℝ) ≤ t * cut d t / (1-delta t) + t ∧
      ∀ S : Finset I, Strict A S → 1/t ≤ mass P S → ∃ i ∈ U, i ∈ S := by
  let H := univ.filter fun S => Strict A S ∧ 1/t ≤ mass P S
  obtain ⟨x,p⟩ := represent D T P H (A := A) fun _ m => (mem_filter.mp m).2.1
  have u (S) (m : S ∈ H.image (panel x)) :
      Strict (A ∘ x) S ∧ beta d t ≤ (S.card:ℝ) := by
    obtain ⟨Y,v,rfl⟩ := mem_image.mp m
    obtain ⟨h,l⟩ := (mem_filter.mp v).2
    exact ⟨panel_strict x h,p _ v l⟩
  obtain ⟨V,h,c⟩ := small_net D T u
  refine ⟨V.image x,(Nat.cast_le.mpr card_image_le).trans c,?_⟩
  intro S s p
  obtain ⟨i,m⟩ := h _ (mem_image_of_mem _ (show S ∈ H from mem_filter.mpr ⟨mem_univ _,s,p⟩))
  obtain ⟨b,e⟩ := mem_inter.mp m
  exact ⟨_,mem_image_of_mem _ e,panel_in.mp b⟩

abbrev Active (P : Law I) := {i // 0 < P.mass i}

omit [DecidableEq I] in
theorem active_sum (P : Law I) (f : I → ℝ) :
    ∑ i : Active P, P.mass i.val * f i.val = P.avg f := by
  have z (i : {i // ¬0 < P.mass i}) : P.mass i.val = 0 :=
    le_antisymm (not_lt.mp i.property) (P.nonneg _)
  have h := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < P.mass i) (fun i => P.mass i * f i)
  simpa only [z,zero_mul,sum_const_zero,add_zero,Law.avg] using! h

def restricted (P : Law I) : Law (Active P) where
  mass i := P.mass i.val
  nonneg i := i.property.le
  total := by simpa using active_sum P (fun _ => 1)

/-- 零权重位置可以删掉，得到的强网只从正质量支撑中选取。 -/
theorem strong (D : 4 ≤ d) (T : 1 ≤ t) (P : Law I) (A : I → Test d) :
    ∃ U : Finset I, (∀ i ∈ U, 0 < P.mass i) ∧ (U.card:ℝ) ≤ upper d t ∧
      ∀ S : Finset I, Strict A S → 1/t ≤ mass P S → ∃ i ∈ U, i ∈ S := by
  let f : Active P → I := Subtype.val
  obtain ⟨V,c,h⟩ := strict_net D T (restricted P) (A ∘ f)
  refine ⟨V.image f,?_,(Nat.cast_le.mpr card_image_le).trans (c.trans (cut_bound D T)),?_⟩
  · intro i m
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact j.property
  intro S s p
  have eq : mass (restricted P) (panel f S) = mass P S := by
    rw [←bit_mass,←bit_mass,←active_sum P]
    exact sum_congr rfl fun i _ => by simp only [bit,panel_in,restricted,f]
  obtain ⟨v,e,g⟩ := h _ (panel_strict f s) (p.trans_eq eq.symm)
  exact ⟨_,mem_image_of_mem _ e,panel_in.mp g⟩

end
end EpsNets3D.Transversals.Shallow
