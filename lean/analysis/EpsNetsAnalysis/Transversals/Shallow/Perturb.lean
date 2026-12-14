module

public import EpsNetsAnalysis.Transversals.Shallow.Linear

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


variable {I : Type} {d : ℕ} [DecidableEq I] {A : I → Test d}

theorem extend {U : Finset I} (h : Regular A U) (i : I) (hi : i ∉ U)
    (P : Finset (Vec d)) : ∃ B : I → Test d, Regular B (insert i U) ∧
    (∀ j, j ≠ i → B j = A j) ∧ ∀ x ∈ P, 0 < A i x → 0 < B i x := by
  let X := U.powerset.filter fun S => S.card ≤ d
  have vec (S) (m : S ∈ X) : ∃ x : Vec d, x ≠ 0 ∧ ∀ j ∈ S, A j x = 0 :=
    free A (mem_filter.mp m).2
  choose! y hy using vec
  obtain ⟨b,p,q⟩ := avoid (A i) P (X.image y)
  let B := Function.update A i b
  have off (j) (m : j ∈ U) : B j = A j :=
    Function.update_of_ne (by rintro rfl;exact hi m) _ _
  have on : B i = b := Function.update_self ..
  refine ⟨B,?_,fun j m => Function.update_of_ne m _ _,by rw [on];exact p⟩
  intro S sub c f
  have u : S.erase i ⊆ U := by
    intro j hj
    exact (mem_insert.mp (sub (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
  obtain ⟨x,hx⟩ := h _ u ((card_le_card (erase_subset _ _)).trans c) f
  by_cases s : i ∈ S
  · have mem : S.erase i ∈ X := mem_filter.mpr ⟨mem_powerset.mpr u,by
      rw [card_erase_of_mem s];omega⟩
    obtain ⟨nz,z⟩ := hy _ mem
    have ne := q _ (mem_image_of_mem y mem) nz
    refine ⟨x + ((f i - b x) / b (y (S.erase i))) • y (S.erase i),?_⟩
    intro j hj
    by_cases e : j = i
    · subst j
      rw [on,map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ ne]
      ring
    have a := mem_erase.mpr ⟨e,hj⟩
    rw [off _ (u a),map_add,map_smul,z j a,smul_zero,add_zero,hx j a]
  rw [erase_eq_of_notMem s] at u hx
  exact ⟨x,fun j m => by rw [off _ (u m),hx j m]⟩

theorem perturb (A : I → Test d) (U : Finset I) (P : I → Finset (Vec d)) :
    ∃ B : I → Test d, Regular B U ∧ (∀ i ∈ U, ∀ x ∈ P i, 0 < A i x → 0 < B i x)
      ∧ ∀ i ∉ U, B i = A i := by
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨A,?_,by simp,by simp⟩
    intro S s _ _
    exact ⟨0,by simp [subset_empty.mp s]⟩
  | @insert i U hi ih =>
    obtain ⟨B,h,p,out⟩ := ih
    obtain ⟨C,r,g,v⟩ := extend h i hi (P i)
    refine ⟨C,r,?_,?_⟩
    · intro j m
      rcases mem_insert.mp m with rfl|e
      · rw [←out j hi];exact v
      rw [g _ (by rintro rfl;exact hi e)]
      exact p _ e
    intro j m
    simp only [mem_insert,not_or] at m
    exact (g _ m.1).trans (out _ m.2)

end
end EpsNets3D.Transversals.Shallow
