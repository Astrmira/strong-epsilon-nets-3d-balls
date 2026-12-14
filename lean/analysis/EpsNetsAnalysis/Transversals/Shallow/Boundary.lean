module

public import EpsNetsAnalysis.Transversals.Shallow.Signs

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


variable {I : Type} {d : ℕ} [DecidableEq I] {A : I → Test d}
variable [Fintype I]

omit [DecidableEq I] in
theorem to_boundary {A : I → Test d} {x : Vec d} (feas : ∀ i, 0 ≤ A i x)
    {y : Vec d} (keep : ∀ j ∈ zeros A x, A j y = 0) (decr : ∃ i, A i y < 0) :
    ∃ t : ℝ, (∀ i, 0 ≤ A i (x+t • y)) ∧ (zeros A x).card < (zeros A (x+t • y)).card := by
  let U := univ.filter (fun i => A i y < 0)
  have ne : U.Nonempty := by
    obtain ⟨i,h⟩ := decr
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨j,hj,min⟩ := exists_min_image U (fun i => A i x / -A i y) ne
  let t := A j x / -A j y
  have neg : A j y < 0 := (mem_filter.mp hj).2
  have p : 0 ≤ t := div_nonneg (feas _) (neg_nonneg.mpr neg.le)
  refine ⟨t,?_,?_⟩
  · intro i
    rw [map_add,map_smul,smul_eq_mul]
    by_cases h : A i y < 0
    · have a : t ≤ A i x / -A i y := min i (mem_filter.mpr ⟨mem_univ _,h⟩)
      have b := (le_div_iff₀ (neg_pos.mpr h)).mp a
      linarith
    exact add_nonneg (feas _) (mul_nonneg p (not_lt.mp h))
  apply card_lt_card
  constructor
  · intro i hi
    rw [in_zeros,map_add,map_smul,keep i hi,smul_zero,add_zero]
    exact in_zeros.mp hi
  intro sub
  have z : A j (x+t • y) = 0 := by
    rw [map_add,map_smul,smul_eq_mul]
    have e : t*(-A j y) = A j x := div_mul_cancel₀ _ (neg_pos.mpr neg).ne'
    linarith
  exact neg.ne (keep j (sub (in_zeros.mpr z)))

theorem reach (A : I → Test d) (n : d < Fintype.card I)
    (full : ∀ x : Vec d, x ≠ 0 → ∃ i, A i x ≠ 0)
    (h : ∃ x, ∀ i, 0 < A i x) :
    ∃ x, x ≠ 0 ∧ (∀ i, 0 ≤ A i x) ∧ d ≤ (zeros A x).card := by
  let V := univ.filter fun T : Finset I => ∃ x, x ≠ 0 ∧ (∀ i, 0 ≤ A i x) ∧ T = zeros A x
  have ne : V.Nonempty := by
    obtain ⟨v,hv⟩ := h
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    have nz : v ≠ 0 := by intro e;apply (hv i).ne';rw [e,map_zero]
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,v,nz,fun j => (hv j).le,rfl⟩⟩
  obtain ⟨T,hT,max⟩ := exists_max_image V card ne
  obtain ⟨x,nz,f,rfl⟩ := (mem_filter.mp hT).2
  refine ⟨x,nz,f,?_⟩
  by_contra! s
  obtain ⟨i,hi⟩ := full x nz
  have t : (insert i (zeros A x)).card ≤ d := (card_insert_le _ _).trans s
  obtain ⟨y,keep,decr⟩ := nonzero_side A _ t full
  obtain ⟨r,g,more⟩ := to_boundary f (fun _ e => keep _ (mem_insert_of_mem e)) decr
  have w : x+r • y ≠ 0 := by
    intro a
    have b := congrArg (A i) a
    rw [map_zero,map_add,map_smul,keep _ (mem_insert_self ..),smul_zero,add_zero] at b
    exact hi b
  exact more.not_ge (max _ (mem_filter.mpr ⟨mem_univ _,_,w,g,rfl⟩))

end
end EpsNets3D.Transversals.Shallow
