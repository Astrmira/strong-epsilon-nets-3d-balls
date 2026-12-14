module

public import EpsNetsAnalysis.Transversals.Shallow.Code

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


variable {I : Type} {d : ℕ} [DecidableEq I] {A : I → Test d}
variable [Fintype I]

variable {U : Finset I}

theorem few_sites (h : Regular A univ) (n : d < Fintype.card I) (u : U.card ≤ d)
    (Q : Finset (Plane I)) (a : ∀ F ∈ Q, Realized A F ∧ supports U F) :
    Q.card ≤ 2 := by
  obtain ⟨j,b⟩ := exists_mem_notMem_of_card_lt_card (s := U) (t := univ)
    (by rw [card_univ];omega)
  have rep (F) (e : F ∈ Q) : ∃ x, F = signPair A x ∧ zeros A x = U ∧ A j x ≠ 0 := by
    obtain ⟨⟨c,x,_,eq⟩,r⟩ := a F e
    have t := eq_of_subset_of_card_le r.1 (u.trans c.ge)
    rw [eq] at t
    change zeros A x = U at t
    refine ⟨x,eq,t,fun z => b.2 ?_⟩
    rw [←t]
    exact in_zeros.mpr z
  choose! x hx using rep
  let f F := decide (0 < A j (x F))
  have inj : Set.InjOn f ↑Q := by
    intro F e G m eq
    obtain ⟨p,c,r⟩ := hx F e
    obtain ⟨q,l,v⟩ := hx G m
    have size : U.card = d := by
      have k := (a _ e).1.1
      rw [p] at k
      rw [←c]
      exact k
    have z := scale_from h U size (x := x F) (y := x G)
      (fun _ g => in_zeros.mp (c.symm ▸ g)) (fun _ g => in_zeros.mp (l.symm ▸ g)) j r
    have t : 0 < A j (x G) / A j (x F) := by
      simp only [f,decide_eq_decide] at eq
      rcases r.lt_or_gt with w|w
      · exact div_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.mp fun y => w.not_gt (eq.mpr y)) v) w
      exact div_pos (eq.mp w) w
    exact p.trans ((positive_scale A t (x F)).symm.trans (by rw [←z,←q]))
  rw [←card_image_of_injOn inj]
  exact (card_le_univ _).trans_eq Fintype.card_bool

theorem support_bound (h : Regular A univ) (n : d < Fintype.card I)
    (Q : Finset (Plane I)) (a : ∀ F ∈ Q, Realized A F ∧ supports U F) :
    Q.card ≤ 2 * (small U (d/2)).card := by
  rcases le_or_gt U.card d with t|t
  · exact (few_sites h n t Q a).trans
      (le_mul_of_one_le_right (Nat.zero_le _) (card_pos.mpr ⟨_,small_empty ..⟩))
  exact many_sites h t Q a

end
end EpsNets3D.Transversals.Shallow
