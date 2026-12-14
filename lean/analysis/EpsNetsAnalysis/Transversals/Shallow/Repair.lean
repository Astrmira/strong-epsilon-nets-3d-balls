module

public import EpsNetsAnalysis.Transversals.Shallow.Draw

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Prob

variable {I : Type} {d : ℕ} [DecidableEq I] {A : I → Test d}
variable [Fintype I]
variable {p z : ℝ}

theorem picks (q : 0 ≤ p ∧ p ≤ 1) :
    (draws I q).avg (fun y => ((chosen y).card:ℝ)) = (Fintype.card I:ℝ)*p := by
  have eq (y : I → Bool) : ((chosen y).card:ℝ) = ∑ i, obs (y i) := by
    unfold obs
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have a (i : I) : (draws I q).avg (fun y => obs (y i)) = p := by
    simpa [draws,bern_avg,obs] using product_part (fun _ : I => bern p q) {i} (fun _ => obs)
  simp_rw [eq]
  rw [Law.avg_sum (draws I q) univ (fun i y => obs (y i))]
  simp [a]

theorem misses (q : 0 ≤ p ∧ p ≤ 1) (H : Finset (Finset I)) :
    (draws I q).avg (fun y => ((H.filter (fun S => Disjoint S (chosen y))).card:ℝ)) =
      ∑ S ∈ H, (1-p)^S.card := by
  have a (y : I → Bool) : ((H.filter (fun S => Disjoint S (chosen y))).card:ℝ) =
      ∑ S ∈ H, if supports (chosen y) (∅,S) then (1:ℝ) else 0 := by
    simp [supports]
  simp_rw [a]
  rw [Law.avg_sum _ _ (fun S y => if supports (chosen y) (∅,S) then (1:ℝ) else 0)]
  apply sum_congr rfl
  intro S _
  exact (plane_pr q (F := (∅,S)) (by simp)).trans (by simp)

omit [Fintype I] in
theorem patch (H : Finset (Finset I)) (ok : ∀ S ∈ H, S.Nonempty) (U : Finset I) :
    ∃ V : Finset I, (∀ S ∈ H, (S ∩ V).Nonempty) ∧
      V.card ≤ U.card + (H.filter (fun S => Disjoint S U)).card := by
  let Z := H.filter fun S => Disjoint S U
  let f (S : Finset I) : Finset I := if e : S.Nonempty then {(e.choose)} else ∅
  have card : (Z.biUnion f).card ≤ Z.card := by
    apply card_biUnion_le.trans
    apply le_trans (b := ∑ _ ∈ Z, 1)
    · apply sum_le_sum
      intro S _
      unfold f
      split <;> simp
    simp
  refine ⟨U ∪ Z.biUnion f,?_,(card_union_le _ _).trans (Nat.add_le_add_left card _)⟩
  intro S m
  by_cases a : Disjoint S U
  · have v : (ok _ m).choose ∈ f S := by simp [f,ok _ m]
    exact ⟨_,mem_inter.mpr ⟨(ok _ m).choose_spec,mem_union_right _
      (mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨m,a⟩,v⟩)⟩⟩
  obtain ⟨x,b,c⟩ := not_disjoint_iff.mp a
  exact ⟨_,mem_inter.mpr ⟨b,mem_union_left _ c⟩⟩

theorem repair (H : Finset (Finset I)) (ok : ∀ S ∈ H, S.Nonempty)
    {b : ℝ} (pos : 0 ≤ b) :
    ∃ V : Finset I, (∀ S ∈ H, (S ∩ V).Nonempty) ∧
      (V.card:ℝ) ≤ Fintype.card I*b + ∑ S ∈ H, Real.exp (-b*S.card) := by
  let p := 1-Real.exp (-b)
  have q : 0 ≤ p ∧ p ≤ 1 :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr pos)),
      sub_le_self _ (Real.exp_pos _).le⟩
  let f y := ((chosen y).card:ℝ) + (H.filter (fun S => Disjoint S (chosen y))).card
  obtain ⟨y,_,min⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨V,h,u⟩ := patch H ok (chosen y)
  refine ⟨V,h,?_⟩
  have v : (V.card:ℝ) ≤ f y := by unfold f;exact_mod_cast u
  apply v.trans
  have le : f y ≤ (draws I q).avg f :=
    (Law.avg_const _ _).ge.trans (Law.avg_le _ fun i => min _ (mem_univ i))
  unfold f at le
  rw [Law.avg_add,picks,misses] at le
  apply le.trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (show p ≤ b by unfold p;linarith [Real.add_one_le_exp (-b)])
      (Nat.cast_nonneg _)
  apply sum_le_sum
  intro S _
  rw [show 1-p = Real.exp (-b) by unfold p;ring,←Real.exp_nat_mul,mul_comm]

end
end EpsNets3D.Transversals.Shallow
