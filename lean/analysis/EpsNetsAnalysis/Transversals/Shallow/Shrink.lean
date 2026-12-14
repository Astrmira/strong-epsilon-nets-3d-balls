module

public import EpsNetsAnalysis.Transversals.Shallow.Scores
public import EpsNetsAnalysis.Transversals.Shallow.Estimate

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


variable {I : Type} {d : ℕ} [DecidableEq I] {A : I → Test d}
variable [Fintype I]

theorem strict_drop (h : Regular A univ) (D : 0 < d) {c : Vec d} (p : ∀ i, 0 < A i c)
    {S} (r : Strict A S) (m : S.Nonempty) :
    ∃ i ∈ S, Strict A (S.erase i) := by
  obtain ⟨x,g,inj⟩ := distinct_scores h D p r
  let f := fun i => A i x / A i c
  obtain ⟨i,e,l⟩ := exists_min_image S f m
  have pos : 0 < f i := div_pos (by simpa [sgn,e] using g i) (p i)
  obtain ⟨a,u,b⟩ := margin fun j => f j-f i
  refine ⟨i,e,x-(f i+a) • c,?_⟩
  intro j
  by_cases v : j ∈ S.erase i
  · obtain ⟨n,k⟩ := mem_erase.mp v
    have t : f i < f j := lt_of_le_of_ne (l _ k) (fun w => n (inj w.symm))
    have z := b j (sub_pos.mpr t).ne'
    rw [abs_of_pos (sub_pos.mpr t)] at z
    have q : f i + a < f j := by linarith
    rw [sgn,ite_eq_left v,map_sub,map_smul,smul_eq_mul,sub_pos]
    exact (lt_div_iff₀ (p j)).mp q
  have q : f j < f i+a := by
    by_cases n : j = i
    · rw [n];linarith
    have k : j ∉ S := fun w => v (mem_erase.mpr ⟨n,w⟩)
    have z : A j x < 0 := by simpa [sgn,k] using g j
    exact (div_neg_of_neg_of_pos z (p j)).trans (add_pos pos u)
  rw [sgn,ite_eq_right v,LinearMap.neg_apply,map_sub,map_smul,smul_eq_mul,neg_pos,sub_neg]
  exact (div_lt_iff₀ (p j)).mp q

theorem shrink (h : Regular A univ) (D : 0 < d) {c : Vec d} (p : ∀ i, 0 < A i c)
    {S} (s : Strict A S) {r : ℕ} (m : r ≤ S.card) :
    ∃ V ⊆ S, Strict A V ∧ V.card = r := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases m.eq_or_lt with e|u
    · exact ⟨S,Subset.rfl,s,e.symm⟩
    obtain ⟨i,k,v⟩ := strict_drop h D p s (card_pos.mp ((Nat.zero_le r).trans_lt u))
    obtain ⟨V,l,g,c⟩ := ih _ (erase_ssubset k) v (by rw [card_erase_of_mem k];omega)
    exact ⟨V,l.trans (erase_subset _ _),g,c⟩

theorem skeleton (A : I → Test d) (n : d < Fintype.card I) (D : 0 < d)
    {c : Vec d} (p : ∀ i, A i c = 1) (r : ℕ) (u : r ≤ Fintype.card I) :
    ∃ J : Finset (Finset I), (∀ S ∈ J, S.card = r) ∧
      (∀ S, Trace A S → r ≤ S.card → ∃ V ∈ J, V ⊆ S) ∧
      (J.card:ℝ) ≤ 64^d * ((Fintype.card I:ℝ)/d)^(d/2) * ((max d r:ℝ)/d)^(d-d/2) := by
  let H := univ.filter (Trace A)
  obtain ⟨B,h,v⟩ := preserve A H fun S e => (mem_filter.mp e).2.strict c p
  have pos : Strict B univ := by
    apply v
    exact mem_filter.mpr ⟨mem_univ _,c,false,fun i => by simp [p]⟩
  obtain ⟨x,g⟩ := pos
  have a : ∀ i, 0 < B i x := fun i => by simpa [sgn] using g i
  let J := univ.filter fun S => Strict B S ∧ S.card = r
  refine ⟨J,fun _ m => (mem_filter.mp m).2.2,?_,?_⟩
  · intro S f m
    obtain ⟨V,e,w,q⟩ := shrink h D a (v S (mem_filter.mpr ⟨mem_univ _,f⟩)) m
    exact ⟨V,mem_filter.mpr ⟨mem_univ _,w,q⟩,e⟩
  have t := regular_bound (H := J) h n D (le_max_left d r) (max_le n.le u) (by
    intro S m
    exact ⟨(mem_filter.mp m).2.1,((mem_filter.mp m).2.2).le.trans (le_max_right ..)⟩)
  simpa using t

end
end EpsNets3D.Transversals.Shallow
