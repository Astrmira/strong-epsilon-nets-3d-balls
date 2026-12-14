module

public import EpsNetsAnalysis.Transversals.Shallow.Boundary

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


variable {I : Type} {d : ℕ} [DecidableEq I] {A : I → Test d}
variable [Fintype I]

abbrev Plane (I : Type) := Finset I × Finset I

def signPair (A : I → Test d) (x : Vec d) : Plane I := (zeros A x,plus A x)

def Realized (A : I → Test d) (F : Plane I) :=
  F.1.card = d ∧ ∃ x, x ≠ 0 ∧ F = signPair A x

def planes (A : I → Test d) (K : ℕ) :=
  univ.filter fun F : Plane I => Realized A F ∧ F.2.card ≤ K

def supports (U : Finset I) (F : Plane I) := F.1 ⊆ U ∧ Disjoint F.2 U

omit [DecidableEq I] in
theorem Realized.disj {F : Plane I} (r : Realized A F) : Disjoint F.1 F.2 := by
  obtain ⟨_,x,_,rfl⟩ := r
  exact disjoint_left.mpr fun _ a b => (in_plus.mp b).ne' (in_zeros.mp a)

theorem access (h : Regular A univ) (n : d < Fintype.card I) (S : Finset I) (r : Strict A S) :
    ∃ F ∈ planes A S.card, F.2 ⊆ S ∧ S ⊆ F.2 ∪ F.1 := by
  have full (x : Vec d) (ne : x ≠ 0) : ∃ i, sgn A S i x ≠ 0 := by
    obtain ⟨i,e⟩ := h.full n ne
    exact ⟨i,by by_cases m : i ∈ S <;> simp [sgn,m,e]⟩
  obtain ⟨x,u,v,z⟩ := reach _ n full r
  rw [sgn_zeros] at z
  have sub : plus A x ⊆ S := by
    intro i hi
    by_contra b
    have e := v i
    simp [sgn,b] at e
    exact (in_plus.mp hi).not_ge e
  refine ⟨signPair A x,mem_filter.mpr ⟨mem_univ _,⟨le_antisymm (h.few u) z,x,u,rfl⟩,
    card_le_card sub⟩,sub,?_⟩
  intro i hi
  have e : 0 ≤ A i x := by simpa [sgn,hi] using v i
  rcases e.eq_or_lt with c|c
  · exact mem_union_right _ (in_zeros.mpr c.symm)
  exact mem_union_left _ (in_plus.mpr c)

theorem sites_bound {H : Finset (Finset I)} {K : ℕ} (h : Regular A univ)
    (n : d < Fintype.card I) (trace : ∀ S ∈ H, Strict A S ∧ S.card ≤ K) :
    H.card ≤ (planes A K).card * 2^d := by
  let f (F : Plane I) := F.1.powerset.image (fun T => F.2 ∪ T)
  have sub : H ⊆ (planes A K).biUnion f := by
    intro S m
    obtain ⟨r,k⟩ := trace S m
    obtain ⟨F,q,a,b⟩ := access h n S r
    obtain ⟨_,w,t⟩ := mem_filter.mp q
    refine mem_biUnion.mpr ⟨F,mem_filter.mpr ⟨mem_univ _,w,t.trans k⟩,?_⟩
    apply mem_image.mpr
    refine ⟨S ∩ F.1,mem_powerset.mpr inter_subset_right,?_⟩
    exact Subset.antisymm (union_subset a inter_subset_left)
      fun i hi => (mem_union.mp (b hi)).elim (mem_union_left _)
        (fun v => mem_union_right _ (mem_inter.mpr ⟨hi,v⟩))
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  rw [← smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro F m
  exact card_image_le.trans (by rw [card_powerset,(mem_filter.mp m).2.1.1])

end
end EpsNets3D.Transversals.Shallow
