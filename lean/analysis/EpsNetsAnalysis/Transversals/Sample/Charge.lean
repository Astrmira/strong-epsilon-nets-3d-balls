module

public import EpsNetsAnalysis.Transversals.Sample.Frame

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

variable {A B : Type} {m k e : ℕ}

namespace Wire

open Filter Topology Real

open Mark

namespace Sample
variable {J I α ρ : Type} {R : ρ → α → Prop} {b M N : ℕ} {G : Chip A} {P : Finset A}

variable [Fintype A] [DecidableEq A]

namespace Frame
variable (F : Frame R b G P J M N)

def omitted (U : Finset α) (j : J) := P.filter fun z => ∀ i, F.site (j,z,i) ∉ U

omit [Fintype A] [DecidableEq A] in
theorem subset (U : Finset α) (j : J) : F.omitted U j ⊆ P := filter_subset ..

omit [Fintype A] in
theorem cost [Fintype J] (U : Finset α) :
    ∑ j, (P.card - (F.omitted U j).card) ≤ U.card := by
  let T := fun j => (P ×ˢ (univ : Finset (Fin M))).filter fun v => F.site (j,v) ∈ U
  refine le_trans (b:=∑ j, (T j).card) ?_
    (F.charge (Function.Embedding.refl J) T U (fun _ _ h => (mem_filter.mp h).2))
  apply sum_le_sum
  intro j _
  rw [←card_sdiff_of_subset (F.subset U j)]
  refine le_trans (b:=(T j |>.image Prod.fst).card) (card_le_card ?_) card_image_le
  intro x h
  obtain ⟨px,e⟩ := mem_sdiff.mp h
  have n : ¬∀ i, F.site (j,x,i) ∉ U := fun a => e (mem_filter.mpr ⟨px,a⟩)
  push Not at n
  obtain ⟨i,v⟩ := n
  exact mem_image.mpr ⟨(x,i),mem_filter.mpr ⟨mem_product.mpr ⟨px,mem_univ _⟩,v⟩,rfl⟩

theorem usable (U : Finset α) (j : J) (x : A) :
    ∃ y, (∀ z ∈ P,z ∈ G.hit x y → ∀ i,F.site (j,z,i) ∉ U) ∧
      G.best (paintSet P (F.omitted U j)) x = gain (paintSet P (F.omitted U j)) (G.hit x y) := by
  obtain ⟨y,c,g⟩ := G.best_attained (paintSet P (F.omitted U j)) x
  refine ⟨y,?_,g⟩
  intro z p h
  have m : z ∈ F.omitted U j := by
    by_contra n
    exact c z h (by simp [paintSet,p,n])
  exact (mem_filter.mp m).2

theorem avoid (U : Finset α) (a : Fin b ↪ J) (x : A) :
    ∃ Q, (∀ p ∈ F.X,R Q p → p ∉ U) ∧
      (∑ k, G.best (paintSet P (F.omitted U (a k))) x)*M ≤ (F.X.filter (R Q)).card := by
  choose y n g using fun k => F.usable U (a k) x
  obtain ⟨Q,h⟩ := F.trace a x y
  refine ⟨Q,?_,?_⟩
  · intro p hp r
    obtain ⟨k,z,i,e,t,rfl⟩ := (h p hp).mp r
    exact n k z e t i
  let T := fun k => ((G.hit x (y k)).filter (fun z =>
      paintSet P (F.omitted U (a k)) z=green)) ×ˢ (univ : Finset (Fin M))
  rw [sum_mul]
  have v : ∀ k, G.best (paintSet P (F.omitted U (a k))) x*M=(T k).card := by
    intro k
    simp only [T,g k,gain,card_product,card_univ,Fintype.card_fin]
  simp_rw [v]
  apply F.charge a
  rintro k ⟨z,i⟩ m
  obtain ⟨t,s⟩ := mem_filter.mp (mem_product.mp m).1
  have p : z ∈ P := by
    by_contra e
    simp [paintSet,e] at s
  exact mem_filter.mpr ⟨F.live _ _ p _,(h _ (F.live _ _ p _)).mpr ⟨k,z,i,p,t,rfl⟩⟩

end Frame

end Sample

end Wire

end
end EpsNets3D.Transversals.Switch
