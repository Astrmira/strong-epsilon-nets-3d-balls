module

public import EpsNetsAnalysis.Transversals.Wire.Realize
public import EpsNetsAnalysis.Transversals.Mix.Retention
public import EpsNetsAnalysis.Transversals.Grid.Fixed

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

/-- 真实样本中每个组的每个保留标签有 M 份。多出的点对所有指定查询都不可见。 -/
structure Frame (R : ρ → α → Prop) (b : ℕ) (G : Chip A) (P : Finset A)
    (J : Type) (M N : ℕ) where
  X : Finset α
  count : X.card=N
  site : J × A × Fin M → α
  inj : Function.Injective site
  live : ∀ j z, z ∈ P → ∀ i, site (j,z,i) ∈ X
  trace : ∀ (a : Fin b ↪ J) (x : A) (y : Fin b → A), ∃ Q : ρ,
    ∀ p ∈ X, R Q p ↔ ∃ k z i, z ∈ P ∧ z ∈ G.hit x (y k) ∧ site (a k,z,i)=p

theorem frame [Fintype A] [Nonempty A] [Fintype J] (r : Implements R b) (l : G.legal)
    (t : Fintype.card J * (P.card * M) ≤ N) : Nonempty (Frame R b G P J M N) := by
  let D := N - Fintype.card J * (P.card * M)
  let V : Finset ((J × A × Fin M) ⊕ Fin D) := ((univ : Finset J) ×ˢ (P ×ˢ univ)).disjSum univ
  let a0 : A := Classical.arbitrary _
  let f : (J × A × Fin M) ⊕ Fin D → Option J := Sum.elim (fun p => some p.1) (fun _ => none)
  let z : (J × A × Fin M) ⊕ Fin D → A := Sum.elim (fun p => p.2.1) (fun _ => a0)
  obtain ⟨p,u,h⟩ := r G l f z
  refine ⟨⟨V.image p,?_,(fun w => p (.inl w)),u.comp Sum.inl_injective,?_,?_⟩⟩
  · rw [card_image_of_injective _ u]
    simp only [V,card_disjSum,card_product,card_univ,Fintype.card_fin,D]
    omega
  · intro j x e i
    exact mem_image.mpr ⟨Sum.inl (j,x,i),by simp [V,e],rfl⟩
  intro a x y
  let a' : Fin b ↪ Option J := ⟨fun k => some (a k),fun _ _ e => a.injective (Option.some.inj e)⟩
  obtain ⟨Q,w⟩ := h a' x y
  refine ⟨Q,?_⟩
  intro v hv
  obtain ⟨s,g,rfl⟩ := mem_image.mp hv
  rw [w]
  constructor
  · rintro ⟨k,m,n⟩
    rcases s with ⟨j,r,i⟩|i
    · have e : j=a k := Option.some.inj m
      subst j
      exact ⟨k,r,i,by simpa [V] using g,n,rfl⟩
    exact (show (none : Option J) ≠ some (a k) from by simp) m |>.elim
  rintro ⟨k,r,i,_,n,e⟩
  obtain rfl := u (show p (Sum.inl (a k,r,i))=p s from e)
  exact ⟨k,rfl,n⟩

namespace Frame
variable (F : Frame R b G P J M N)

/-- 向任意互异的组收取费用，每个真实点至多计一次。 -/
theorem charge [Fintype I] (a : I ↪ J) (T : I → Finset (A × Fin M)) (U : Finset α)
    (w : ∀ k, ∀ v ∈ T k,F.site (a k,v) ∈ U) : ∑ k, (T k).card ≤ U.card := by
  let f : (Σ _ : I, A × Fin M) → α := fun s => F.site (a s.1,s.2)
  have h : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    obtain ⟨u,v⟩ := Prod.mk.inj (F.inj e)
    have p : i=j := a.injective u
    subst j
    exact congrArg (Sigma.mk i) v
  rw [←card_sigma,←card_image_of_injective _ h]
  apply card_le_card
  intro x v
  obtain ⟨s,m,rfl⟩ := mem_image.mp v
  exact w s.1 s.2 (mem_sigma.mp m).2

end Frame

end Sample

end Wire

end
end EpsNets3D.Transversals.Switch
