module

public import EpsNetsAnalysis.Transversals.Sample.Bound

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

open Sparse
variable {g l n r : ℕ} {t ξ C β L δ : ℝ}

/-- 实际选取 r 组，多余的选择位置使用无样本的组。 -/
def extendPick (u : Fin r ↪ I) (b : ℕ) : Fin b ↪ I ⊕ Fin b where
  toFun k := if e : k.val<r then .inl (u ⟨k.val,e⟩) else .inr k
  inj' i j h := by
    dsimp only at h
    split_ifs at h
    · exact Fin.ext (congrArg (@Fin.val r) (u.injective (Sum.inl.inj h)))
    exact Sum.inr.inj h

theorem extend_in (u : Fin r ↪ I) (h : r ≤ b) (k : Fin r) :
    extendPick u b (Fin.castLE h k) = .inl (u k) := by
  change (if e : (Fin.castLE h k).val < r then
    Sum.inl (u ⟨(Fin.castLE h k).val,e⟩) else Sum.inr (Fin.castLE h k)) = _
  rw [dite_eq_left (show (Fin.castLE h k).val < r from k.isLt)]
  rfl

theorem extend_out (u : Fin r ↪ I) {i : I} {k : Fin b}
    (p : Sum.inl i = extendPick u b k) : ∃ j,i=u j := by
  change Sum.inl i=(if e : k.val<r then Sum.inl (u ⟨k.val,e⟩) else Sum.inr k) at p
  split_ifs at p with h
  · exact ⟨_,Sum.inl.inj p⟩

theorem isolate (z : Implements R b) (N : ℕ) :
    ∃ p : Fin N → α, Function.Injective p ∧ ∀ r ≤ b, ∀ u : Fin r ↪ Fin N,
      ∃ Q, ∀ i, R Q (p i) ↔ ∃ k,i=u k := by
  have h : (sweep 2).legal := ⟨_,.digit 2,Or.inl rfl⟩
  obtain ⟨p,a,g⟩ := z (sweep 2) h (fun i : Fin N => (Sum.inl i : Fin N ⊕ Fin b)) (fun _ => 1)
  refine ⟨p,a,?_⟩
  intro r l u
  obtain ⟨Q,x⟩ := g (extendPick u b) 0 (fun _ => 1)
  refine ⟨Q,?_⟩
  intro i
  rw [x]
  constructor
  · rintro ⟨k,c,_⟩
    exact extend_out _ c
  rintro ⟨k,rfl⟩
  exact ⟨Fin.castLE l k,(extend_in u l k).symm,by decide⟩

theorem tiny_sample (z : Implements R b) (N : ℕ) :
    ∃ X : Finset α, X.card=N ∧ ∀ r ≤ b, 0 < r → ∀ U, StrongNetAtLeast R ((r:ℝ)/N) X U →
      N < U.card+r := by
  obtain ⟨p,a,g⟩ := isolate z N
  let X := univ.image p
  have h : X.card = N := by rw [card_image_of_injective _ a,card_univ,Fintype.card_fin]
  refine ⟨X,h,?_⟩
  intro r l r0 U net
  by_contra! w
  have v : 0 < N := by omega
  let T := univ.filter fun i => p i ∉ U
  have e : T.image p = X \ U := by
    ext x
    constructor
    · intro v
      obtain ⟨i,m,rfl⟩ := mem_image.mp v
      exact Finset.mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),(mem_filter.mp m).2⟩
    intro v
    obtain ⟨w,m⟩ := Finset.mem_sdiff.mp v
    obtain ⟨i,_,rfl⟩ := mem_image.mp w
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩
  have ct : Fintype.card (Fin r) ≤ T.card := by
    rw [Fintype.card_fin,←card_image_of_injective T a,e,card_sdiff_of_subset net.1,h]
    omega
  obtain ⟨u,m⟩ := Function.Embedding.exists_of_card_le_finset ct
  obtain ⟨Q,q⟩ := g r l u
  have d : (univ.image (p ∘ u)) ⊆ X.filter (R Q) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),(q _).mpr ⟨i,rfl⟩⟩
  have t := card_le_card d
  rw [card_image_of_injective _ (a.comp u.injective),card_univ,Fintype.card_fin] at t
  obtain ⟨x,xu,bx⟩ := net.2 Q (by
    rw [h,div_mul_cancel₀ _ (Nat.cast_pos.mpr v : (0:ℝ)<N).ne']
    exact Nat.cast_le.mpr t)
  obtain ⟨i,_,rfl⟩ := mem_image.mp (net.1 xu)
  obtain ⟨k,rfl⟩ := (q _).mp bx
  exact (mem_filter.mp (m ⟨k,rfl⟩)).2 xu

end Sample

end Wire

end
end EpsNets3D.Transversals.Switch
