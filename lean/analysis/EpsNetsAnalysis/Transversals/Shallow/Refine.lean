module

public import EpsNetsAnalysis.Transversals.Shallow.Lifts
public import EpsNetsAnalysis.Transversals.Shallow.Shrink

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Prob
variable {α ρ : Type} {R : ρ → α → Prop} {d : ℕ} {t : ℝ}

def shallowSize (d N r : ℕ) :=
  (64:ℝ)^d * ((N:ℝ)/d)^(d/2) * (((max d r:ℕ):ℝ)/d)^(d-d/2)

theorem Lifted.refines (h : Lifted R d) (D : 0 < d) {P : Finset α} (n : d < P.card)
    {r : ℕ} (u : r ≤ P.card) :
    ∃ J, Refines R P r J ∧ (J.card:ℝ) ≤ shallowSize d P.card r := by
  obtain ⟨A,c,p,g⟩ := h
  obtain ⟨J,v,s,k⟩ := skeleton (fun i : P => A i.val) (by simpa using n)
    D (c := c) (fun _ => p _) r (by simpa using u)
  refine ⟨J.image (fun S => S.image Subtype.val),⟨?_,?_⟩,(Nat.cast_le.mpr card_image_le).trans ?_⟩
  · intro V e
    obtain ⟨S,m,rfl⟩ := mem_image.mp e
    exact ⟨image_subset_iff.mpr fun i _ => i.property,by
      rw [card_image_of_injective _ Subtype.val_injective,v S m]⟩
  · intro Q l
    let X := univ.filter (fun i : P => R Q i.val)
    have eq : X.image Subtype.val = P.filter (R Q) := by ext;simp [X,and_comm]
    rw [←eq,card_image_of_injective _ Subtype.val_injective] at l
    obtain ⟨x,b,a⟩ := g Q
    obtain ⟨S,m,y⟩ := s X ⟨x,b,fun i => by simpa [X] using a i.val⟩ l
    refine ⟨_,mem_image_of_mem _ m,?_⟩
    intro i e
    obtain ⟨j,t,rfl⟩ := mem_image.mp e
    exact (mem_filter.mp (y t)).2
  simpa [shallowSize] using k

theorem Lifted.finite (h : Lifted R d) (D : 0 < d) {P : Finset α} (n : d < P.card)
    {r : ℕ} (q : 0 < r) (u : r ≤ P.card) {z : ℝ} (l : 0 ≤ z) (w : z ≤ 1) :
    ∃ U : Finset α, StrongNetAtLeast R ((r:ℝ)/P.card) P U ∧
      (U.card:ℝ) ≤ P.card*(1-z) + shallowSize d P.card r * z^r := by
  obtain ⟨J,j,k⟩ := h.refines D n u
  obtain ⟨U,a,f,c⟩ := alteration j q l w
  have p : (0:ℝ) < P.card := by exact_mod_cast q.trans_le u
  refine ⟨U,⟨a,?_⟩,c.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right k (pow_nonneg l _)))⟩
  intro Q v
  rw [div_mul_cancel₀ _ p.ne'] at v
  exact f _ (by exact_mod_cast v)

end
end EpsNets3D.Transversals.Shallow
