module

public import EpsNetsAnalysis.Transversals.Wire.Code

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

variable {A B : Type} {m k e : ℕ}

namespace Wire

namespace Code
variable (c : Code A) (d : Code B)

def gap := 8*c.size+1

theorem gap_pos : 0 < c.gap := Nat.succ_pos _

theorem hsmall (x : A) : 8*c.h x < c.gap := by
  have := c.height_lt x
  unfold gap
  omega

theorem small (x : A) {e : ℕ} (h : e ∈ c.word x) : 8*e < c.gap := by
  have := (c.digit_lt x e h).2
  unfold gap
  omega

def height (x : A × B) := c.h x.1 + c.gap * d.h x.2

theorem rises {x z : A × B} (a : d.h x.2 < d.h z.2) :
    c.height d x < c.height d z := by
  have v := Nat.mul_le_mul_left c.gap (Nat.succ_le_of_lt a)
  rw [Nat.mul_succ] at v
  have := c.hsmall x.1
  unfold height
  omega

theorem heights_inj : Function.Injective (c.height d) := by
  intro x z a
  have t : x.2 = z.2 := d.height_inj (le_antisymm
    (le_of_not_gt fun h => (c.rises d (x:=z) (z:=x) h).ne a.symm)
    (le_of_not_gt fun h => (c.rises d (x:=x) (z:=z) h).ne a))
  unfold height at a
  rw [t] at a
  exact Prod.ext (c.height_inj (Nat.add_right_cancel a)) t

def pair (x : A × B) := c.word x.1 ∪ (d.word x.2).image (c.gap * ·)

theorem pair_low (x : A × B) (a : e < c.gap) :
    e ∈ c.pair d x ↔ e ∈ c.word x.1 := by
  refine ⟨fun h => ?_,fun h => mem_union_left _ h⟩
  rcases mem_union.mp h with g|g
  · exact g
  obtain ⟨k,hk,rfl⟩ := mem_image.mp g
  exact (not_le.mpr a (Nat.le_mul_of_pos_right _ (d.digit_lt _ _ hk).1)).elim

theorem pair_high (x : A × B) (a : 0 < k) :
    c.gap * k ∈ c.pair d x ↔ k ∈ d.word x.2 := by
  refine ⟨fun h => ?_,fun h => mem_union_right _ (mem_image_of_mem _ h)⟩
  rcases mem_union.mp h with g|g
  · have := c.small _ g
    have := Nat.le_mul_of_pos_right c.gap a
    omega
  obtain ⟨j,h,t⟩ := mem_image.mp g
  exact Nat.eq_of_mul_eq_mul_left c.gap_pos t ▸ h

theorem pair_mism {x y : A × B} :
    mism (c.pair d x) (c.pair d y) e ↔
    mism (c.word x.1) (c.word y.1) e ∨
      ∃ k, mism (d.word x.2) (d.word y.2) k ∧ c.gap * k = e := by
  constructor
  · intro h
    by_cases t : e < c.gap
    · left
      rwa [mism,c.pair_low d x t,c.pair_low d y t] at h
    have kex : ∃ k,0 < k ∧ c.gap * k = e := by
      have v (a : A × B) (ha : e ∈ c.pair d a) : ∃ k,0 < k ∧ c.gap*k=e := by
        rcases mem_union.mp ha with g|g
        · have := c.small _ g
          omega
        obtain ⟨k,hk,rfl⟩ := mem_image.mp g
        exact ⟨k,(d.digit_lt _ _ hk).1,rfl⟩
      exact h.elim (fun p => v x p.1) (fun p => v y p.1)
    obtain ⟨k,q,rfl⟩ := kex
    refine Or.inr ⟨k,?_,rfl⟩
    rwa [mism,c.pair_high d x q,c.pair_high d y q] at h
  rintro (h|⟨k,h,rfl⟩)
  · have a : 8*e < c.gap := h.elim (fun p => c.small _ p.1) (fun p => c.small _ p.1)
    have t : e < c.gap := by omega
    rwa [mism,c.pair_low d x t,c.pair_low d y t]
  have t : 0 < k :=
    h.elim (fun p => (d.digit_lt _ _ p.1).1) (fun p => (d.digit_lt _ _ p.1).1)
  rwa [mism,c.pair_high d x t,c.pair_high d y t]

theorem pairs_inj : Function.Injective (c.pair d) := by
  intro x y u
  apply Prod.ext
  · apply c.word_inj
    by_contra h
    obtain ⟨e,a⟩ := mism_of_ne h
    have t := (c.pair_mism d (x:=x) (y:=y)).mpr (Or.inl a)
    rw [u] at t
    exact mism_self _ _ t
  apply d.word_inj
  by_contra h
  obtain ⟨e,a⟩ := mism_of_ne h
  have t := (c.pair_mism d (x:=x) (y:=y) (e:=c.gap*e)).mpr (Or.inr ⟨e,a,rfl⟩)
  rw [u] at t
  exact mism_self _ _ t

def join : Code (A × B) where
  h := c.height d
  word := c.pair d
  size := c.gap * (d.size+1)
  height_inj := c.heights_inj d
  word_inj := c.pairs_inj d
  height_lt x := by
    have := c.hsmall x.1
    have v := Nat.mul_le_mul_left c.gap (d.height_lt x.2).le
    unfold height
    rw [Nat.mul_succ]
    omega
  digit_lt x e h := by
    rcases mem_union.mp h with g|g
    · have := c.small _ g
      rw [Nat.mul_succ]
      exact ⟨(c.digit_lt _ _ g).1,by omega⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp g
    have a := d.digit_lt _ _ hk
    exact ⟨Nat.mul_pos c.gap_pos a.1,Nat.mul_lt_mul_of_pos_left (by omega) c.gap_pos⟩

end Code

end Wire

end
end EpsNets3D.Transversals.Switch
