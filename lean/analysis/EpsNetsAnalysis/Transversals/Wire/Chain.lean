module

public import EpsNetsAnalysis.Transversals.Wire.Pair

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

variable {A B : Type} {m k e : ℕ}

namespace Wire

variable {c : Code A} {d : Code B} {G : B → Chip A} {F : A → Chip B}

theorem chain_iff {x y z : A × B} :
    z ∈ (chain G F).hit x y ↔
      (z.2=x.2 ∧ z.1 ∈ (G z.2).hit x.1 y.1) ∨
      ((G z.2).move z.1=y.1 ∧ z.2 ∈ (F y.1).hit x.2 y.2) := by
  change z ∈ horizontal G x y ∪ vertical G F x y ↔ _
  rw [mem_union]
  constructor
  · rintro (a|a)
    · obtain ⟨i,h,rfl⟩ := mem_image.mp a
      exact Or.inl ⟨rfl,h⟩
    obtain ⟨i,h,rfl⟩ := mem_image.mp a
    exact Or.inr ⟨(G i).move.apply_symm_apply _,h⟩
  rintro (⟨h,a⟩|⟨h,a⟩)
  · rw [h] at a
    exact Or.inl (mem_image.mpr ⟨z.1,a,Prod.ext rfl h.symm⟩)
  exact Or.inr (mem_image.mpr ⟨z.2,a,Prod.ext ((G z.2).move.symm_apply_eq.mpr h.symm) rfl⟩)

theorem Fits.join (a : ∀ b,Fits c (G b)) (b : ∀ a,Fits d (F a)) :
    Fits (c.join d) (chain G F) where
  yes x y z u := by
    change c.height d x < c.height d z ∧ ∀ e,
      mism (c.pair d ((G z.2).move z.1,(F ((G z.2).move z.1)).move z.2)) (c.pair d y) e →
        2*c.height d z < 2*c.height d x+3*e
    have sz := c.hsmall z.1
    rcases chain_iff.mp u with ⟨t,v⟩|⟨t,v⟩
    · obtain ⟨lt,p⟩ := (a z.2).yes x.1 y.1 z.1 v
      refine ⟨by unfold Code.height; rw [t];omega,?_⟩
      intro e he
      unfold Code.height
      rw [t]
      rcases (c.pair_mism d).mp he with g|⟨k,g,rfl⟩
      · have := p _ g
        omega
      have q : 0 < k := g.elim (fun j => (d.digit_lt _ _ j.1).1) (fun j => (d.digit_lt _ _ j.1).1)
      have := Nat.le_mul_of_pos_right c.gap q
      omega
    obtain ⟨lt,p⟩ := (b y.1).yes x.2 y.2 z.2 v
    refine ⟨c.rises d lt,?_⟩
    intro e he
    rw [t] at he
    rcases (c.pair_mism d).mp he with g|⟨k,g,rfl⟩
    · exact (mism_self _ _ g).elim
    have w := Nat.mul_le_mul_left c.gap (Nat.succ_le_of_lt (p k g))
    rw [Nat.mul_succ] at w
    unfold Code.height
    linarith only [sz,w]
  no x y z u hz := by
    change c.height d x < c.height d z at hz
    change ∃ e,
      mism (c.pair d ((G z.2).move z.1,(F ((G z.2).move z.1)).move z.2)) (c.pair d y) e ∧
        2*c.height d x+3*e < 2*c.height d z
    by_cases t : z.2=x.2
    · have lt : c.h x.1 < c.h z.1 := by
        unfold Code.height at hz
        rw [t] at hz
        omega
      obtain ⟨e,g,l⟩ := (a z.2).no x.1 y.1 z.1
        (fun f => u (chain_iff.mpr (Or.inl ⟨t,f⟩))) lt
      exact ⟨e,(c.pair_mism d).mpr (Or.inl g),by unfold Code.height;rw [t];omega⟩
    have lt : d.h x.2 < d.h z.2 := lt_of_le_of_ne
      (le_of_not_gt fun h => (c.rises d (x:=z) (z:=x) h).not_ge hz.le)
      (d.height_inj.ne (Ne.symm t))
    have sx := c.hsmall x.1
    by_cases f : (G z.2).move z.1=y.1
    · obtain ⟨k,g,l⟩ := (b y.1).no x.2 y.2 z.2
        (fun h => u (chain_iff.mpr (Or.inr ⟨f,h⟩))) lt
      rw [f]
      refine ⟨c.gap*k,(c.pair_mism d).mpr (Or.inr ⟨k,g,rfl⟩),?_⟩
      have w := Nat.mul_le_mul_left c.gap (Nat.succ_le_of_lt l)
      rw [Nat.mul_succ] at w
      unfold Code.height
      linarith only [sx,w,Nat.zero_le (c.h z.1)]
    obtain ⟨e,g⟩ := mism_of_ne (c.word_inj.ne f)
    refine ⟨e,(c.pair_mism d).mpr (Or.inl g),?_⟩
    have se := g.elim (fun h => c.small _ h.1) (fun h => c.small _ h.1)
    have w := Nat.mul_le_mul_left c.gap (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at w
    unfold Code.height
    omega

/-- 置换位的输入间隔大于全部输出指数，最大输入差异在这里时只能接受同一出口。 -/
def permutationCode (m : ℕ) : Code (Fin m) where
  h i := 2*(m+1)*i.val
  word i := {i.val+1}
  size := 2*(m+1)*(m+1)
  height_inj := by
    intro i j e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity) e)
  word_inj := by intro i j e;exact Fin.ext (Nat.succ.inj (singleton_inj.mp e))
  height_lt i := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  digit_lt i d e := by
    rw [mem_singleton] at e
    subst d
    exact ⟨by omega,lt_of_lt_of_le (by omega : i.val+1 < m+1)
      (Nat.le_mul_of_pos_left _ (by positivity))⟩

theorem permutation_fits (G : Chip (Fin m))
    (u : ∀ x y z, z ∈ G.hit x y ↔ x < z ∧ G.move z = y) : Fits (permutationCode m) G where
  yes x y z h := by
    obtain ⟨l,rfl⟩ := (u x y z).mp h
    exact ⟨Nat.mul_lt_mul_of_pos_left l (by positivity),fun _ a => (mism_self _ _ a).elim⟩
  no x y z h e := by
    change 2*(m+1)*x.val < 2*(m+1)*z.val at e
    have w : x < z := Nat.lt_of_mul_lt_mul_left e
    have n : G.move z ≠ y := fun r => h ((u ..).mpr ⟨w,r⟩)
    refine ⟨(G.move z).val+1,.inl ⟨mem_singleton_self _,?_⟩,?_⟩
    · intro a
      exact n (Fin.ext (Nat.succ.inj (mem_singleton.mp a)))
    have f := Nat.mul_le_mul_left (2*(m+1)) (show x.val+1 ≤ z.val from w)
    rw [Nat.mul_succ] at f
    change 2*(2*(m+1)*x.val)+3*((G.move z).val+1)<2*(2*(m+1)*z.val)
    omega

end Wire
open Wire

theorem Wired.codes {P : Chip A → Prop} (g : Wired P) :
    ∃ c : Wire.Code A, ∀ G, P G → Fits c G := by
  induction g with
  | zero => exact ⟨single,fun G e => e.symm ▸ single_fits⟩
  | digit m =>
    refine ⟨Wire.digit m,?_⟩
    rintro G (rfl|⟨i,rfl⟩)
    · exact sweep_fits m
    exact scramble_fits i
  | permute m => exact ⟨_,fun G u => permutation_fits G u⟩
  | join _ _ l r =>
    obtain ⟨c,p⟩ := l
    obtain ⟨d,q⟩ := r
    refine ⟨c.join d,?_⟩
    rintro H ⟨G,F,u,v,rfl⟩
    exact Fits.join (fun i => p _ (u i)) (fun j => q _ (v j))

theorem Chip.legal.code {G : Chip A} (u : G.legal) : ∃ c : Wire.Code A, Fits c G := by
  obtain ⟨P,p,h⟩ := u
  obtain ⟨c,f⟩ := p.codes
  exact ⟨c,f _ h⟩

end
end EpsNets3D.Transversals.Switch
