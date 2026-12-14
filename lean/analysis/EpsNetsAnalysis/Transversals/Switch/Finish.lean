module

public import EpsNetsAnalysis.Transversals.Switch.Stage

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset


variable {A B C Ω Ω' : Type}

open Mark Prob
variable [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
  {t r k : ℕ} {a b h p q ε η : ℝ} {w : Mark → ℝ}

namespace Chip

variable (G : Chip A) (c : A → Mark)

def score (G : Chip A) (c : A → Mark) (a y : A) :=
  if Clear c (G.hit a y) then gain c (G.hit a y) else 0

def best (G : Chip A) (c : A → Mark) (a : A) := univ.sup (G.score c a)

theorem score_le {m : ℕ} (h : G.Bounded m) (a : A) :
    G.best c a ≤ m := by
  apply Finset.sup_le
  intro i _
  unfold score
  split
  · exact (card_le_card (filter_subset ..)).trans (h _ _)
  omega

theorem best_attained (a : A) : ∃ y,Clear c (G.hit a y) ∧ G.best c a=gain c (G.hit a y) := by
  have e : (univ : Finset A).Nonempty := ⟨a,mem_univ _⟩
  obtain ⟨y,_,l⟩ := exists_mem_eq_sup univ e (G.score c a)
  rcases Nat.eq_zero_or_pos (G.best c a) with p|p
  · obtain ⟨u,r,w⟩ := G.route c (fun i => if i=a then 1+Fintype.card A else 0) (G.move a)
    have k := G.stay c (fun i => if i=a then 1+Fintype.card A else 0) a
    have b : u=a := by
      by_contra z
      simp only [↓reduceIte,ite_eq_right z] at k w
      have t : gain c (G.hit u (G.move a)) ≤ Fintype.card A := card_le_univ _
      omega
    subst u
    refine ⟨_,r,?_⟩
    have d := le_sup (f:=G.score c a) (mem_univ (G.move a))
    rw [score,ite_eq_left r] at d
    change gain c (G.hit a (G.move a)) ≤ G.best c a at d
    omega
  change G.best c a = _ at l
  rw [score] at l
  split at l
  next h => exact ⟨y,h,l⟩
  omega

def initial (G : Chip A) (c : A → Mark) (_h : G.Bounded k) (i : A) : Fin (k+1) :=
  ⟨k-G.best c i,by omega⟩

theorem terminate (h : G.Bounded k) (y : A) :
    G.flow c (fun i => (G.initial c h i).val) y ≤ k := by
  obtain ⟨a,r,u⟩ := G.route c (fun i => (G.initial c h i).val) y
  have t := le_sup (f:=G.score c a) (mem_univ y)
  rw [score,ite_eq_left r] at t
  change gain c (G.hit a y) ≤ G.best c a at t
  apply u.trans
  have := G.score_le c h a
  change k-G.best c a+gain c (G.hit a y) ≤ _
  omega

theorem finish (h : G.Bounded k) :
    G.earned c (fun i => (G.initial c h i).val) ≤
      ∑ i, if c i=green then (G.best c i:ℝ) else 0 := by
  apply sum_le_sum
  intro i _
  split
  · have u := G.terminate c h (G.move i)
    unfold plus
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show G.flow c _ _ ≤ G.best c i + (G.initial c h i).val from
      u.trans (by simp [initial,Nat.add_sub_of_le (G.score_le c h i)]))
  exact le_rfl

end Chip

end
end EpsNets3D.Transversals.Switch
