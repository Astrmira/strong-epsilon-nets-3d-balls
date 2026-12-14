module

public import EpsNetsAnalysis.Transversals.Switch.Chain

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset


variable {A B C Ω Ω' : Type}

open Mark
variable (G : B → Chip A) (F : A → Chip B)
  (c : A × B → Mark) (s : A × B → ℕ)

variable [Fintype A] [Fintype B]

def funds (c : A → Mark) (s : A → ℕ) := ∑ i, if c i=green then (s i:ℝ) else 0

theorem earned_eq (G : Chip A) (c : A → Mark) (s : A → ℕ) :
    G.earned c s = funds (G.paint c) (G.flow c s) - funds c s := by
  unfold funds
  rw [←Equiv.sum_comp G.move,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [G.paint_move]
  by_cases u : c i=green <;> simp [u,Chip.plus]

omit [Fintype A] [Fintype B] in
theorem chain_paint (x : A × B) :
    (chain G F).paint c x =
      (F x.1).paint (mid G c x.1) x.2 := rfl

omit [Fintype A] [Fintype B] in
theorem chain_flow (x : A × B) :
    (chain G F).flow c s x =
      (F x.1).flow (mid G c x.1) (step G c s x.1) x.2 := rfl

theorem earned_chain :
    (chain G F).earned c s =
      (∑ b,(G b).earned (row c b) (row s b)) +
      ∑ a,(F a).earned (mid G c a) (step G c s a) := by
  simp only [earned_eq,funds,Fintype.sum_prod_type,chain_paint,chain_flow,row,mid,step,
    sum_sub_distrib]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun b a =>
    if (G b).paint (row c b) a=green then ((G b).flow (row c b) (row s b) a:ℝ) else 0)]
  have e := sum_comm (s:=(univ:Finset A)) (t:=(univ:Finset B))
    (f:=fun a b => if c (a,b)=green then (s (a,b):ℝ) else 0)
  rw [e]
  ring!

omit [Fintype A] [Fintype B] in
theorem chain_cap {m n : ℕ} (g : ∀ b,(G b).Bounded m) (f : ∀ a,(F a).Bounded n) :
    (chain G F).Bounded (m+n) := by
  intro i j
  exact (card_union_le ..).trans (Nat.add_le_add
    (card_image_le.trans (g _ _ _)) (card_image_le.trans (f _ _ _)))

theorem total_chain (w : Mark → ℝ) :
    ∑ a,∑ b,w (mid G c a b) = ∑ z,w (c z) := by
  rw [←Fintype.sum_prod_type (fun z => w (mid G c z.1 z.2))]
  exact Equiv.sum_comp (first G).symm (fun z => w (c z))

end
end EpsNets3D.Transversals.Switch
