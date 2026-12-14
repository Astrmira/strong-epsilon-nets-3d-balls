module

public import EpsNetsAnalysis.Transversals.Sample.SparseSum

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
variable [Fintype A] [DecidableEq A] [Fintype J]
    {S : J → Finset A} {cost target L s ξ δ : ℝ} {B : ℕ}

def SparseTable (G : Chip A) (P : Finset A) (L s ξ : ℝ) :=
  ∀ S ⊆ P, P.card*L*(tangent s ((S.card:ℝ)/P.card)-ξ) ≤ tableSum G P S

theorem SparseTable.total (g : SparseTable G P L s ξ) (p : 0 < P.card)
    (a : ∀ j,S j ⊆ P) :
    L*(cap s * (∑ j, ((S j).card:ℝ)) - Fintype.card J*P.card*(debt s+ξ)) ≤
      ∑ j, tableSum G P (S j) := by
  have v : (0:ℝ)<P.card := by exact_mod_cast p
  have e (j : J) : L*(cap s * (S j).card - P.card*(debt s+ξ)) ≤ tableSum G P (S j) := by
    apply le_trans (le_of_eq _) (g _ (a j))
    unfold tangent
    field_simp
    ring
  have u := sum_le_sum (s:=univ) fun j _ => e j
  rw [←mul_sum,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at u
  rw [mul_assoc (Fintype.card J:ℝ)]
  exact u

/-- 先对切线求和。超出线性预算的组按公共起点逐个计费。 -/
theorem SparseTable.lower (g : SparseTable G P L s ξ) (p : 0 < P.card)
    (w : 0 < L) (v : 0 < slope s) (e : 2*ξ ≤ δ*slope s ^ 2)
    (u : Covered G P b 1 S cost target) (h : G.Bounded B) (t : target ≤ b*(L*slope s))
    (a : Fintype.card A*(b*(B:ℝ)) ≤ L*(Fintype.card J*P.card*ξ)) :
    ((Fintype.card J:ℝ)*P.card)*(1-s-δ) ≤ cost := by
  have z := (g.total p u.sub).trans (u.sparse_bound t h (mul_pos w v).le)
  let y := (Fintype.card J:ℝ)*P.card
  let n := ∑ j, ((S j).card:ℝ)
  have bnd : L*(cap s*n-y*(debt s+ξ)) ≤ n*(L*slope s)+L*(y*ξ) :=
    z.trans (add_le_add le_rfl a)
  have el := mul_le_mul_of_nonneg_left e (show 0 ≤ y by unfold y;positivity)
  have r : cap s*n-y*(debt s+ξ) ≤ n*slope s+y*ξ := by
    apply le_of_mul_le_mul_left _ w
    linarith only [bnd]
  have lt : n ≤ y*(s+δ) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos v)
    unfold cap debt at r
    linarith only [r,el]
  have c : y-cost ≤ n := u.amount
  change y*(1-s-δ) ≤ _
  linarith only [lt,c]

theorem sparse_sample [Nonempty A] {I : Type} {s : I → ℝ}
    (r : Implements R b) (l : G.legal) (p : 0 < P.card) (w : 0 < L) (h : G.Bounded B)
    (g : ∀ i, SparseTable G P L (s i) ξ) (v : ∀ i,0 < slope (s i))
    (e : ∀ i,2*ξ ≤ δ*slope (s i) ^ 2)
    (order : Fintype.card J * P.card ≤ N) (m : 0 < N)
    (a : Fintype.card A*(b*(B:ℝ)) ≤ L*(Fintype.card J*P.card*ξ)) :
    ∃ X : Finset α, X.card=N ∧ ∀ i, ∀ t : ℝ, t ≤ b*(L*slope (s i)) →
      ∀ U, StrongNetAtLeast R (t/N) X U →
        ((Fintype.card J:ℝ)*P.card)*(1-s i-δ) ≤ U.card := by
  obtain ⟨F⟩ := frame (P:=P) (M:=1) (J:=J) (N:=N) r l (by simpa using order)
  exact ⟨F.X,F.count,fun i _ ht _ f =>
    (g i).lower p w (v i) (e i) (F.threshold m f) h ht a⟩

end Sample

end Wire

end
end EpsNets3D.Transversals.Switch
