module

public import EpsNetsAnalysis.Transversals.Sample.Bound
public import EpsNetsAnalysis.Transversals.Mix.Dense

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

variable [Fintype A] [DecidableEq A] {L β ξ cost target : ℝ} {q : ℕ}

def DenseTable (G : Chip A) (L β ξ : ℝ) :=
  ∀ S : Finset A,L*((Fintype.card A:ℝ)*(2-ξ)-
    ((Fintype.card A:ℝ)-S.card)/β) ≤ tableSum G univ S

theorem Covered.batch [Fintype J] {S : J → Finset A}
    (u : Covered G univ b M S cost target) (a : Fin b ↪ J)
    (m : 0 < M) (t : target ≤ b*L*(1-ξ)*M) :
    ∑ k, tableSum G univ (S (a k)) ≤ (Fintype.card A:ℝ)*(b*L*(1-ξ)) := by
  apply (sum_le_sum (s:=univ) (fun k _ => total G univ (S (a k)))).trans
  rw [sum_comm]
  have e : ∀ x, ∑ k, value G univ (S (a k)) x ≤ b*L*(1-ξ) := fun x =>
    le_of_mul_le_mul_right ((u.avoid a x).le.trans t) (Nat.cast_pos.mpr m)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun x _ => e x)

theorem DenseTable.spend [Fintype J] {S : J → Finset A}
    (g : DenseTable G L β ξ) (p : 0 < L) (v : 0 < β)
    (u : Covered G univ b M S cost target) (a : Fin b ↪ J)
    (m : 0 < M) (t : target ≤ b*L*(1-ξ)*M) :
    b*(Fintype.card A:ℝ)*β ≤ ∑ k, ((Fintype.card A:ℝ) - (S (a k)).card) := by
  have l := (sum_le_sum (s:=univ) (fun k _ => g (S (a k)))).trans (u.batch a m t)
  rw [←mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at l
  simp only [div_eq_mul_inv,←sum_mul] at l
  apply (le_div_iff₀ v).mp
  rw [div_eq_mul_inv]
  apply le_of_mul_le_mul_left _ p
  linarith

theorem DenseTable.total_cost {S : Fin q × Fin b → Finset A}
    (g : DenseTable G L β ξ) (p : 0 < L) (v : 0 < β)
    (u : Covered G univ b M S cost target) (m : 0 < M) (t : target ≤ b*L*(1-ξ)*M) :
    q*(b*(Fintype.card A:ℝ)*β) ≤ cost := by
  apply le_trans _ u.spend
  rw [Fintype.sum_prod_type,card_univ]
  let a : Fin q → Fin b ↪ Fin q × Fin b := fun i => ⟨fun j => (i,j),
    fun _ _ r => congrArg Prod.snd r⟩
  have w (i : Fin q) : b*(Fintype.card A:ℝ)*β ≤
      ∑ j : Fin b, ((Fintype.card A:ℝ) - (S (i,j)).card) := g.spend p v u (a i) m t
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ => w i)

theorem dense_sample [Nonempty A] (r : Implements R b) (l : G.legal)
    (g : DenseTable G L β ξ) (p : 0 < L) (v : 0 < β)
    (m : 0 < M) (order : q*b*(Fintype.card A*M) ≤ N) :
    ∃ X : Finset α, X.card=N ∧ ∀ ε : ℝ, ε*N ≤ b*L*(1-ξ)*M →
      ∀ U, StrongNetAtLeast R ε X U → q*(b*(Fintype.card A:ℝ)*β) ≤ U.card := by
  have d : Fintype.card (Fin q × Fin b)*((univ : Finset A).card*M) ≤ N := by simpa using order
  obtain ⟨F⟩ := frame r l d
  exact ⟨F.X,F.count,fun _ h _ w => g.total_cost p v (F.bound w) m h⟩

end Sample

end Wire

end
end EpsNets3D.Transversals.Switch
