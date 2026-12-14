module

public import EpsNetsAnalysis.Transversals.Sample.Bound
public import EpsNetsAnalysis.Transversals.Mix.Sparse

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

variable [Fintype A] [DecidableEq A] [Fintype J]
    {S : J → Finset A} {cost target L : ℝ} {B : ℕ}

def goodSum (G : Chip A) (P S : Finset A) (x : A) :=
  if x ∈ S then value G P S x else 0

theorem good_total (G : Chip A) (P S : Finset A) :
    ∑ x, goodSum G P S x = tableSum G P S := by
  simp only [goodSum,←sum_filter,filter_mem_eq_inter,univ_inter,tableSum,value]

theorem good_bound (h : G.Bounded B) (P S : Finset A) (x : A) :
    goodSum G P S x ≤ B := by
  unfold goodSum
  split
  · exact Nat.cast_le.mpr (G.score_le _ h _)
  positivity

/-- 固定起点后，超过均摊门槛的组少于 b 个。 -/
theorem Covered.few (u : Covered G P b 1 S cost target) (t : target ≤ b*L) (x : A) :
    (univ.filter fun j => L < value G P (S j) x).card < b := by
  by_contra! n
  obtain ⟨a,e⟩ := Function.Embedding.exists_of_card_le_finset (α:=Fin b)
    (by rw [Fintype.card_fin];exact n)
  have p : ∀ i, L ≤ value G P (S (a i)) x :=
    fun i => (mem_filter.mp (e ⟨i,rfl⟩)).2.le
  have l := sum_le_sum (s:=univ) (fun i _ => p i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at l
  have q := u.avoid a x
  rw [Nat.cast_one,mul_one] at q
  exact q.not_ge (t.trans l)

theorem Covered.row_bound (u : Covered G P b 1 S cost target) (t : target ≤ b*L)
    (h : G.Bounded B) (l : 0 ≤ L) (x : A) :
    ∑ j, goodSum G P (S j) x ≤
      (∑ j, if x ∈ S j then L else 0) + b*(B:ℝ) := by
  let T := univ.filter fun j => L < value G P (S j) x
  have a : (T.card:ℝ) ≤ b := Nat.cast_le.mpr (u.few t x).le
  have e : ∑ j, (if j ∈ T then (B:ℝ) else 0) ≤ b*(B:ℝ) := by
    simp only [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _)
  refine le_trans ?_ (add_le_add le_rfl e)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro j _
  unfold goodSum
  by_cases v : x ∈ S j
  · simp only [v,↓reduceIte]
    split
    next m =>
      have z : value G P (S j) x ≤ B := Nat.cast_le.mpr (G.score_le _ h _)
      exact z.trans (le_add_of_nonneg_left l)
    next m =>
      rw [add_zero]
      exact le_of_not_gt (fun r => m (mem_filter.mpr ⟨mem_univ _,r⟩))
  simp only [v,↓reduceIte,zero_add]
  split <;> positivity

theorem Covered.sparse_bound (u : Covered G P b 1 S cost target) (t : target ≤ b*L)
    (h : G.Bounded B) (l : 0 ≤ L) :
    ∑ j, tableSum G P (S j) ≤
      (∑ j, ((S j).card:ℝ))*L + (Fintype.card A:ℝ)*(b*B) := by
  have e := sum_le_sum (s:=univ) fun x _ => u.row_bound t h l x
  rw [sum_comm, sum_add_distrib,sum_comm (s:=univ) (t:=univ)
    (f:=fun x j => if x ∈ S j then L else 0)] at e
  simp only [good_total,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    card_univ,nsmul_eq_mul,←sum_mul] at e
  exact e

end Sample

end Wire

end
end EpsNets3D.Transversals.Switch
