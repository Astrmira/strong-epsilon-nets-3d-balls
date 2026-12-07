module

public import EpsNets3D.RealSpaceAndR3Universal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace EpsNets3D
noncomputable section
open Finset
open scoped BigOperators Classical

/-- 二部关联矩阵的两种计数次序。 -/
private theorem count_swap {α β : Type} (u : Finset α) (v : Finset β) (rel : α → β → Prop) :
    (∑ a ∈ u, (v.filter (rel a)).card) = ∑ b ∈ v, (u.filter (fun a => rel a b)).card := by
  classical
  simp only [Finset.card_filter]
  exact Finset.sum_comm

private theorem cubic_choose (d : ℕ) :
    (d:ℝ)*((d:ℝ)-1)*((d:ℝ)-2) = 6*(d.choose 3 : ℝ) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Nat.choose_succ_succ]
    push_cast
    rw [Nat.cast_choose_two]
    nlinarith only [ih]

private theorem deg_sum (l : List ℕ) : sumDegF ℝ l = (l.map (fun (d:ℕ) => (d:ℝ))).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sumDegF,ih,zCast]

private theorem triple_sum (l : List ℕ) :
    sumCubicFallingF ℝ l = 6*(l.map (fun d => (d.choose 3:ℝ))).sum := by
  induction l with
  | nil => simp [sumCubicFallingF]
  | cons a l ih =>
    simp only [sumCubicFallingF, List.map_cons,List.sum_cons,ih]
    change (a:ℝ)*((a:ℝ)-1)*((a:ℝ)-2) + _ = _
    rw [cubic_choose]; ring

/-- 由有限关联族直接给出重范围数与强网。任意三个不同范围至多共用两个点。 -/
theorem k33_finite_ranges (n m : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε)
    (R : Fin m → Finset (Fin n))
    (hheavy : ∀ e, ε*n ≤ ((R e).card:ℝ))
    (hfree : ∀ T ∈ (univ : Finset (Fin m)).powersetCard 3,
      ((univ : Finset (Fin n)).filter (fun i => ∀ e ∈ T, i ∈ R e)).card ≤ 2) :
    (9 ≤ (n:ℝ)*ε^3 → (m:ℝ)*ε ≤ 3) ∧
    (∀ η : ℝ, 0 < η → 2*(2+η)^2 ≤ (n:ℝ)*ε^3*η*(1+η) → (m:ℝ)*ε ≤ 2+η) ∧
    ∃ N : Finset (Fin n), N.card ≤ m ∧ ∀ e, ∃ i ∈ N, i ∈ R e := by
  classical
  let U : Finset (Fin n) := univ
  let V : Finset (Fin m) := univ
  let A (i : Fin n) := V.filter (fun e => i ∈ R e)
  let deg (i : Fin n) := (A i).card
  let ds := U.toList.map deg
  have hlen : ds.length = n := by simp [ds,U]
  have hg : sumDegF ℝ ds = ∑ i ∈ U, (deg i:ℝ) := by
    rw [deg_sum]; dsimp only [ds]; rw [List.map_map,Finset.sum_map_toList]; rfl
  have hc : sumCubicFallingF ℝ ds = 6*∑ i ∈ U, ((deg i).choose 3:ℝ) := by
    rw [triple_sum]; dsimp only [ds]; rw [List.map_map,Finset.sum_map_toList]; rfl
  have htotal : (∑ i ∈ U, deg i) = ∑ e ∈ V, (R e).card := by
    simp only [deg,A,Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.card_filter]
    congr 1
    ext i; simp [U]
  have htri : (∑ i ∈ U, (deg i).choose 3) ≤ 2*m.choose 3 := by
    let T := V.powersetCard 3
    have eqsplit (i : Fin n) : (A i).powersetCard 3 = T.filter (fun t => ∀ e ∈ t, i ∈ R e) := by
      ext t
      simp only [T,Finset.mem_filter,Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsub,hc⟩
        exact ⟨⟨fun e he => (Finset.mem_filter.mp (hsub he)).1,hc⟩, fun e he => (Finset.mem_filter.mp (hsub he)).2⟩
      · rintro ⟨⟨hsub,hc⟩,he⟩
        exact ⟨fun e h => Finset.mem_filter.mpr ⟨hsub h, he e h⟩,hc⟩
    calc (∑ i ∈ U, (deg i).choose 3) = ∑ i ∈ U, (T.filter (fun t => ∀ e ∈ t, i ∈ R e)).card := by
            apply Finset.sum_congr rfl; intro i _; rw [← eqsplit,Finset.card_powersetCard]
         _ = ∑ t ∈ T, (U.filter (fun i => ∀ e ∈ t, i ∈ R e)).card := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
         _ ≤ ∑ _t ∈ T, 2 := Finset.sum_le_sum (fun t ht => hfree t ht)
         _ = _ := by simp [T,V,Finset.card_powersetCard,Nat.mul_comm]
  have he : (m:ℝ)*ε*(ds.length:ℝ) ≤ sumDegF ℝ ds := by
    rw [hlen,hg]
    have h := Finset.sum_le_sum (s:=V) (fun e _ => hheavy e)
    have ht : (∑ i ∈ U, (deg i:ℝ)) = ∑ e ∈ V, ((R e).card:ℝ) := by exact_mod_cast htotal
    rw [ht]
    simpa [V,mul_assoc] using h
  have ht : sumCubicFallingF ℝ ds ≤ 2*(m:ℝ)*((m:ℝ)-1)*((m:ℝ)-2) := by
    have hh : (∑ i ∈ U, ((deg i).choose 3:ℝ)) ≤ 2*(m.choose 3:ℝ) := by exact_mod_cast htri
    rw [hc]; nlinarith only [hh,cubic_choose m]
  obtain ⟨h1,h2⟩ := k33_free_empty_ball_linear_strong_net ds m ε (hlen ▸ hn) hε he ht
  have hne (e : Fin m) : (R e).Nonempty := by
    apply Finset.card_pos.mp
    have := hheavy e
    have hp : 0 < ε*(n:ℝ) := mul_pos hε (by exact_mod_cast hn)
    exact_mod_cast (lt_of_lt_of_le hp this)
  let pick (e : Fin m) := (hne e).choose
  refine ⟨?_,?_,V.image pick, (Finset.card_image_le.trans (by simp [V])),?_⟩
  · simpa [hlen,pow_succ,mul_assoc,zCast] using h1
  · simpa [hlen,pow_succ,mul_assoc,zCast] using h2
  · intro e
    exact ⟨pick e, Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩, (hne e).choose_spec⟩

end
end EpsNets3D
