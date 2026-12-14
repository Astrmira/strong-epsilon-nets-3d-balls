module

public import EpsNetsAnalysis.Transversals.Sample.Max
public import EpsNetsAnalysis.Transversals.Sample.Critical
public import EpsNetsAnalysis.Transversals.Sample.Tiny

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

theorem H_of_sample {X : Finset α} (a : 0 < N) (k : 0 < r) (h : X.card=N)
    (g : ∀ U,StrongNetAtLeast R ((r:ℝ)/N) X U → t ≤ U.card) : t ≤ (H R N r:ℝ) := by
  subst N
  exact Grid.H_ge k (card_pos.mp a) g

theorem H_tiny (z : Implements R b) (a : 0 < N) (k : 0 < r) (m : r ≤ b)
    (e : 0 < δ) (d : δ ≤ 1) (u : 1/δ ≤ (N:ℝ)/r) :
    (1-δ)*(N*model b N r) ≤ (H R N r:ℝ) := by
  obtain ⟨X,c,h⟩ := tiny_sample z N
  apply H_of_sample a k c
  intro U n
  have w : (N:ℝ) ≤ U.card+r := by exact_mod_cast (h r m k U n).le
  have p : model b N r ≤ 1 := sub_le_self _ (exp_pos _).le
  have l : (r:ℝ) ≤ N*δ := by
    rw [div_le_div_iff₀ e (Nat.cast_pos.mpr k)] at u
    simpa using u
  have x := mul_le_mul_of_nonneg_left p (mul_nonneg (sub_nonneg.mpr d)
    (Nat.cast_nonneg (α:=ℝ) N))
  linarith only [x,w,l]

theorem model_upper (a : 0 < b) (k : 0 < r) (u : 1 < (N:ℝ)/r) :
    N*model b N r ≤ (N:ℝ)/r*(b*log ((N:ℝ)/r)) := by
  apply (mul_le_mul_of_nonneg_left (Profile.frac_upper (ratio_pos a k u)) (Nat.cast_nonneg _)).trans
  rw [←mul_div_assoc,div_mul_eq_mul_div]

/-- 给定相对误差，先选统一门槛，再量化范围族、维数、样本量和整数阈值。 -/
theorem uniform_lower (v : 0 < δ) :
    ∃ T : ℝ, 8 ≤ T ∧
      (∀ t : ℝ,T ≤ t → ∀ {α ρ : Type} {R : ρ → α → Prop} {b : ℕ},
        0 < b → Implements R b →
        (↑((1-δ)*(t*(b*log t))) : EReal) ≤ extremalStrongNetSize R (1/t)) ∧
      (∀ {α ρ : Type} {R : ρ → α → Prop} {b N r : ℕ},
        0 < b → Implements R b → 0 < N → 0 < r → T ≤ (N:ℝ)/r →
          (1-δ)*(N*model b N r) ≤ (H R N r:ℝ)) := by
  let d := min δ 1
  have e : 0 < d := lt_min v zero_lt_one
  have d1 : d ≤ 1 := min_le_right _ _
  have de : d ≤ δ := min_le_left _ _
  obtain ⟨C,c,f⟩ := dense_limits e
  obtain ⟨T,w⟩ := eventually_atTop.mp ((eventually_ge_atTop (8:ℝ)).and
    ((eventually_ge_atTop (1/d)).and (f.and (simultaneous e c))))
  have t0 := (w T le_rfl).1
  refine ⟨T,t0,?_,?_⟩
  · intro t p α ρ R b a z
    have j := ((w t p).2.2.1 a z).1
    have h : 1 < t := by linarith
    have := log_pos h
    exact le_trans (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_right
      (sub_le_sub_left de 1) (mul_nonneg (zero_lt_one.trans h).le (mul_nonneg (Nat.cast_nonneg _) this.le)))) j
  intro α ρ R b N r a z n k p
  have m : 1 < (N:ℝ)/r := by linarith
  have m0 : 0 < model b N r := Profile.frac_pos (ratio_pos a k m)
  apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left de 1)
    (show 0 ≤ (N:ℝ)*model b N r by positivity))
  rcases le_total r b with l|l
  · exact H_tiny z n k l e d1 (w _ p).2.1
  rcases le_total (r:ℝ) (C*(b*log ((N:ℝ)/r))) with h|h
  · have q := p.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr a)
      (Nat.cast_le.mpr l))
    obtain ⟨X,Xc,j⟩ := (w _ q).2.2.2 z a (div_mul_cancel₀ _ (Nat.cast_pos.mpr a : (0:ℝ)<b).ne')
    exact H_of_sample n k Xc (j r l m h)
  exact (mul_le_mul_of_nonneg_left (model_upper a k m) (sub_nonneg.mpr d1)).trans
    (((w _ p).2.2.1 a z).2 k (div_mul_cancel₀ _ (Nat.cast_pos.mpr k : (0:ℝ)<r).ne') h)

end Sample

end Wire

end
end EpsNets3D.Transversals.Switch
