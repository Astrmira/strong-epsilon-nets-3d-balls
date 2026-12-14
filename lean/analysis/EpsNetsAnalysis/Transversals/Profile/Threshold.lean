module

public import EpsNetsAnalysis.Transversals.Profile.Family
public import EpsNetsAnalysis.Transversals.Sample.Lower

@[expose] public section

namespace EpsNets3D.Transversals.Profile
noncomputable section
open scoped Classical
open Finset

open Filter Topology Real Shallow Grid Switch.Wire
variable {α ρ : Type} {R : ρ → α → Prop} {N d r : ℕ} {t x y δ : ℝ}

/-- 第九章阈值定理的两个一致相对误差界。同一 T 适用于所有指定范围族和维数。 -/
theorem threshold_profile (v : 0 < δ) :
    ∃ T : ℝ, 8 ≤ T ∧
      (∀ t : ℝ,T ≤ t → ∀ {α ρ : Type} {R : ρ → α → Prop} {d : ℕ},Family R d →
        (↑((1-δ)*(t*lead d t)) : EReal) ≤ extremalStrongNetSize R (1/t) ∧
        extremalStrongNetSize R (1/t) ≤ (↑((1+δ)*(t*lead d t)) : EReal)) ∧
      (∀ {α ρ : Type} {R : ρ → α → Prop} {d N r : ℕ},Family R d →
        0 < N → 0 < r → T ≤ (N:ℝ)/r →
        (1-δ)*(N*frac (gain d r ((N:ℝ)/r))) ≤ (H R N r:ℝ) ∧
        (H R N r:ℝ) ≤ (1+δ)*(N*frac (gain d r ((N:ℝ)/r)))) := by
  obtain ⟨T,a,p,q⟩ := uniform v
  obtain ⟨S,_,u,w⟩ := Sample.uniform_lower v
  refine ⟨max T S,a.trans (le_max_left _ _),?_,?_⟩
  · intro t h α ρ R d f
    obtain ⟨c,e⟩ := max_le_iff.mp h
    have l := u t e (groups_pos f.dim) f.tables
    rw [groups_real f.dim] at l
    exact ⟨l,by rw [mul_left_comm (1+δ)]; exact p t c f.lift f.dim⟩
  intro α ρ R d N r f n k h
  let _ := f.infinite
  obtain ⟨c,e⟩ := max_le_iff.mp h
  have l := w (groups_pos f.dim) f.tables n k e
  unfold Sample.model at l
  rw [groups_real f.dim] at l
  exact ⟨l,q f.lift f.dim n k c⟩

theorem sample_le_H (R : ρ → α → Prop) {X : Finset α} (p : X.card=N)
    (a : 0 < N) (m : 0 < r) :
    smallestStrongNet R ((r:ℝ)/N) X ≤ H R N r :=
  le_csSup (fixed_bdd R a m) ⟨X,p,rfl⟩

theorem compact_range {c : ℝ} (w : 0 < c) (p : 4 ≤ d)
    (m : exp (1/c) ≤ (N:ℝ)/r)
    (l : c*(b d*log ((N:ℝ)/r)) ≤ r) :
    d/2-1 ≤ r ∧ (N:ℝ)/r ≤ N/b d := by
  have v := (dim p).1
  have t := zero_lt_one.trans_le v
  have z := log_le_log (exp_pos _) m
  rw [log_exp,div_le_iff₀ w] at z
  have q : b d ≤ r := by
    linarith only [l,mul_le_mul_of_nonneg_right z t.le]
  exact ⟨Nat.cast_le (α:=ℝ) |>.mp (by rwa [groups_real p]),
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) t q⟩

/-- 同时命中一个紧区间的全部整数门槛。先选 X 再量化 r，X 的点数恰为 N。 -/
theorem common_sample {c C : ℝ} (v : 0 < δ) (w : 0 < c) (u : 0 < C) :
    ∃ T : ℝ, 8 ≤ T ∧
      ∀ {α ρ : Type} {R : ρ → α → Prop} {d N : ℕ},Family R d → 0 < N →
        ∃ X : Finset α, X.card=N ∧ ∀ r : ℕ, 0 < r → T ≤ (N:ℝ)/r →
          c*(b d*log ((N:ℝ)/r)) ≤ r → (r:ℝ) ≤ C*(b d*log ((N:ℝ)/r)) →
          (1-δ)*(N*frac (gain d r ((N:ℝ)/r))) ≤ (smallestStrongNet R ((r:ℝ)/N) X:ℝ) ∧
          (smallestStrongNet R ((r:ℝ)/N) X:ℝ) ≤ (1+δ)*(N*frac (gain d r ((N:ℝ)/r))) := by
  obtain ⟨T,a,_,p⟩ := threshold_profile v
  obtain ⟨S,q⟩ := eventually_atTop.mp (Sample.simultaneous v u)
  refine ⟨max T (max S (exp (1/c))),a.trans (le_max_left _ _),?_⟩
  intro α ρ R d N f n
  by_cases e : S ≤ (N:ℝ)/b d
  · have bp := zero_lt_one.trans_le (dim f.dim).1
    have h : (N:ℝ)/b d*(↑(d/2-1:ℕ):ℝ) = N := by
      rw [groups_real f.dim,div_mul_cancel₀ _ bp.ne']
    obtain ⟨X,j,z⟩ := q _ e f.tables (groups_pos f.dim) h
    refine ⟨X,j,?_⟩
    intro r m l lo hi
    obtain ⟨t,y⟩ := max_le_iff.mp l
    have r0 : 1 < (N:ℝ)/r := by linarith
    have b0 := (compact_range w f.dim (max_le_iff.mp y).2 lo).1
    obtain ⟨U,hU,k⟩ := least R (show 0 < (r:ℝ)/N by positivity)
      (card_pos.mp (show 0 < X.card from n.trans_eq j.symm))
    simp only [Sample.model,groups_real f.dim] at z
    have ll := z r b0 r0 hi U hU
    rw [k] at ll
    exact ⟨ll,(Nat.cast_le.mpr (sample_le_H R j n m)).trans (p f n m t).2⟩
  obtain ⟨X,j,_⟩ := Sample.tiny_sample f.tables N
  refine ⟨X,j,?_⟩
  intro r m l lo _
  have t := (max_le_iff.mp (max_le_iff.mp l).2)
  exact (e (t.1.trans (compact_range w f.dim t.2 lo).2)).elim

end
end EpsNets3D.Transversals.Profile
