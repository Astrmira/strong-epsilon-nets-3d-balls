module

public import EpsNetsAnalysis.Transversals.Sample.Scales
public import EpsNetsAnalysis.Transversals.Sample.Mesh
public import EpsNetsAnalysis.Transversals.Profile.Limit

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

open Profile

def model (b N r : ℕ) := frac (b*log ((N:ℝ)/r)/r)

theorem ratio_pos (p : 0 < b) (a : 0 < r) (v : 1 < (N:ℝ)/r) :
    0 < b*log ((N:ℝ)/r)/r := div_pos (mul_pos (Nat.cast_pos.mpr p) (log_pos v)) (by positivity)

theorem rate_le {x : ℝ} (p : 0 < b) (v : 1 < (N:ℝ)/r)
    (h : slope (exp (-(b*log ((N:ℝ)/r)/r))) ≤ (1-δ)*x)
    (d : δ ≤ 1/2) (y : 0 < x) (w : (N:ℝ)/r ≤ t) :
    (r:ℝ) ≤ b*((1-δ)*log t*x) := by
  have j := log_pos v
  have m : (0:ℝ) < b := by positivity
  have e : slope (exp (-(b*log ((N:ℝ)/r)/r))) = r/(b*log ((N:ℝ)/r)) := by
    unfold Sparse.slope
    rw [log_inv,log_exp,neg_neg,inv_div]
  rw [e,div_le_iff₀ (mul_pos m j)] at h
  have g := log_le_log (zero_lt_one.trans v) w
  linarith only [h,mul_le_mul_of_nonneg_left g (show 0 ≤ b*(1-δ)*x by
    have : 0 < 1-δ := by linarith
    positivity)]

/-- 同一份 N 点样本对整个门槛区间成立，且误差门槛与维数无关。 -/
theorem simultaneous (v : 0 < δ) (c : 0 < C) :
    ∀ᶠ t : ℝ in atTop, ∀ {α ρ : Type} {R : ρ → α → Prop} {b N : ℕ},
      Implements R b → 0 < b → t*b=N →
      ∃ X : Finset α, X.card=N ∧ ∀ r : ℕ, b ≤ r → 1 < (N:ℝ)/r →
        (r:ℝ) ≤ C*(b*log ((N:ℝ)/r)) →
        ∀ U, StrongNetAtLeast R ((r:ℝ)/N) X U → (1-δ)*(N*model b N r) ≤ U.card := by
  let B := exp (-(1/C))
  have p : 0 < B := exp_pos _
  have q : B < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  let ε := δ*(1-B)/2
  have ep : 0 < ε := by unfold ε;have := sub_pos.mpr q;positivity
  obtain ⟨I,fi,ni,s,d,x,u,a,lo,hi,z⟩ := mesh p.le q ep
  filter_upwards [sparse_limits x u lo hi] with t f
  intro α ρ R b N y k n
  obtain ⟨X,h,g⟩ := f y k n
  refine ⟨X,h,?_⟩
  intro r br m l U net
  have r0 := k.trans_le br
  have r1 : (0:ℝ) < r := by exact_mod_cast r0
  have wt : (N:ℝ)/r ≤ t := by
    apply le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr k)
      (Nat.cast_le.mpr br))
    rw [←n,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr k : (0:ℝ)<b).ne']
  let w := exp (-(b*log ((N:ℝ)/r)/r))
  have wB : w ≤ B := by
    apply exp_le_exp.mpr
    apply neg_le_neg
    rw [div_le_div_iff₀ c r1]
    linarith only [l]
  obtain ⟨i,j,L⟩ := z w (exp_pos _) wB
  have e := rate_le k m L u (slope_pos (lo i) (hi i)) wt
  have cost := g i r e U net
  apply le_trans _ cost
  rw [mul_left_comm,show model b N r = 1-w from rfl,mul_comm (N:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have err : 2*ε ≤ δ*(1-w) := by
    unfold ε
    linarith only [mul_le_mul_of_nonneg_left wB v.le]
  linarith only [err,j,a]

end Sample

end Wire

end
end EpsNets3D.Transversals.Switch
