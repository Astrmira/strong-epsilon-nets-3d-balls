module

public import EpsNetsAnalysis.Transversals.Sample.Depth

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

open Switch.Dense
variable {q l n : ℕ} {t ξ C β L δ : ℝ}

theorem retain_lead (x : 0 < ξ) (u : ξ ≤ 1/8) (d : 6*ξ ≤ δ)
    (p : 0 < log t) (a : (1-ξ)*log t ≤ (1+ξ)*L) :
    (1-δ)*log t ≤ (1-3*ξ)*L := by
  have c : (1+ξ)*(1-δ) ≤ (1-3*ξ)*(1-ξ) := by
    nlinarith [mul_le_mul_of_nonneg_left d x.le]
  apply le_of_mul_le_mul_left _ (show 0 < 1+ξ by positivity)
  linarith only [mul_le_mul_of_nonneg_right c p.le,
    mul_le_mul_of_nonneg_left a (show 0 ≤ 1-3*ξ by linarith)]

/-- n 是单组分摊的样本数，L 是单组可以保证漏掉的点数。所有参数先于维数选择。 -/
def Stock (t δ ξ C : ℝ) :=
  ∃ (n : ℕ) (L : ℝ), 0 < n ∧ 0 < L ∧ (n:ℝ) ≤ (1-ξ)*L*t ∧ L ≤ ξ*C*log t ∧
    ∀ {α ρ : Type} {R : ρ → α → Prop} {b M N : ℕ}, Implements R b →
      0 < M → n*b*M ≤ N → ∃ X : Finset α, X.card=N ∧
        ∀ ε : ℝ, ε*N ≤ b*L*M → ∀ U, StrongNetAtLeast R ε X U →
          (1-δ)*(t*(b*log t)) ≤ U.card

theorem stock_from [Fintype A] [DecidableEq A] [Nonempty A]
    (k0 : 1 < (k:ℝ)) (x : 0 < ξ) (u : ξ ≤ 1/8) (d : 6*ξ ≤ δ) (p : 1 < t)
    (l0 : 1 ≤ ξ*(l:ℝ)) (l1 : l*log (radix k) ≤ log t)
    (a : (1-ξ)*log t ≤ (1+ξ)*((l:ℝ)*log k))
    (small : (Fintype.card A:ℝ) ≤ t)
    (h : G.legal) (g : DenseTable G (l*k) (beta k) ξ) :
    Stock t δ ξ ((k:ℝ)/log (radix k)/ξ) := by
  have lp : (0:ℝ) < l := pos_of_mul_pos_right (zero_lt_one.trans_le l0) x.le
  have kp := zero_lt_one.trans k0
  have mp := log_pos (radix_gt k0)
  have lv := log_pos k0
  have f := log_pos p
  have v : 0 < beta k := div_pos lv kp
  have w : 1 ≤ ξ*((l:ℝ)*k) := by
    rw [←mul_assoc]
    exact one_le_mul_of_one_le_of_one_le l0 k0.le
  obtain ⟨q,q0,e,r⟩ := batches Fintype.card_pos small x u w
  have j : 0 < 1-ξ := by linarith
  refine ⟨q*Fintype.card A,(l:ℝ)*k*(1-ξ),by positivity,by positivity,
    by push_cast;exact r,?_,?_⟩
  · rw [mul_div_cancel₀ _ x.ne',div_mul_eq_mul_div,le_div_iff₀ mp]
    have b := mul_le_mul_of_nonneg_right l1 kp.le
    have z := mul_nonneg x.le (mul_nonneg (mul_nonneg lp.le mp.le) kp.le)
    linarith
  intro α ρ R b M N z m order
  obtain ⟨X,c,s⟩ := dense_sample z h g (by positivity) v m
    (q:=q) (N:=N) (by convert order using 1;ring)
  refine ⟨X,c,?_⟩
  intro ε ht U net
  apply le_trans _ (s ε (by linarith only [ht]) U net)
  have lead := retain_lead x u d f a
  have w1 := mul_le_mul_of_nonneg_left lead (show 0 ≤ t*b by have := zero_lt_one.trans p; positivity)
  have w2 := mul_le_mul_of_nonneg_right e (show 0 ≤ b*beta k by positivity)
  have eq : (k:ℝ)*beta k=log k := mul_div_cancel₀ _ kp.ne'
  have w3 := congrArg (fun r => (1-3*ξ)*l*t*b*r) eq
  linarith only [w1,w2,w3]

theorem stock_ready (x : 0 < ξ) (u : ξ ≤ 1/8) (d : 6*ξ ≤ δ) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ t : ℝ in atTop, Stock t δ ξ C := by
  obtain ⟨k,v,r,g⟩ := ((eventually_gt_atTop (1:ℕ)).and
    ((overhead_radix x).and (Switch.Dense.switch_estimate x))).exists
  have k0 : 1 < (k:ℝ) := by exact_mod_cast v
  have kp := zero_lt_one.trans k0
  have h := radix_gt k0
  have mp := log_pos h
  obtain ⟨K,a⟩ := eventually_atTop.mp g
  refine ⟨(k:ℝ)/log (radix k)/ξ,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),
    depth h x (by linarith) (max K ⌈1/ξ⌉₊) (C:=1) zero_lt_one] with t p f
  obtain ⟨l,e,lt,lb,ub⟩ := f
  obtain ⟨A,fa,da,na,G,n,w,_,z⟩ := a l ((le_max_left ..).trans e)
  have l0 : 1 ≤ ξ*(l:ℝ) := by
    rw [mul_comm,←div_le_iff₀ x]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans e))
  apply stock_from k0 x u d p l0 ub _ _ w z
  · linarith only [lb,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) l)]
  rw [n,Nat.cast_pow]
  simpa only [one_mul] using lt

end Sample

end Wire

end
end EpsNets3D.Transversals.Switch
