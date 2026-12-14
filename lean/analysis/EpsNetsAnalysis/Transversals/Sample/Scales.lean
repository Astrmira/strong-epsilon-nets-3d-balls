module

public import EpsNetsAnalysis.Transversals.Sample.Groups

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

variable {m : ℕ} {s : I → ℝ} [Fintype A] [DecidableEq A] [Nonempty A]

theorem sparse_large (x : 0 < δ) (d : δ ≤ 1/2) (v : 0 < ξ)
    (lo : ∀ i,0 < s i) (hi : ∀ i,s i < 1) (z : ∀ i,2*ξ ≤ δ*slope (s i)^2)
    (mp : 1 < (m:ℝ)) (f : Fintype.card A=m^l) (a : G.legal) (h : G.Bounded (l*m))
    (p : 0 < P.card) (g : ∀ i,SparseTable G P (log (Fintype.card A)) (s i) ξ)
    (t0 : 1 < t) (r : Implements R b) (b0 : 0 < b) (n0 : t*b=N)
    (small : max (1/δ) (2*(m:ℝ)/(log m*ξ)) * (m:ℝ)^l ≤ t)
    (lb : (1-δ)*log t ≤ l*log m) :
    ∃ X : Finset α, X.card=N ∧ ∀ i, ∀ u : ℝ, u ≤ b*((1-δ)*log t*slope (s i)) →
      ∀ U, StrongNetAtLeast R (u/N) X U → (1-s i-2*δ)*N ≤ (U.card:ℝ) := by
  have ln : log (Fintype.card A) = l*log m := by rw [f,Nat.cast_pow,log_pow]
  have lp : 0 < log (Fintype.card A) := by
    rw [ln]
    exact lt_of_lt_of_le (mul_pos (by linarith) (log_pos t0)) lb
  have bp : 1 ≤ (b:ℝ) := by exact_mod_cast b0
  have bq : (0:ℝ) < b := by positivity
  have tp := zero_lt_one.trans t0
  have nn : 0 < N := Nat.cast_pos (α:=ℝ) |>.mp (n0 ▸ mul_pos tp bq)
  have e : (Fintype.card A:ℝ) = (m:ℝ)^l := by rw [f,Nat.cast_pow]
  have pm : (P.card:ℝ) ≤ δ*N := by
    apply (Nat.cast_le.mpr (card_le_univ P) : (P.card:ℝ) ≤ Fintype.card A).trans
    have c := (mul_le_mul_of_nonneg_right
      (le_max_left (1/δ) (2*(m:ℝ)/(log m*ξ))) (pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) l)).trans small
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ x] at c
    rw [e]
    have nt : t ≤ (N:ℝ) := n0 ▸ le_mul_of_one_le_right tp.le bp
    linarith only [c,mul_le_mul_of_nonneg_right nt x.le]
  obtain ⟨j,order,low⟩ := groups p pm
  have w : 2*(m:ℝ)/(log m*ξ)*Fintype.card A*b ≤ N := by
    rw [e,←n0]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (le_max_right (1/δ) _) (pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) l)).trans small) bq.le
  have c := residue (l:=l) v d (log_pos mp) w low
  rw [←ln] at c
  obtain ⟨X,Xc,y⟩ := sparse_sample (J:=Fin j) r a p lp h g
    (fun i => slope_pos (lo i) (hi i)) z (by simpa using order) nn (by simpa using c)
  refine ⟨X,Xc,?_⟩
  intro i u M U net
  have vv := slope_pos (lo i) (hi i)
  have w := M.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (lb.trans_eq ln.symm) vv.le) bq.le)
  apply reduce_cost x (lo i) (hi i) low order
  simpa only [Fintype.card_fin] using y i u w U net

theorem sparse_limits [Fintype I] [Nonempty I]
    (x : 0 < δ) (d : δ ≤ 1/2) (lo : ∀ i,0 < s i) (hi : ∀ i,s i < 1) :
    ∀ᶠ t : ℝ in atTop, ∀ {α ρ : Type} {R : ρ → α → Prop} {b N : ℕ},
      Implements R b → 0 < b → t*b=N →
      ∃ X : Finset α, X.card=N ∧ ∀ i, ∀ u : ℝ, u ≤ b*((1-δ)*log t*slope (s i)) →
        ∀ U, StrongNetAtLeast R (u/N) X U → (1-s i-2*δ)*N ≤ (U.card:ℝ) := by
  obtain ⟨ξ,v,z⟩ := select_error s (fun i => slope_pos (lo i) (hi i)) x
  obtain ⟨m,u,o⟩ := ((eventually_gt_atTop (1:ℕ)).and (Sparse.switch_estimate s lo hi v)).exists
  obtain ⟨K,q⟩ := eventually_atTop.mp o
  have mp : 1 < (m:ℝ) := by exact_mod_cast u
  have c : 0 < max (1/δ) (2*(m:ℝ)/(log m*ξ)) := lt_max_of_lt_left (by positivity)
  filter_upwards [eventually_gt_atTop (1:ℝ),depth mp x (by linarith) K c] with t t0 k
  obtain ⟨l,kl,small,lb,_⟩ := k
  obtain ⟨A,fa,da,na,G,P,f,a,h,_,p,_,_,g⟩ := q l kl
  intro α ρ R b N r b0 n0
  exact sparse_large x d v lo hi z mp f a h p g t0 r b0 n0 small lb

end Sample

end Wire

end
end EpsNets3D.Transversals.Switch
