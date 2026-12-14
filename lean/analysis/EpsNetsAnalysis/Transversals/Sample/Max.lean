module

public import EpsNetsAnalysis.Transversals.Sample.Stock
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

open Switch.Dense
variable {q l n : ℕ} {t ξ C β L δ : ℝ}

variable {r : ℕ}

theorem Stock.strong (g : Stock t δ ξ C) (v : 0 < t) (u : 0 < ξ) (p : 0 < b)
    (z : Implements R b) :
    (↑((1-δ)*(t*(b*log t))) : EReal) ≤ extremalStrongNetSize R (1/t) := by
  obtain ⟨n,L,h,l,w,_,f⟩ := g
  have a : (n:ℝ) ≤ L*t := w.trans (by nlinarith [mul_pos u (mul_pos l v)])
  obtain ⟨X,c,e⟩ := f z (M:=1) one_pos (N:=n*b) (by simp)
  have m : X.Nonempty := card_pos.mp (by rw [c];positivity)
  have q : 1/t*(↑(n*b:ℕ):ℝ) ≤ b*L*1 := by
    push_cast
    rw [div_mul_eq_mul_div,div_le_iff₀ v]
    linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) b)]
  obtain ⟨U,d,y⟩ := Grid.least R (one_div_pos.mpr v) m
  have j := e (1/t) (by simpa using q) U d
  rw [y] at j
  exact (EReal.coe_le_coe_iff.mpr j).trans (le_iSup_of_le ⟨X,m⟩ le_rfl)

/-- 复制份数向上取整，多用的一份由稠密表预留的余量支付。 -/
theorem repeat_count (w : (n:ℝ) ≤ (1-ξ)*L*t) (l : 0 < L) (u : ξ ≤ 1)
    (p : 0 < b) (a : 0 < r) (v : 0 < t) (e : t*r=N)
    (x : b*L ≤ ξ*r) :
    ∃ M : ℕ, 0 < M ∧ n*b*M ≤ N ∧ (r:ℝ) ≤ b*L*M := by
  have b0 : (0:ℝ)<b := by exact_mod_cast p
  have h := mul_pos b0 l
  let m := (r:ℝ)/(b*L)
  have m0 : 0 < m := by unfold m; positivity
  let M := ⌈m⌉₊
  have c : b*L*M ≤ (1+ξ)*r := by
    have d := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one m0.le).le h.le
    rw [mul_add,mul_one,show b*L*m=(r:ℝ) from mul_div_cancel₀ _ h.ne'] at d
    change b*L*M ≤ ↑r+b*L at d
    linarith
  refine ⟨M,Nat.ceil_pos.mpr m0,?_,(div_le_iff₀' h).mp (Nat.le_ceil m)⟩
  have y : (n:ℝ)*b*M ≤ N := by
    calc
      _ ≤ (1-ξ)*L*t*b*M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      _ = ((1-ξ)*t)*(b*L*M) := by ring
      _ ≤ ((1-ξ)*t)*((1+ξ)*r) := mul_le_mul_of_nonneg_left c
        (mul_nonneg (sub_nonneg.mpr u) v.le)
      _ ≤ t*r := by linarith only [mul_nonneg (sq_nonneg ξ) (mul_nonneg v.le (Nat.cast_nonneg (α:=ℝ) r))]
      _ = _ := e
  exact_mod_cast y

theorem Stock.fixed (g : Stock t δ ξ C) (v : 1 < t) (u : 0 < ξ) (y : ξ ≤ 1)
    (p : 0 < b) (a : 0 < r) (e : t*r=N) (x : C*(b*log t) ≤ r) (z : Implements R b) :
    (1-δ)*(t*(b*log t)) ≤ (H R N r:ℝ) := by
  obtain ⟨n,L,_,l,w,j,f⟩ := g
  have q := zero_lt_one.trans v
  have x' : b*L ≤ ξ*r := by
    linarith only [mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℝ) b),
      mul_le_mul_of_nonneg_left x u.le]
  obtain ⟨M,o,t0,j0⟩ := repeat_count w l y p a q e x'
  obtain ⟨X,c,h⟩ := f z o t0
  have n0 : (0:ℝ)<N := e ▸ mul_pos q (Nat.cast_pos.mpr a)
  have nn : X.Nonempty := card_pos.mp (by rw [c];exact Nat.cast_pos.mp n0)
  have d := h ((r:ℝ)/N) (by rwa [div_mul_cancel₀ _ n0.ne'])
  rw [←c] at d ⊢
  exact Grid.H_ge a nn d

theorem dense_limits (v : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      ∀ {α ρ : Type} {R : ρ → α → Prop} {b : ℕ}, 0 < b → Implements R b →
        (↑((1-δ)*(t*(b*log t))) : EReal) ≤ extremalStrongNetSize R (1/t) ∧
        ∀ {N r : ℕ}, 0 < r → t*r=N → C*(b*log t) ≤ r →
          (1-δ)*(t*(b*log t)) ≤ (H R N r:ℝ) := by
  obtain ⟨ξ,x,u,d⟩ := small_loss v
  obtain ⟨C,c,g⟩ := stock_ready x u d
  refine ⟨C,c,?_⟩
  filter_upwards [g,eventually_gt_atTop (1:ℝ)] with t a f
  intro α ρ R b p z
  exact ⟨a.strong (zero_lt_one.trans f) x p z,
    fun k n w => a.fixed f x (by linarith) p k n w z⟩

end Sample

end Wire

end
end EpsNets3D.Transversals.Switch
