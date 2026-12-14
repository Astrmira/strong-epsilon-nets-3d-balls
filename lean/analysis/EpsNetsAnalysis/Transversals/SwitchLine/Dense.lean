module

public import EpsNetsAnalysis.Transversals.SwitchLine.Select

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Real

/-- 同一基数的所有报酬共用这个截断参数。 -/
def width (m : ℕ) : ℝ := 1/(m:ℝ)^2

theorem ready_of {m : ℕ} {θ : ℝ} {w : Mark → ℝ} (a : 1 ≤ m)
    (h : ∀ p, 0 ≤ p → p ≤ 1 → 0 < rewardMean θ p w →
      width m ≤ θ*p ∧ ∃ W : Window m θ p,rewardMean θ p w ≤ θ*p*W.rate) :
    Ready m θ (width m) w := by
  have g : (1:ℝ) ≤ m := by exact_mod_cast a
  have t : (0:ℝ) < m := by linarith
  refine ⟨by unfold width;positivity,?_,?_,h⟩
  · rw [width,div_le_iff₀ (by positivity)];nlinarith
  rw [width,mul_one_div,div_self (by positivity)];norm_num

namespace Dense

def beta (K : ℝ) := log K / K

def wage (K ξ : ℝ) (c : Mark) : ℝ :=
  if c=blank then 0 else K * (2-ξ-(if c=red then 1/beta K else 0))

theorem mean (K ξ p θ : ℝ) :
    rewardMean θ p (wage K ξ) = θ * (K*(2-(1-p)/beta K-ξ)) := by
  simp [rewardMean,wage]
  ring

/-- 整数基数只需满足这些可直接核查的实数条件。 -/
structure Reg (m : ℕ) (K δ ξ : ℝ) : Prop where
  scale : 1 < K
  pos : 0 < δ
  small : δ ≤ 1/10
  slack : 20*δ ≤ ξ
  tail : beta K ≤ δ/8
  tall : 2 ≤ δ^2*(ξ*K)
  room : 4*K ≤ δ*m
  mass : log (8/(δ*ξ)) ≤ δ/2*log K

variable {m : ℕ} {K δ ξ p : ℝ}

theorem Reg.base (r : Reg m K δ ξ) : 2 ≤ m := by
  have : (2:ℝ) ≤ m := by
    have a := mul_le_mul_of_nonneg_right r.small (Nat.cast_nonneg (α:=ℝ) m)
    linarith [r.room,r.scale]
  exact_mod_cast this

theorem Reg.cost (r : Reg m K δ ξ) (v : p ≤ 1) (a : ξ < 2-(1-p)/beta K) :
    1-δ/4 ≤ p ∧ 2-(1-p)/beta K ≤ 2 ∧
    -(1-δ/2)*log K ≤ (1-δ)*((2-(1-p)/beta K)*K)*log p := by
  have k := r.scale
  have d := r.pos
  have b := r.small
  have x : 0 < ξ := by linarith [r.slack]
  have h : 0 < K := by linarith
  have l := log_pos k
  have z : 0 < beta K := div_pos l h
  let y := (1-p)/beta K
  have y0 : 0 ≤ y := div_nonneg (by linarith) z.le
  have y1 : 1-p < 2*beta K := (div_lt_iff₀ z).mp (by linarith)
  have f : 1-δ/4 ≤ p := by linarith [r.tail]
  have n : 0 < p := by linarith
  refine ⟨f,by change 2-y ≤ 2;linarith,?_⟩
  have lp : p*(-log p) ≤ 1-p := by
    have e := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr n)) n.le
    rw [log_inv,mul_sub,mul_inv_cancel₀ n.ne'] at e
    linarith
  have eq : (1-p)*K=y*log K := by
    unfold y beta
    field_simp
  have hy : 0 ≤ 2-y := by change ξ < 2-y at a;linarith
  have bound : ((2-y)*K)*(p*(-log p)) ≤ log K := by
    calc
      _ ≤ ((2-y)*K)*(1-p) := mul_le_mul_of_nonneg_left lp (by positivity)
      _ = ((2-y)*y)*log K := by rw [mul_assoc,mul_comm K,eq];ring
      _ ≤ _ := mul_le_of_le_one_left l.le (by nlinarith [sq_nonneg (1-y)])
  have fac : 1-δ ≤ p*(1-δ/2) := by
    nlinarith only [mul_le_mul_of_nonneg_right f (show 0 ≤ 1-δ/2 by linarith),sq_nonneg δ,d]
  apply le_of_mul_le_mul_left _ n
  change _ ≤ p*((1-δ)*((2-y)*K)*log p)
  linarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ 1-δ by linarith),
    mul_le_mul_of_nonneg_right fac l.le]

theorem Reg.ready (r : Reg m K δ ξ) {θ : ℝ} (loθ : 1/2 ≤ θ) (hiθ : θ ≤ 1) :
    Ready m θ (width m) (wage K ξ) := by
  apply ready_of (by have := r.base;omega)
  intro p _ v a
  rw [mean] at a ⊢
  have gθ : 0 < θ := by linarith
  have k : 0 < K := by linarith [r.scale]
  have d := r.pos
  have b := r.small
  have x : 0 < ξ := by linarith [r.slack]
  let y := 2-(1-p)/beta K
  have y0 : ξ < y := sub_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_right a gθ.le) k.le)
  obtain ⟨u,hi,cost⟩ := r.cost v y0
  change y ≤ 2 at hi
  have n : 0 < p := by linarith
  have mt : (2:ℝ) ≤ m := by exact_mod_cast r.base
  constructor
  · rw [width,div_le_iff₀ (by positivity : (0:ℝ) < m^2)]
    have low := mul_le_mul loθ (show (1:ℝ)/2 ≤ p by linarith) (by norm_num) gθ.le
    nlinarith only [mul_le_mul_of_nonneg_right low
      (sq_nonneg (m:ℝ)),show (4:ℝ) ≤ (m:ℝ)^2 by nlinarith]
  have lo : ξ*K ≤ y*K := mul_le_mul_of_nonneg_right y0.le k.le
  have up : y*K ≤ 2*K := mul_le_mul_of_nonneg_right hi k.le
  have q : 0 < y*K := lt_of_lt_of_le (by positivity) lo
  have mass : log (8*θ/(δ*(y*K))) ≤ (1-δ)*(y*K)*log p := by
    apply le_trans _ cost
    calc
      _ ≤ log (8/(δ*ξ)/K) := by
        apply log_le_log (by positivity)
        have eq : 8/(δ*ξ)/K=8/(δ*(ξ*K)) := by field_simp
        rw [eq]
        apply le_trans (div_le_div_of_nonneg_right (show 8*θ ≤ 8 by linarith) (by positivity))
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left lo d.le)
      _ = log (8/(δ*ξ))-log K := log_div (by positivity) k.ne'
      _ ≤ _ := by linarith [r.mass]
  obtain ⟨W,g⟩ := Window.select d b gθ hiθ n v q
    (r.tall.trans (mul_le_mul_of_nonneg_left lo (sq_nonneg _)))
    (by linarith only [up,r.room,mul_le_mul_of_nonneg_left loθ (show 0 ≤ δ*m by positivity)]) mass
  refine ⟨W,?_⟩
  rw [mul_assoc θ p]
  apply mul_le_mul_of_nonneg_left _ gθ.le
  have q1 : 1-9*δ ≤ p*(1-8*δ) := by
    nlinarith only [mul_le_mul_of_nonneg_right u (show 0 ≤ 1-8*δ by linarith),sq_nonneg δ,d]
  change K*(y-ξ) ≤ _
  linarith only [mul_le_mul_of_nonneg_left g n.le,mul_le_mul_of_nonneg_right q1 q.le,
    mul_le_mul_of_nonneg_left up d.le,mul_le_mul_of_nonneg_right r.slack k.le,
    mul_pos d k]

end Dense

end
end EpsNets3D.Transversals.Switch
