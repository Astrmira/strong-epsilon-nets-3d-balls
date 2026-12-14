module

public import EpsNetsAnalysis.Transversals.SwitchLine.After
public import EpsNetsAnalysis.Transversals.DigitSwitch.Rotation

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset


variable {A B C Ω Ω' : Type}

open Mark Prob
variable [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
  {t r k : ℕ} {a b h p q ε η : ℝ} {w : Mark → ℝ}

variable [DecidableEq A] {m l u j i d : ℕ} {θ α v : ℝ}

variable {X : Draw A Ω}

variable {Y : Draw (Fin m) Ω} {z y : Fin m}

/-- 选取 J 个等距前驱。参数中保留整数取整带来的全部余量。 -/
structure Window (m : ℕ) (θ p : ℝ) where
  J : ℕ
  M : ℕ
  k : ℕ
  l : ℕ
  dev : ℝ
  size : 0 < J
  range : J ≤ M
  fits : M < m
  pos : 0 < dev
  start : 0 < p
  cap : p ≤ 1
  den : 0 ≤ θ
  lower : (k:ℝ)+dev ≤ ((M:ℝ)-J)*θ
  upper : (M:ℝ)*θ+dev ≤ l
  var : 2*(M*θ) ≤ dev^2
  ample : 2 ≤ (J:ℝ)*(p^l*(1/2))

namespace Window

variable (W : Window m θ p)

def shift (i : Fin W.J) := W.M-i.val

theorem short (i : Fin W.J) : W.shift i < m := (Nat.sub_le ..).trans_lt W.fits
theorem nonzero (i : Fin W.J) : 0 < W.shift i := by
  unfold shift
  have := W.range
  omega

def index (y : Fin m) (i : Fin W.J) := turn (W.short i) y

theorem unique (y : Fin m) : Function.Injective (W.index y) := by
  intro i j u
  have e := turn_inj (W.short i) (W.short j) y u
  have := W.range
  unfold shift at e
  ext;omega

def score (y : Fin m) (i : Fin W.J) := if W.shift i ≤ y.val then W.k else 0
def height := (W.k:ℝ)*(m-W.M)

theorem total_score (i : Fin W.J) :
    W.height ≤ ∑ y : Fin m,(W.score y i:ℝ) := by
  simp only [score,apply_ite Nat.cast,Nat.cast_zero]
  rw [←sum_filter,sum_const,count_ahead (W.short i),nsmul_eq_mul,
    Nat.cast_sub (W.short i).le,mul_comm]
  have h : W.shift i ≤ W.M := Nat.sub_le ..
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  gcongr

theorem piece (r : Y.uniform θ p) (y : Fin m) (i : Fin W.J) :
    2 ≤ (W.J:ℝ)*Y.joint.pr (fun x => Pay (Y.inks x) (Ioc (W.index y i) y) (W.score y i)) := by
  have a := W.range
  unfold score index
  split
  next u =>
    apply W.ample.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h : W.shift i ≤ W.M := Nat.sub_le ..
    have b : ((W.M:ℝ)-W.J)*θ ≤ (W.shift i:ℝ)*θ := by
      apply mul_le_mul_of_nonneg_right _ W.den
      rw [←Nat.cast_sub a]
      exact Nat.cast_le.mpr (Nat.sub_le_sub_left (by omega : i.val ≤ W.J) _)
    have g := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) W.den
    apply Draw.paid r W.start W.cap _ W.pos <;> rw [count_forward (W.short i) y u]
    · linarith [W.var]
    · linarith [W.lower]
    · linarith [W.upper]
  next u =>
    rw [wrap_empty _ _ (lt_of_not_ge u)]
    have e : Y.joint.pr (fun x => Pay (Y.inks x) ∅ 0)=1 := by simp [Law.pr,Pay]
    rw [e]
    apply W.ample.trans
    exact mul_le_mul_of_nonneg_left (by linarith [show p^W.l ≤ 1 from pow_le_one₀ W.start.le W.cap]) (by positivity)

end Window

end
end EpsNets3D.Transversals.Switch
