module

public import EpsNetsAnalysis.Transversals.SwitchLine.Layers

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Real

namespace Window

variable {m : ℕ} {θ p δ T : ℝ}

/-- 一次向下取整在乘回抽样率后最多损失一个单位。 -/
theorem rounded {u : ℝ} (g : 0 < θ) (h : θ ≤ 1) (b : 0 ≤ u) :
    u - 1 ≤ (⌊u/θ⌋₊ : ℝ)*θ ∧ (⌊u/θ⌋₊ : ℝ)*θ ≤ u := by
  have a := (div_lt_iff₀ g).mp (Nat.lt_floor_add_one (u/θ))
  exact ⟨by linarith, (le_div_iff₀ g).mp (Nat.floor_le (by positivity))⟩

/-- 统一窗口。以 T 表示希望得到的有效位移，较低保留率只放大地址跨度。
截断尾部使用整个偏差带，因而无需精确二项质量的局部极限定理。 -/
theorem select (d : 0 < δ) (b : δ ≤ 1/10)
    (g : 0 < θ) (h : θ ≤ 1) (u : 0 < p) (v : p ≤ 1)
    (t : 0 < T) (a : 2 ≤ δ^2*T) (f : T ≤ δ*m*θ)
    (z : log (8*θ/(δ*T)) ≤ (1-δ)*T*log p) :
    ∃ W : Window m θ p, (1-8*δ)*T ≤ W.rate := by
  let M := ⌊(1-3*δ)*T/θ⌋₊
  let J := ⌊δ*T/θ⌋₊
  let k := ⌊(1-6*δ)*T⌋₊
  let l := ⌊(1-δ)*T⌋₊
  have c : 2 ≤ δ*T := a.trans (mul_le_mul_of_nonneg_right (by nlinarith) t.le)
  obtain ⟨ml,mr⟩ := rounded g h (mul_nonneg (show 0 ≤ 1-3*δ by linarith) t.le)
  obtain ⟨jl,jr⟩ := rounded g h (show 0 ≤ δ*T by positivity)
  change _ ≤ (M:ℝ)*θ at ml
  change (M:ℝ)*θ ≤ _ at mr
  change _ ≤ (J:ℝ)*θ at jl
  change (J:ℝ)*θ ≤ _ at jr
  have kl : (k:ℝ) ≤ (1-6*δ)*T := Nat.floor_le (mul_nonneg (by linarith) t.le)
  have kr : (1-6*δ)*T < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have ll : (l:ℝ) ≤ (1-δ)*T := Nat.floor_le (mul_nonneg (by linarith) t.le)
  have lr : (1-δ)*T < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have dt : δ*T ≤ T/10 := by linarith only [mul_le_mul_of_nonneg_right b t.le]
  have j : 0 < J := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero,zero_mul] at jl
    linarith only [jl,c]
  have jm : J ≤ M := (Nat.cast_le (α:=ℝ)).mp
    (le_of_mul_le_mul_right (by linarith only [ml,jr,c,dt]) g)
  have ms : (M:ℝ) ≤ δ*m := le_of_mul_le_mul_right (by linarith only [mr,c,f]) g
  have mp : (0:ℝ) < m := by
    have : (0:ℝ) < M := by exact_mod_cast j.trans_le jm
    by_contra! e
    linarith only [this,ms,mul_nonpos_of_nonneg_of_nonpos d.le e]
  have mm : M < m := by
    exact_mod_cast ms.trans_lt (by nlinarith only [mul_le_mul_of_nonneg_right b mp.le,mp] :
      δ*m < (m:ℝ))
  have el : 8*θ/(δ*T) ≤ p^l := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    exact z.trans (mul_le_mul_of_nonpos_right ll (log_nonpos u.le v))
  have pl := (div_le_iff₀ (by positivity : 0 < δ*T)).mp el
  have am : 2 ≤ (J:ℝ)*(p^l*(1/2)) := by
    apply le_of_mul_le_mul_right _ g
    linarith only [pl,mul_le_mul_of_nonneg_left (show δ*T ≤ 2*((J:ℝ)*θ) by
      linarith only [jl,c]) (pow_nonneg u.le l)]
  let W : Window m θ p :=
    ⟨J,M,k,l,δ*T,j,jm,mm,by positivity,u,v,g.le,
      by linarith only [kl,ml,jr,c],by linarith only [mr,lr,c],
      by linarith only [mr,c,mul_le_mul_of_nonneg_right a t.le],am⟩
  refine ⟨W, (le_div_iff₀ mp).mpr ?_⟩
  change (1-8*δ)*T*m ≤ (k:ℝ)*((m:ℝ)-M)
  have km := mul_le_mul_of_nonneg_right ms (show 0 ≤ (k:ℝ) by positivity)
  have kt := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ T by linarith only [kl,c])
    (show 0 ≤ δ*m by positivity)
  linarith only [km,kt,mul_le_mul_of_nonneg_right (show (1-7*δ)*T ≤ (k:ℝ) by linarith only [kr,c]) mp.le]

end Window

end
end EpsNets3D.Transversals.Switch
