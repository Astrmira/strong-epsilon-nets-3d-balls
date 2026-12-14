module

public import EpsNetsAnalysis.Transversals.Sample.Dense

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

/-- 固定基数后，深度略低于对数。既能让整张表任意小于给定尺度，
也能保留对数首项。对稠密与稀疏两个构造使用同一个取整引理。 -/
theorem depth {m : ℕ} (a : 1 < (m:ℝ)) (x : 0 < ξ) (y : ξ < 1)
    (K : ℕ) (c : 0 < C) :
    ∀ᶠ t : ℝ in atTop, ∃ l : ℕ, K ≤ l ∧ C*(m:ℝ)^l ≤ t ∧
      (1-ξ)*log t ≤ (l:ℝ)*log m ∧ (l:ℝ)*log m ≤ log t := by
  have p := log_pos a
  have u : 0 < 1-ξ/2 := by linarith
  filter_upwards [eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop ((K:ℝ)*log m/(1-ξ/2))),
    tendsto_log_atTop.eventually (eventually_ge_atTop (log C/(ξ/2))),
    tendsto_log_atTop.eventually (eventually_ge_atTop (log m/(ξ/2)))] with t b q w r
  have e := log_pos b
  rw [div_le_iff₀ u] at q
  rw [div_le_iff₀ (by positivity : 0 < ξ/2)] at w r
  let l := ⌊log t*(1-ξ/2) / log m⌋₊
  have z : K ≤ l := Nat.le_floor ((le_div_iff₀ p).mpr q)
  have f : (l:ℝ)*log m ≤ log t*(1-ξ/2) :=
    (le_div_iff₀ p).mp (Nat.floor_le (by positivity))
  have g : log t*(1-ξ/2) < ((l:ℝ)+1)*log m :=
    (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  refine ⟨l,z,?_,by linarith,by nlinarith⟩
  have m0 : 0 < (m:ℝ) := zero_lt_one.trans a
  apply (log_le_log_iff (by positivity) (zero_lt_one.trans b)).mp
  rw [log_mul c.ne' (by positivity),log_pow]
  linarith

theorem radix_gt (h : 1 < (k:ℝ)) : 1 < (radix k:ℝ) := by
  have p := log_pos h
  have u : 1 ≤ ⌈log (k:ℝ)^2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have v : k ≤ radix k := Nat.le_mul_of_pos_right _ u
  exact h.trans_le (Nat.cast_le.mpr v)

theorem small_loss (v : 0 < δ) :
    ∃ ξ : ℝ,0 < ξ ∧ ξ ≤ 1/8 ∧ 6*ξ ≤ δ :=
  ⟨min (δ/6) (1/8),by positivity,min_le_right _ _,by linarith [min_le_left (δ/6) ((1:ℝ)/8)]⟩

/-- 将整张表分成 q 批，每批 b 组。取整损失由预留的一个误差项支付。 -/
theorem batches (n0 : 0 < n) (nt : (n:ℝ) ≤ t) (x : 0 < ξ) (u : ξ ≤ 1/8)
    (p : 1 ≤ ξ*L) :
    ∃ q : ℕ, 0 < q ∧ (1-3*ξ)*L*t ≤ q*(n:ℝ) ∧
      q*(n:ℝ) ≤ (1-ξ)*(L*(1-ξ))*t := by
  have f : (0:ℝ)<n := by exact_mod_cast n0
  have t0 := f.trans_le nt
  have l0 : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le p) x.le
  have e : 0 < 1-3*ξ := by linarith
  let a := (1-3*ξ)*L*t/(n:ℝ)
  have c : 0 < a := by unfold a; positivity
  refine ⟨⌈a⌉₊,Nat.ceil_pos.mpr c,(div_le_iff₀ f).mp (Nat.le_ceil _),?_⟩
  have b := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one c.le) f
  rw [add_mul,one_mul,show a*(n:ℝ)=(1-3*ξ)*L*t from div_mul_cancel₀ _ f.ne'] at b
  have g := mul_le_mul_of_nonneg_right p t0.le
  have r := mul_nonneg (sq_nonneg ξ) (mul_nonneg l0.le t0.le)
  linarith

end Sample

end Wire

end
end EpsNets3D.Transversals.Switch
