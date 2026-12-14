module

public import EpsNetsAnalysis.Transversals.Grid.Fixed
public import EpsNetsAnalysis.Transversals.Shallow.Refine
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace EpsNets3D.Transversals.Omit
noncomputable section
open scoped Classical
open Finset


open Grid Shallow Real
variable {α ρ : Type} {R : ρ → α → Prop} {N k m r : ℕ}

def root (N k : ℕ) := (N:ℝ) ^ (k:ℝ)⁻¹
def order (N k : ℕ) := (N:ℝ) ^ (1-(k:ℝ)⁻¹)

theorem root_pos (n : 0 < N) (k : ℕ) : 0 < root N k := by
  unfold root
  positivity

theorem root_ge (n : 0 < N) (k : ℕ) : 1 ≤ root N k :=
  Real.one_le_rpow (by exact_mod_cast (n : 1 ≤ N)) (by positivity)

theorem root_gt (n : 1 < N) (q : 0 < k) : 1 < root N k :=
  Real.one_lt_rpow (by exact_mod_cast n) (by positivity)

theorem root_pow (N : ℕ) (q : 0 < k) : (root N k)^k = N := by
  exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) q.ne'

theorem order_eq (n : 0 < N) (k : ℕ) : order N k = N/root N k := by
  rw [order,Real.rpow_sub (by positivity),Real.rpow_one,root]

theorem order_mul (n : 0 < N) (k : ℕ) : order N k * root N k = N := by
  rw [order_eq n,div_mul_cancel₀ _ (root_pos n k).ne']

theorem order_pow (n : 0 < N) (q : 0 < k) : order N k = (root N k)^(k-1) := by
  apply mul_right_cancel₀ (root_pos n k).ne'
  rw [order_mul n,←pow_succ,Nat.sub_add_cancel q,root_pow N q]

theorem order_pos (n : 0 < N) (k : ℕ) : 0 < order N k := by
  rw [order_eq n]
  exact div_pos (by positivity) (root_pos n k)

theorem rounded (n : 1 < N) (q : 0 < k) :
    let m := ⌈root N k⌉₊
    2 ≤ m ∧ N ≤ m^k ∧ (m:ℝ) ≤ root N k + 1 := by
  have x := root_gt n q
  have y := Nat.le_ceil (root N k)
  have l : 1 < ⌈root N k⌉₊ := by exact_mod_cast x.trans_le y
  have h := pow_le_pow_left₀ (root_pos (by omega) k).le y k
  rw [root_pow N q] at h
  exact ⟨l,by exact_mod_cast h,(Nat.ceil_lt_add_one (by linarith : 0 ≤ root N k)).le⟩

end
end EpsNets3D.Transversals.Omit
