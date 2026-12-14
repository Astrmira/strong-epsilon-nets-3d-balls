module

public import EpsNetsAnalysis.Transversals.Sample.Sparse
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

open Sparse
variable {g l n r : ℕ} {t ξ C β L δ : ℝ}

/-- 同一保留集服务于每条指定切线。 -/
theorem select_error [Finite I] (s : I → ℝ) (v : ∀ i,0 < slope (s i)) (p : 0 < δ) :
    ∃ ξ : ℝ,0 < ξ ∧ ∀ i,2*ξ ≤ δ*slope (s i)^2 := by
  have u (i : I) : ∀ᶠ t in 𝓝[>] (0:ℝ),2*t < δ*slope (s i)^2 :=
    near_lt (f:=fun t => 2*t) (g:=fun _ => δ*slope (s i)^2)
      (continuousAt_const.mul continuousAt_id) continuousAt_const
      (by simpa using mul_pos p (sq_pos_of_pos (v i)))
  obtain ⟨ξ,a,h⟩ := (tiny_pos.and (eventually_all.mpr u)).exists
  exact ⟨ξ,a,fun i => (h i).le⟩

theorem groups (n0 : 0 < n) (s : (n:ℝ) ≤ δ*N) :
    ∃ g : ℕ, g*n ≤ N ∧ (1-δ)*N ≤ g*(n:ℝ) := by
  have v : (0:ℝ) < n := by exact_mod_cast n0
  let g := ⌊(N:ℝ)/n⌋₊
  have c : (g:ℝ)*n ≤ N := (le_div_iff₀ v).mp (Nat.floor_le (by positivity))
  have d : (N:ℝ) < ((g:ℝ)+1)*n := (div_lt_iff₀ v).mp (Nat.lt_floor_add_one _)
  exact ⟨g,by exact_mod_cast c,by linarith⟩

theorem residue {m a : ℕ} (v : 0 < ξ) (x : δ ≤ 1/2) (mp : 0 < log m)
    (h : 2*(m:ℝ)/(log m*ξ)*a*b ≤ N) (e : (1-δ)*N ≤ g*(n:ℝ)) :
    a*(b*(↑(l*m:ℕ):ℝ)) ≤ (l*log m)*(g*n*ξ) := by
  have w : (N:ℝ) ≤ 2*(g*(n:ℝ)) := by
    linarith only [e,mul_le_mul_of_nonneg_right x (Nat.cast_nonneg (α:=ℝ) N)]
  have p := h.trans w
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at p
  push_cast
  linarith only [mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α:=ℝ) l)]

theorem reduce_cost {a g : ℕ} {s : ℝ} (v : 0 < δ) (y : 0 < s) (q : s < 1)
    (e : (1-δ)*N ≤ g*(n:ℝ)) (h : g*n ≤ N)
    (p : g*(n:ℝ)*(1-s-δ) ≤ a) :
    (1-s-2*δ)*N ≤ (a:ℝ) := by
  have t : g*(n:ℝ) ≤ N := by exact_mod_cast h
  linarith only [p,mul_le_mul_of_nonneg_right e (sub_nonneg.mpr q.le),
    mul_le_mul_of_nonneg_left t v.le,mul_nonneg y.le
      (mul_nonneg v.le (Nat.cast_nonneg (α:=ℝ) N))]

end Sample

end Wire

end
end EpsNets3D.Transversals.Switch
