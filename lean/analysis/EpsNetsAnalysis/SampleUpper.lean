module

public import EpsNetsAnalysis.SampleSwaps

@[expose] public section

namespace EpsNets3D.SampleBound
noncomputable section
open scoped Classical
open Finset

open BinaryGrid
variable {α ρ : Type} {R : ρ → α → Prop}

def Growth (R : ρ → α → Prop) (k : ℕ) : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ x : Word α m, (traces R x).card ≤ (m+1)^k

def upper (ε : ℝ) := 8192*(lg (1/ε)+2)/ε

private theorem sample_cut (d : ℕ) :
    let h := 2048*(d+1)
    let m := 2*2^d*h
    2*2^d*((m+1)^25*(m+1)^25) < 2^h := by
  let h := 2048*(d+1)
  let m := 2*2^d*h
  have hd : d+1 ≤ 2^d := by
    induction d with
    | zero => decide
    | succ d ih => rw [pow_succ]; omega
  have hm : m+1 ≤ 2^(13+d+d) := by
    have e : m ≤ 2^(12+d+d) := by
      rw [pow_add,pow_add]
      exact (Nat.mul_le_mul_left (2*2^d) (Nat.mul_le_mul_left 2048 hd)).trans (by ring_nf; exact le_rfl)
    rw [show 13+d+d = 12+d+d+1 by omega,pow_succ]
    have h0 : 0 < (2:ℕ)^(12+d+d) := by positivity
    rw [mul_two]
    exact Nat.add_le_add e h0
  have hb := Nat.pow_le_pow_left hm 25
  apply lt_of_le_of_lt (Nat.mul_le_mul_left (2*2^d) (Nat.mul_le_mul hb hb))
  rw [← pow_mul,← pow_add,← pow_succ',← pow_add]
  exact pow_lt_pow_right₀ (by decide) (by omega)

/-- 双样本换位计数只用一阶矩，允许重合的样本位置。取像后仍是强网。 -/
theorem Growth.net (g : Growth R 25) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1)
    (P : Finset α) (hp : P.Nonempty) :
    ∃ N : Finset α, StrongNetAtLeast R ε P N ∧ (N.card:ℝ) ≤ upper ε := by
  obtain ⟨j,h1,h2⟩ := exists_nat_pow_near (x := 1/ε) (y := (2:ℝ))
    ((le_div_iff₀ he).mpr (by linarith)) (by norm_num)
  let d := j+1
  let D : ℕ := 2^d
  let h : ℕ := 2048*(d+1)
  let m := 2*D*h
  have hd : 0 < D := by unfold D; positivity
  have hh : 0 < h := by unfold h; positivity
  have hm : 1 ≤ m := Nat.succ_le_of_lt (by unfold m; positivity)
  have em : 1 ≤ ε*D := by
    rw [div_lt_iff₀ he] at h2
    unfold D d
    push_cast
    linarith
  obtain ⟨N,hN,hc⟩ := trace_growth_to_net R hh hd (show m = 2*D*h from rfl)
    (sample_cut d) (g m hm) em P hp
  refine ⟨N,hN,(Nat.cast_le.mpr hc).trans ?_⟩
  have hl := lg_mono (by positivity) h1
  rw [lg_pow] at hl
  have eh : (h:ℝ) ≤ 2048*(lg (1/ε)+2) := by
    unfold h d
    push_cast
    linarith
  have ed : ε*D ≤ 2 := by
    rw [le_div_iff₀ he] at h1
    unfold D d
    push_cast
    rw [pow_succ]
    linarith
  unfold upper m
  rw [le_div_iff₀ he]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ed (Nat.cast_nonneg (α := ℝ) h),eh]

end
end EpsNets3D.SampleBound
