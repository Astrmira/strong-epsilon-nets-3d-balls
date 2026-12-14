module

public import EpsNetsAnalysis.Transversals.Shallow.Charges

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Prob

variable {I : Type} [DecidableEq I] [Fintype I] {m d : ℕ} {A : I → Test d}

theorem mean_fails (P : Law I) (x : Word I m) (S : Finset I) {s δ t : ℝ}
    (e : s = δ/8) (l : 0 < δ) (u : δ ≤ 1) (t0 : 0 < t)
    (heavy : 1/t ≤ mass P S)
    (few : ((panel x S).card:ℝ) < (1-δ)*m/t) :
    Real.exp (δ^2*m/(16*t)) ≤ (iid m P).avg (fun y => value s S (x,y)) := by
  let f := fun y : Word I m => score s ((panel x S).card:ℝ) ((panel y S).card:ℝ)
  apply le_trans _ (jensen (iid m P) f)
  rw [Real.exp_le_exp]
  unfold f score
  rw [Law.avg_add,Law.avg_const,Law.avg_mul,panel_avg]
  have a : -s-2*s^2 ≤ 0 := by subst s;nlinarith
  have b : 0 ≤ s-2*s^2 := by subst s;nlinarith
  have g := add_le_add (mul_le_mul_of_nonpos_left few.le a)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heavy (Nat.cast_nonneg m)) b)
  apply le_trans _ g
  rw [e]
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ δ^3 by positivity) (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]

/-- 无需限制支撑集大小，只需双样本上的迹增长界。 -/
theorem relative_sample (P : Law I) (H : Finset (Finset I)) {δ t : ℝ}
    (l : 0 < δ) (u : δ ≤ 1) (t0 : 0 < t)
    {B : ℝ} (growth : ∀ z : Pair I m, ((H.image (panel (pool z))).card:ℝ) ≤ B)
    (small : B < Real.exp (δ^2*m/(16*t))) :
    ∃ x : Word I m, ∀ S ∈ H, 1/t ≤ mass P S → (1-δ)*m/t ≤ (panel x S).card := by
  by_contra! h
  choose f v using h
  let s := δ/8
  let g := fun z : Pair I m => value s (f z.1) z
  have mid : Real.exp (δ^2*m/(16*t)) ≤ (both P m).avg g := by
    rw [both_avg]
    apply (Law.avg_const (iid m P) _).ge.trans
    exact Law.avg_le _ fun x => mean_fails P x (f x) rfl l u t0 (v x).2.1 (v x).2.2
  rw [symmetrize] at mid
  apply small.not_ge
  exact mid.trans (Law.avg_mono _ fun z =>
    (expected_pool (s := s) (by unfold s;positivity) (by unfold s;linarith)
      H f (fun x => (v x).1) z).trans (growth z))

end
end EpsNets3D.Transversals.Shallow
