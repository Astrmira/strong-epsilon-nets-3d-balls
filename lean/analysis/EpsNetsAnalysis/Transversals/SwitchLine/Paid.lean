module

public import EpsNetsAnalysis.Transversals.SwitchLine.Tilt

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

def Pay (c : A → Mark) (S : Finset A) (k : ℕ) := Clear c S ∧ k ≤ gain c S

omit [Fintype A] [DecidableEq A] in
theorem pay_piece (c : A → Mark) (g : 0 < p) (h : p ≤ 1) (S : Finset A)
    (_d : 0 < v) (a : (k:ℝ) ≤ S.card*θ-v) (b : S.card*θ+v ≤ (l:ℝ)) :
    p^l * ((∏ i ∈ S,compensate p (c i)) *
        (if |(gain c S:ℝ)-S.card*θ| < v then 1 else 0)) ≤
      if Pay c S k then 1 else 0 := by
  rw [compensation]
  by_cases f : Clear c S
  · rw [ite_eq_left f]
    split
    next u =>
      have m := abs_lt.mp u
      have k1 : k ≤ gain c S := by exact_mod_cast (show (k:ℝ) ≤ gain c S by linarith)
      have k2 : gain c S ≤ l := by exact_mod_cast (show (gain c S:ℝ) ≤ l by linarith)
      rw [mul_one,ite_eq_left (show Pay c S k from ⟨f,k1⟩),inv_pow,←div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr (pow_le_pow_of_le_one g.le h k2)
    rw [mul_zero,mul_zero];split <;> norm_num
  rw [ite_eq_right f,zero_mul,mul_zero];split <;> norm_num

theorem Draw.paid (r : X.uniform θ p) (g : 0 < p) (h : p ≤ 1) (S : Finset A)
    (d : 0 < v) (u : 2*(S.card*θ) ≤ v^2)
    (a : (k:ℝ) ≤ S.card*θ-v) (b : S.card*θ+v ≤ (l:ℝ)) :
    p^l * (1/2) ≤ X.joint.pr (fun x => Pay (X.inks x) S k) := by
  obtain ⟨Q,y,_,m⟩ := weight_part X.dist S (fun i z => compensate p (X.color i z))
    (fun _ _ => compensate_pos g _) (compensate_avg g r)
  have z := concentration Q S (fun i w => X.color i w=green)
    (fun i e => by rw [y i e];exact tilted_green g r i) d u
  refine (mul_le_mul_of_nonneg_left z (pow_nonneg g.le l)).trans ?_
  rw [pr_avg,m,←Law.avg_mul,pr_avg]
  apply Law.avg_le
  intro x
  have n : tally S (fun i w => X.color i w=green) x = gain (X.inks x) S := by
    unfold tally gain
    have r (f : A → Prop) (d e : DecidablePred f) :
        (@Finset.filter A f d S).card=(@Finset.filter A f e S).card := by
      rw [Subsingleton.elim d e]
    exact r (fun i => X.color i (x i)=green) (fun i => Classical.propDecidable _) (fun i => instDecidableEqMark _ _)
  simp only [n]
  exact pay_piece (X.inks x) g h S d a b

end
end EpsNets3D.Transversals.Switch
