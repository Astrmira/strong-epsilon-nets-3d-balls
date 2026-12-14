module

public import EpsNetsAnalysis.Transversals.FiniteLaw.Tilt

@[expose] public section

namespace EpsNets3D.Transversals.Prob
noncomputable section
open scoped Classical
open Finset


variable {A B U V Ω Ω' I J : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
    [Fintype I] [Fintype J]

variable [DecidableEq A] [DecidableEq B] [DecidableEq I] [DecidableEq J]

def tally (S : Finset A) (g : A → Ω → Prop) (x : A → Ω) :=
    (S.filter fun i => g i (x i)).card

theorem tally_eq (S : Finset A) (g : A → Ω → Prop) (x : A → Ω) :
    (tally S g x:ℝ)=∑ i ∈ S,if g i (x i) then (1:ℝ) else 0 := by simp [tally]

theorem frequency (P : A → Law Ω) (S : Finset A) (g : A → Ω → Prop)
    {p : ℝ} (h : ∀ i ∈ S,(P i).pr (g i)=p) :
    (product P).avg (fun x => (tally S g x:ℝ))=S.card*p ∧
    (product P).var (fun x => (tally S g x:ℝ))=S.card*(p*(1-p)) := by
  let f := fun i u => if g i u then (1:ℝ) else 0
  have l (i) (a : i ∈ S) : (P i).avg (f i)=p := h i a
  have q (i) (a : i ∈ S) :
      (product P).avg (fun x => f i (x i))=p := (at_one P i (f i)).trans (l i a)
  have t : (fun x => (tally S g x:ℝ))=(fun x => ∑ i ∈ S,f i (x i)) :=
    funext (tally_eq S g)
  rw [t,Law.avg_sum,Law.var_sum]
  constructor
  · rw [sum_congr rfl q,sum_const,nsmul_eq_mul]
  have e (i) (a : i ∈ S) :
      (∑ j ∈ S,(product P).cov (fun x => f i (x i)) (fun x => f j (x j)))=p*(1-p) := by
    rw [sum_eq_single_of_mem i a]
    · have u : (fun x : A → Ω => f i (x i)*f i (x i))=fun x => f i (x i) := by
        ext x;unfold f;split <;> norm_num
      rw [Law.cov,u,q i a]
      ring
    intro j _ b
    rw [Law.cov,at_two P b.symm (f i) (f j),at_one P i (f i),at_one P j (f j),sub_self]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul]

theorem concentration (P : A → Law Ω) (S : Finset A) (g : A → Ω → Prop)
    {p : ℝ} (h : ∀ i ∈ S,(P i).pr (g i)=p) {d : ℝ} (l : 0 < d)
    (v : 2*(S.card*p) ≤ d^2) :
    1/2 ≤ (product P).pr (fun x => |(tally S g x:ℝ)-S.card*p| < d) := by
  obtain ⟨c,u⟩ := frequency P S g h
  have w := (product P).deviation (fun x => (tally S g x:ℝ)) l
    (fun x => d ≤ |(tally S g x:ℝ)-S.card*p|) (by rw [c];exact fun _ a => a)
  rw [u,le_div_iff₀ (by positivity)] at w
  have b (x : ℝ) : (if d ≤ x then (1:ℝ) else 0)=1-(if x < d then 1 else 0) := by
    split_ifs <;> norm_num <;> linarith
  simp only [Law.pr,b,Law.avg_sub,Law.avg_const] at w
  unfold Law.pr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos l)
  nlinarith [mul_nonneg (show (0:ℝ) ≤ S.card by positivity) (sq_nonneg p)]

end
end EpsNets3D.Transversals.Prob
