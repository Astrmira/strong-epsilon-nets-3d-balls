module

public import EpsNetsAnalysis.Transversals.Probability.Product

@[expose] public section

namespace EpsNets3D.Transversals.Prob
noncomputable section
open scoped Classical
open Finset


variable {A B U V Ω Ω' I J : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
    [Fintype I] [Fintype J]

namespace Law

def pureAt (x : Ω) : Law Ω where
  mass u := if u=x then 1 else 0
  nonneg := by intro u;split <;> norm_num
  total := by simp

@[simp] theorem pure_avg (x : Ω) (f : Ω → ℝ) : (pureAt x).avg f=f x := by
  simp [avg,pureAt]

def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  mass _ := (Fintype.card Ω:ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

variable (P : Law Ω) (Q : Law Ω')

def both (P : Law Ω) (Q : Law Ω') : Law (Ω × Ω') where
  mass z := P.mass z.1 * Q.mass z.2
  nonneg _ := mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by rw [Fintype.sum_prod_type];simp only [←mul_sum,total,mul_one]

theorem both_avg (f : Ω × Ω' → ℝ) :
    (P.both Q).avg f = P.avg fun i => Q.avg fun j => f (i,j) := by
  simp only [avg,both,Fintype.sum_prod_type,mul_assoc,mul_sum]

theorem avg_swap (f : Ω → Ω' → ℝ) :
    (P.avg fun i => Q.avg (f i)) = Q.avg fun j => P.avg fun i => f i j := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_fst (f : Ω → ℝ) : (P.both Q).avg (fun x => f x.1)=P.avg f := by
  rw [both_avg];simp

theorem avg_snd (f : Ω' → ℝ) : (P.both Q).avg (fun x => f x.2)=Q.avg f := by
  rw [both_avg];simp

theorem pr_def (e : Ω → Prop) : P.pr e = ∑ x,if e x then P.mass x else 0 := by
  simp [pr,avg,mul_ite]

theorem pr_pos (e : Ω → Prop) : 0 ≤ P.pr e := by
  rw [pr_def]
  exact sum_nonneg fun i _ => by split;exact P.nonneg _;exact le_rfl

theorem pr_le (e : Ω → Prop) : P.pr e ≤ 1 := P.avg_mono (by intro;split <;> simp)

theorem pr_mono {e f : Ω → Prop} (h : ∀ i,e i → f i) : P.pr e ≤ P.pr f := by
  apply P.avg_le
  intro i
  by_cases b : e i
  · simp [b,h i b]
  simp [b];split <;> norm_num

theorem avg_exists {f : Ω → ℝ} {r : ℝ} (h : P.avg f ≤ r) : ∃ i,f i ≤ r := by
  by_contra! g
  have u : ∃ i,0 < P.mass i := by
    by_contra! q
    have a := sum_nonpos (s:=univ) fun i _ => q i
    rw [P.total] at a;norm_num at a
  obtain ⟨i,o⟩ := u
  have t : P.avg (fun _ => r) < P.avg f := sum_lt_sum
    (fun j _ => mul_le_mul_of_nonneg_left (g j).le (P.nonneg j))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (g i) o⟩
  rw [avg_const] at t
  exact t.not_ge h

end Law

end
end EpsNets3D.Transversals.Prob
