module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace EpsNets3D.Transversals.Prob
noncomputable section
open scoped Classical
open Finset

/-- 有限样本空间上的实权概率律。 -/
structure Law (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law

variable {Ω X I E : Type} [Fintype Ω] [Fintype X] [Fintype I] [Fintype E]

def avg (P : Law Ω) (f : Ω → ℝ) := ∑ x, P.mass x * f x
def pr (P : Law Ω) (u : Ω → Prop) := P.avg fun x => if u x then 1 else 0
def var (P : Law Ω) (f : Ω → ℝ) := P.avg fun x => (f x-P.avg f)^2
def cov (P : Law Ω) (f g : Ω → ℝ) := P.avg (fun x => f x*g x) - P.avg f * P.avg g

variable (P : Law Ω)

@[simp] theorem avg_const (c : ℝ) : P.avg (fun _ => c) = c := by
  unfold avg;rw [← sum_mul,P.total,one_mul]

theorem avg_add (f g : Ω → ℝ) :
    P.avg (fun x => f x + g x) = P.avg f + P.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (f g : Ω → ℝ) :
    P.avg (fun x => f x - g x) = P.avg f - P.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (c : ℝ) (f : Ω → ℝ) :
    P.avg (fun x => c * f x) = c * P.avg f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_right (f : Ω → ℝ) (c : ℝ) :
    P.avg (fun x => f x * c) = P.avg f * c := by
  simp only [avg,← mul_assoc,sum_mul]

theorem avg_le {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : P.avg f ≤ P.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h _) (P.nonneg x)

theorem avg_mono {f : Ω → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : P.avg f ≤ c :=
  (P.avg_le (g := fun _ => c) h).trans_eq (P.avg_const _)

theorem avg_abs {f : Ω → ℝ} {c : ℝ} (h : ∀ x, |f x| ≤ c) : |P.avg f| ≤ c := by
  rw [abs_le]
  exact ⟨(P.avg_const (-c)).symm.le.trans (P.avg_le fun x => (abs_le.mp (h x)).1),
    P.avg_mono fun x => (abs_le.mp (h x)).2⟩

theorem avg_sum {J : Type} (s : Finset J) (f : J → Ω → ℝ) :
    P.avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P.avg (f i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

/-- 条件分布的混合。 -/
def mix (Q : Ω → Law X) : Law X where
  mass y := P.avg fun x => (Q x).mass y
  nonneg y := sum_nonneg fun x _ => mul_nonneg (P.nonneg x) ((Q x).nonneg y)
  total := by
    unfold avg
    rw [sum_comm]
    simp only [← mul_sum,Law.total,mul_one]

theorem mix_avg (Q : Ω → Law X) (f : X → ℝ) :
    (P.mix Q).avg f = P.avg fun x => (Q x).avg f := by
  simp only [mix,avg,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem var_eq (f : Ω → ℝ) :
    P.var f = P.avg (fun x => f x ^ 2) - (P.avg f)^2 := by
  have eq : (fun x => (f x - P.avg f)^2) = fun x =>
      (f x)^2 - (2*P.avg f)*f x + (P.avg f)^2 := by funext;ring
  rw [var,eq,avg_add,avg_sub,avg_const,avg_mul]
  ring

theorem var_sum {J : Type} (s : Finset J) (f : J → Ω → ℝ) :
    P.var (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, ∑ j ∈ s, P.cov (f i) (f j) := by
  rw [P.var_eq]
  simp only [sq,sum_mul,mul_sum,avg_sum,cov,sum_sub_distrib]
  congr 1 <;> exact sum_comm

theorem deviation (f : Ω → ℝ) {t : ℝ} (p : 0 < t) (U : Ω → Prop)
    (h : ∀ x, U x → t ≤ |f x-P.avg f|) : P.pr U ≤ P.var f / t^2 := by
  rw [le_div_iff₀ (by positivity),pr,var,← P.avg_right]
  apply P.avg_le
  intro x
  by_cases a : U x
  · rw [ite_eq_left a,one_mul]
    simpa only [sq_abs] using pow_le_pow_left₀ p.le (h x a) 2
  rw [ite_eq_right a,zero_mul]
  exact sq_nonneg _

end Law

end
end EpsNets3D.Transversals.Prob
