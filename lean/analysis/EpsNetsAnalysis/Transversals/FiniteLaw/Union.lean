module

public import EpsNetsAnalysis.Transversals.FiniteLaw.Exponential

@[expose] public section

namespace EpsNets3D.Transversals.Prob
noncomputable section
open scoped Classical
open Finset


variable {A B U V Ω Ω' I J : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
    [Fintype I] [Fintype J]

namespace Law

theorem simultaneous (P : Law Ω) (Z : I → Ω → ℝ)
    (t : ℝ) (h : ∀ i,P.avg (fun x => Real.exp (Z i x)) ≤ 1)
    (u : (Fintype.card I:ℝ) ≤ Real.exp t) : ∃ x,∀ i,Z i x ≤ t := by
  have b : P.avg (fun x => ∑ i,Real.exp (Z i x)) ≤ Real.exp t := by
    rw [P.avg_sum]
    exact (sum_le_sum (s:=univ) (fun i _ => h i)).trans (by simpa using u)
  obtain ⟨x,v⟩ := P.avg_exists b
  exact ⟨x,fun i => Real.exp_le_exp.mp ((single_le_sum (f:=fun i => Real.exp (Z i x))
    (fun j _ => (Real.exp_pos _).le) (mem_univ i)).trans v)⟩

theorem tests (P : Law Ω) [Nonempty A] [DecidableEq A] [Nonempty J]
    (Z : J → (A → I) → Ω → ℝ) {t : ℝ}
    (h : ∀ j i,P.avg (fun x => Real.exp (Z j i x)) ≤ 1)
    (b : (Fintype.card J:ℝ)*Fintype.card I ≤ Real.exp t) :
    ∃ x,∀ j i,Z j i x ≤ t*Fintype.card A := by
  have q : (Fintype.card (J × (A → I)):ℝ) ≤ Real.exp (t*Fintype.card A) := by
    rw [Fintype.card_prod,Fintype.card_fun,Nat.cast_mul,Nat.cast_pow,mul_comm t,
      Real.exp_nat_mul]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) b (Fintype.card A))
    rw [mul_pow]
    gcongr
    simpa using pow_le_pow_right₀
      (show (1:ℝ) ≤ Fintype.card J by exact_mod_cast Fintype.card_pos (α:=J))
      (show 1 ≤ Fintype.card A from Fintype.card_pos)
  obtain ⟨x,u⟩ := P.simultaneous (fun z : J × (A → I) => Z z.1 z.2) _
    (fun z => h z.1 z.2) q
  exact ⟨_,fun j i => u (j,i)⟩

end Law

end
end EpsNets3D.Transversals.Prob
