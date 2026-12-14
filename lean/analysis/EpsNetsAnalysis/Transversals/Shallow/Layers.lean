module

public import EpsNetsAnalysis.Transversals.Shallow.Repair
public import EpsNetsAnalysis.Transversals.Shallow.Classes

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Real
variable {t : ℝ} {d : ℕ}

variable {A : Fin (batch d t) → Test d} {H : Finset (Finset (Fin (batch d t)))}

theorem layer_cost (D : 4 ≤ d) (T : 1 ≤ t) (j : ℕ)
    (h : ∀ S ∈ H, Strict A S ∧ grade d t S = j) :
    ∑ S ∈ H, exp (-(cut d t/beta d t) * S.card) ≤ envelope d t * (rate d t)^j := by
  have b := beta_pos d T
  have c := cut_pos D T
  have e (S) (m : S ∈ H) : exp (-(cut d t/beta d t) * S.card) ≤ exp (-cut d t)^j := by
    rw [←exp_nat_mul,exp_le_exp]
    have p := (grade_mem d T S).1
    rw [(h S m).2] at p
    apply (mul_le_mul_of_nonpos_left p (by exact neg_nonpos.mpr (div_pos c b).le :
      -(cut d t/beta d t) ≤ 0)).trans
    exact le_of_eq (by field_simp)
  apply (sum_le_sum e).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (class_limit D T j h) (by positivity : 0 ≤ exp (-cut d t)^j)).trans
  rw [rate,mul_pow,←pow_mul,←pow_mul,mul_comm j d,mul_assoc]

theorem repair_cost (D : 4 ≤ d) (T : 1 ≤ t)
    (h : ∀ S ∈ H, Strict A S ∧ beta d t ≤ (S.card:ℝ)) :
    ∑ S ∈ H, exp (-(cut d t/beta d t) * S.card) ≤ t := by
  let g := @grade d t (Fin (batch d t))
  have q : ∀ j ∈ H.image g, 1 ≤ j := by
    intro j e
    obtain ⟨S,m,rfl⟩ := mem_image.mp e
    exact grade_one T _ (h S m).2
  rw [←sum_fiberwise_of_maps_to (show ∀ S ∈ H, g S ∈ H.image g from
      fun S m => mem_image_of_mem _ m)]
  have p := ell_pos T
  have a : 0 < t := by linarith
  have nonneg : 0 ≤ envelope d t := by unfold envelope;positivity
  apply le_trans _ (cost_limit D T)
  have geom := geometric (rate_low d t).le (rate_high D T) _ 1 q
  rw [pow_one] at geom
  apply le_trans _ (mul_le_mul_of_nonneg_left geom nonneg)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  apply layer_cost D T j (A := A)
  intro S u
  obtain ⟨m,e⟩ := mem_filter.mp u
  exact ⟨(h _ m).1,e⟩

theorem small_net (D : 4 ≤ d) (T : 1 ≤ t)
    (h : ∀ S ∈ H, Strict A S ∧ beta d t ≤ (S.card:ℝ)) :
    ∃ V, (∀ S ∈ H, (S ∩ V).Nonempty) ∧
      (V.card:ℝ) ≤ t * cut d t / (1-delta t) + t := by
  have b := beta_pos d T
  have p := cut_pos D T
  have ok (S) (m : S ∈ H) : S.Nonempty := card_pos.mp (by exact_mod_cast b.trans_le (h S m).2)
  obtain ⟨V,v,c⟩ := repair H ok (div_pos p b).le
  refine ⟨V,v,c.trans (add_le_add ?_ (repair_cost D T h))⟩
  rw [Fintype.card_fin]
  have u : 0 < 1-delta t := by linarith [(delta_bounds T).2]
  have q : 0 < t := by linarith
  have r : (0:ℝ) < batch d t := by exact_mod_cast (Nat.zero_le d).trans_lt (batch_big d T)
  unfold beta
  apply le_of_eq
  field_simp

end
end EpsNets3D.Transversals.Shallow
