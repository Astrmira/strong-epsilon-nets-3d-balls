module

public import EpsNetsAnalysis.Transversals.Profile.Upper

@[expose] public section

namespace EpsNets3D.Transversals.Profile
noncomputable section
open scoped Classical
open Finset


open Real Grid Shallow
variable {α ρ : Type} {R : ρ → α → Prop} {N d r : ℕ} {t x y z : ℝ}

open Filter Topology

theorem slack_zero : Tendsto slack atTop (𝓝 0) := by
  have a : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop Real.tendsto_log_atTop).add
    (a.comp Real.tendsto_log_atTop)
  change Tendsto (fun x : ℝ => slack x) atTop (𝓝 0)
  simpa only [slack,mul_div_assoc,add_div,Function.comp_apply,add_zero,mul_zero] using
    h.const_mul (1000:ℝ)

theorem relative : Tendsto error atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (2:ℝ))).div_atTop Real.tendsto_log_atTop
  change Tendsto (fun x : ℝ => error x) atTop (𝓝 1)
  simpa [error] using (slack_zero.const_add (1:ℝ)).mul (h.const_add (1:ℝ))

theorem uniform {δ : ℝ} (v : 0 < δ) : ∃ T : ℝ, 8 ≤ T ∧
    (∀ t : ℝ, T ≤ t → ∀ {α ρ : Type} {R : ρ → α → Prop} {d : ℕ},
      Lifted R d → 4 ≤ d → extremalStrongNetSize R (1/t) ≤ (↑(t*((1+δ)*lead d t)) : EReal)) ∧
    (∀ {α ρ : Type} [Infinite α] {R : ρ → α → Prop} {d N r : ℕ},
      Lifted R d → 4 ≤ d → 0 < N → 0 < r → T ≤ (N:ℝ)/r →
      (H R N r:ℝ) ≤ (1+δ)*(N*frac (gain d r ((N:ℝ)/r)))) := by
  obtain ⟨T,f⟩ := eventually_atTop.1 ((eventually_ge_atTop (8:ℝ)).and
    ((slack_zero.eventually (gt_mem_nhds v)).and
    (relative.eventually (gt_mem_nhds (lt_add_of_pos_right 1 v)))))
  refine ⟨T,(f T le_rfl).1,?_,?_⟩
  · intro t e α ρ R d h D
    obtain ⟨p,q,_⟩ := f t e
    apply (maximum h D p).trans (EReal.coe_le_coe_iff.mpr ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add le_rfl q.le)
      (mul_nonneg (zero_le_one.trans (dim D).1) (pos p).le)) (by linarith)
  intro α ρ i R d N r h D n u e
  obtain ⟨p,_,q⟩ := f _ e
  rw [mul_comm (1+δ),mul_assoc]
  exact (upper_profile h D n u p).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left q.le (frac_pos (gain_pos D p u)).le) (Nat.cast_nonneg _))

end
end EpsNets3D.Transversals.Profile
