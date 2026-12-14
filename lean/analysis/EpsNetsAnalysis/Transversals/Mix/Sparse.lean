module

public import EpsNetsAnalysis.Transversals.Mix.AllInputs
public import EpsNetsAnalysis.Transversals.Mix.Retention

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Prob

variable {A B Ω Ψ I : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ψ]
  [DecidableEq A] [DecidableEq B] {m l k : ℕ} {ρ θ p ε δ γ T C : ℝ} {w : Mark → ℝ}

open Filter Real

namespace Sparse

theorem sum_wage {P S : Finset A} (h : S ⊆ P) (u : 0 < P.card) (m : ℕ) (s ξ : ℝ) :
    reward (paintSet P S) (wage m s ξ) =
      P.card*log m*(tangent s ((S.card:ℝ)/P.card)-ξ) := by
  rw [wage_set h _ (by rfl)]
  simp only [wage,tangent]
  field_simp
  ring

theorem size_from_square {n q : ℝ} (p : 0 < ρ) (h : 8/ρ^2 ≤ n) (n0 : 0 < n)
    (e : (q-n*ρ)^2 ≤ 2*n) : 0 < q ∧ n*ρ/2 ≤ q ∧ q ≤ 2*n*ρ := by
  have a := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < ρ^2)).mp h) n0.le
  have t : |q-n*ρ| ≤ n*ρ/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [e,a]
  obtain ⟨l,k⟩ := abs_le.mp t
  exact ⟨by linarith [mul_pos n0 p],by linarith,by linarith [mul_pos n0 p]⟩

theorem choose_set (h : 0 ≤ ρ ∧ ρ ≤ 1) (d : 0 < δ) (n : 0 < l)
    (fee : (A → Bool) → ℝ) (pos : ∀ z,0 ≤ fee z)
    (cost : (product fun _ => bern ρ h).avg fee ≤ δ*l*Fintype.card A) :
    ∃ P : Finset A, (∀ S,fee (holds (paintSet P S)) ≤ 2*δ*l*Fintype.card A) ∧
      ((P.card:ℝ)-Fintype.card A*ρ)^2 ≤ 2*Fintype.card A := by
  obtain ⟨z,q,t⟩ := choose_retention h d n fee pos cost
  let P := univ.filter fun i => z i=true
  have eq : active z=P.card := by simp [active,obs,P]
  rw [eq] at t
  refine ⟨P,fun S => ?_,t⟩
  have u : holds (paintSet P S) = z := by
    rw [hold_set]
    ext i
    simp [P]
  rw [u];exact q

/-- 对任意预给的有限切线族，同时选择一张真实开关表和一个保留集。
平方偏差界给出固定基数、深度趋于无穷时的渐近密度。 -/
theorem switch_estimate [Fintype I] [Nonempty I] (s : I → ℝ) (lo : ∀ i,0 < s i)
    (hi : ∀ i,s i < 1) {ξ : ℝ} (x : 0 < ξ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ l : ℕ in atTop,
      ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A)
        (G : Chip A) (P : Finset A),
        Fintype.card A=m^l ∧ G.legal ∧ G.Bounded (l*m) ∧
        ((P.card:ℝ)-Fintype.card A*rho m)^2 ≤ 2*Fintype.card A ∧
        0 < P.card ∧ Fintype.card A*rho m/2 ≤ P.card ∧
        (P.card:ℝ) ≤ 2*Fintype.card A*rho m ∧
        ∀ i,∀ S ⊆ P,P.card*log (Fintype.card A)*
          (tangent (s i) ((S.card:ℝ)/P.card)-ξ) ≤ tableSum G P S := by
  have x0 : 0 < ξ/2 := by positivity
  filter_upwards [eventually_ge_atTop 2,ready_family s lo hi x0,
    rho_zero.eventually (gt_mem_nhds one_pos)] with m b r h
  have b0 : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have e : 0 < width m := by unfold width;positivity
  have g := log_pos b0
  have a : 0 < rho m := by unfold rho;positivity
  let δ := rho m*ξ*log m/36
  have d : 0 < δ := by unfold δ;positivity
  let v := fun i => wage m (s i) (ξ/2)
  obtain ⟨C,c⟩ := (Set.finite_range (fun t : I × Mark => v t.1 t.2)).bddAbove
  have upper : ∀ i j,v i j ≤ max C 1 := fun i j =>
    le_trans (c (Set.mem_range_self (f:=fun t : I × Mark => v t.1 t.2) (i,j))) (le_max_left ..)
  have ready (i : I) : Band m (rho m) (width m) (v i) := fun θ y z _ => r i θ y z
  have f := all_inputs b a h.le e v (lt_of_lt_of_le zero_lt_one (le_max_right ..)) upper ready d
  filter_upwards [eventually_gt_atTop 0,f,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8/(rho m)^2))] with l n u y
  obtain ⟨A,F,E,N,G,fee,j⟩ := u
  obtain ⟨P,cost,t⟩ := choose_set ⟨a.le,h.le⟩ d n fee j.positive j.cost
  have size : l ≤ Fintype.card A := by
    rw [j.card]
    exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left b _)
  obtain ⟨p,q,z⟩ := size_from_square a (y.trans (Nat.cast_le.mpr size)) (by positivity) t
  have p' : 0 < P.card := by exact_mod_cast p
  refine ⟨A,F,E,N,G,P,j.card,j.legal,j.bound,t,p',q,z,fun i S sub => ?_⟩
  have w := j.always i (paintSet P S)
  unfold v at w
  rw [sum_wage sub p',table_eq G sub] at w
  have lg : log (Fintype.card A) = l*log m := by rw [j.card,Nat.cast_pow,log_pow]
  rw [lg]
  have k := cost S
  unfold δ at w k
  linarith only [w,k,mul_le_mul_of_nonneg_right q (show 0 ≤ ξ*l*log m by positivity)]

end Sparse

end
end EpsNets3D.Transversals.Switch
