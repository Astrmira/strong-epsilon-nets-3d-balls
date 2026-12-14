module

public import EpsNetsAnalysis.Transversals.SwitchLine.Sparse

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Real Filter Topology

theorem large_log : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem large_pow_log (k : ℕ) : Tendsto (fun m : ℕ => log (m:ℝ)^k/(m:ℝ)) atTop (𝓝 0) :=
  (isLittleO_pow_log_id_atTop (n:=k)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

/-- 常数项及两倍双对数可由任意正比例的对数吸收。 -/
theorem overhead (c : ℝ) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, c + 2*log (log m) ≤ δ * log m := by
  have t : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h := ((tendsto_const_nhds (x:=c)).div_atTop large_log).add
    ((t.comp large_log).const_mul (2:ℝ))
  rw [mul_zero,add_zero] at h
  filter_upwards [large_log.eventually (eventually_gt_atTop 0),
    h.eventually (gt_mem_nhds d)] with m r e
  apply (div_le_iff₀ r).mp
  simpa only [Function.comp_apply,add_div,mul_div_assoc] using e.le

namespace Dense

def radix (k : ℕ) := k*⌈log (k:ℝ)^2⌉₊

theorem overhead_radix {ζ : ℝ} (u : 0 < ζ) :
    ∀ᶠ k : ℕ in atTop, log (radix k) ≤ (1+ζ)*log k := by
  filter_upwards [eventually_gt_atTop 1, large_log.eventually (eventually_ge_atTop 1),
    overhead (log 2) u] with k a b c
  have g : (0:ℝ) < k := by positivity
  have j : 0 < log k := by linarith
  have h := Nat.le_ceil (log (k:ℝ)^2)
  have t := Nat.ceil_lt_add_one (sq_nonneg (log (k:ℝ)))
  have d : 0 < (⌈log (k:ℝ)^2⌉₊:ℝ) := lt_of_lt_of_le (by positivity) h
  rw [radix,Nat.cast_mul,log_mul g.ne' d.ne']
  have p := log_le_log d (show (⌈log (k:ℝ)^2⌉₊:ℝ) ≤ 2*log (k:ℝ)^2 by nlinarith)
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at p
  linarith

theorem reg_eventually {ξ δ : ℝ} (d : 0 < δ) (b : δ ≤ 1/10) (s : 20*δ ≤ ξ) :
    ∀ᶠ k : ℕ in atTop, Reg (radix k) k δ ξ := by
  have v : 0 < ξ := by linarith
  have z : Tendsto (fun k : ℕ => beta k) atTop (𝓝 0) := by
    simpa [beta] using large_pow_log 1
  filter_upwards [eventually_gt_atTop 1,z.eventually (gt_mem_nhds (by positivity : 0 < δ/8)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/(δ^2*ξ))),
    large_log.eventually (eventually_ge_atTop 1),
    large_log.eventually (eventually_ge_atTop (4/δ)),
    large_log.eventually (eventually_ge_atTop (log (8/(δ*ξ))/(δ/2)))] with k a c t i j l
  refine ⟨by exact_mod_cast a,d,b,s,c.le,?_,?_,?_⟩
  · linarith only [(div_le_iff₀ (by positivity : 0 < δ^2*ξ)).mp t]
  · have u := Nat.le_ceil (log (k:ℝ)^2)
    have w := j.trans (le_trans (show log k ≤ log (k:ℝ)^2 by nlinarith) u)
    rw [radix,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ d).mp w) (Nat.cast_nonneg k)]
  linarith only [(div_le_iff₀ (by positivity : 0 < δ/2)).mp l]

theorem ready_eventually {ξ : ℝ} (x : 0 < ξ) :
    ∀ᶠ k : ℕ in atTop, 2 ≤ radix k ∧
      ∀ θ : ℝ,1/2 ≤ θ → θ ≤ 1 → Ready (radix k) θ (width (radix k)) (wage k ξ) := by
  let δ := min (ξ/20) (1/10)
  have d : 0 < δ := by unfold δ;positivity
  have s : 20*δ ≤ ξ := by linarith only [show δ ≤ ξ/20 from min_le_left ..]
  filter_upwards [reg_eventually d (min_le_right ..) s] with k r
  exact ⟨r.base,fun _ l h => r.ready l h⟩

end Dense

namespace Sparse

theorem rho_zero : Tendsto rho atTop (𝓝 0) := large_pow_log 3

theorem reg_eventually {s δ ξ : ℝ} (l : 0 < s) (h : s < 1)
    (d : 0 < δ) (b : δ ≤ 1/10) (x : 0 < ξ) (e : 8*δ*cap s ≤ ξ) :
    ∀ᶠ m : ℕ in atTop, Reg m s δ ξ := by
  filter_upwards [eventually_gt_atTop 1, rho_zero.eventually (gt_mem_nhds
      (by norm_num : (0:ℝ)<1/2)),large_log.eventually (eventually_ge_atTop 1),
    large_log.eventually (eventually_ge_atTop (2/(δ^2*ξ))),
    large_log.eventually (eventually_ge_atTop (cap s/(δ/2))),
    overhead (log (16/(δ*ξ))) d,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*cap s/ξ))]
      with m a r i t j z q
  refine ⟨l,h,d,b,x,e,by exact_mod_cast a,by linarith,?_,?_,z,?_⟩
  · linarith only [(div_le_iff₀ (by positivity : 0 < δ^2*ξ)).mp t]
  · rw [mul_comm (δ/2)]
    apply (div_le_iff₀ (by positivity : 0 < δ/2)).mp
    exact j.trans (by nlinarith)
  have u := (div_le_iff₀ x).mp q
  calc
    _ ≤ ξ*m := by linarith
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ i)

theorem ready_eventually {s ξ : ℝ} (l : 0 < s) (h : s < 1) (x : 0 < ξ) :
    ∀ᶠ m : ℕ in atTop, ∀ θ : ℝ, rho m/2 ≤ θ → θ ≤ 2*rho m →
      Ready m θ (width m) (wage m s ξ) := by
  have c := cap_pos l h
  let δ := min (ξ/(8*cap s)) (1/10)
  have d : 0 < δ := by unfold δ;positivity
  have r : 8*δ*cap s ≤ ξ := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 8*cap s)).mp
      (show δ ≤ ξ/(8*cap s) from min_le_left ..)]
  filter_upwards [reg_eventually l h d (min_le_right ..) x r] with m g
  exact fun _ u v => g.ready u v

theorem ready_family {I : Type} [Finite I] (s : I → ℝ) (l : ∀ i,0 < s i)
    (h : ∀ i,s i < 1) {ξ : ℝ} (x : 0 < ξ) :
    ∀ᶠ m : ℕ in atTop, ∀ i θ, rho m/2 ≤ θ → θ ≤ 2*rho m →
      Ready m θ (width m) (wage m (s i) ξ) :=
  eventually_all.mpr fun i => ready_eventually (l i) (h i) x

end Sparse

end
end EpsNets3D.Transversals.Switch
