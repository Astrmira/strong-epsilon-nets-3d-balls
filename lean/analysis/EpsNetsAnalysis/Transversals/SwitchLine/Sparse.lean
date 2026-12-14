module

public import EpsNetsAnalysis.Transversals.SwitchLine.Dense

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Real

namespace Sparse

def rho (m : ℕ) := log m ^ 3 / m

def slope (s : ℝ) := (log s⁻¹)⁻¹
def cap (s : ℝ) := slope s + slope s ^ 2
def debt (s : ℝ) := s * slope s ^ 2
def tangent (s p : ℝ) := p*cap s-debt s
def speed (s p : ℝ) := cap s - debt s / p

def wage (m : ℕ) (s ξ : ℝ) (c : Mark) : ℝ :=
  match c with
  | green => log m * (cap s - debt s - ξ)
  | red => log m * (-debt s - ξ)
  | blank => 0

theorem mean (m : ℕ) (θ s ξ p : ℝ) :
    rewardMean θ p (wage m s ξ) = θ * log m * (tangent s p - ξ) := by
  simp only [rewardMean,wage,tangent]
  ring

variable {m : ℕ} {s ξ p θ δ : ℝ}

theorem slope_pos (l : 0 < s) (h : s < 1) : 0 < slope s :=
  inv_pos.mpr (log_pos (one_lt_inv₀ l |>.mpr h))

theorem cap_pos (l : 0 < s) (h : s < 1) : 0 < cap s :=
  add_pos (slope_pos l h) (pow_pos (slope_pos l h) _)

theorem speed_eq (s : ℝ) (n : 0 < p) : p*speed s p=tangent s p := by
  rw [speed,mul_sub,mul_div_cancel₀ _ n.ne',tangent]

/-- 切线可直接给出所需速率。通过对数支撑直线消去截断速度的分支，
包括全部保留标号均为绿色的 p=1。 -/
theorem log_cost (l : 0 < s) (h : s < 1) (n : 0 < p) (a : 0 ≤ speed s p) :
    speed s p*(-log p) ≤ 1 := by
  have e : 0 < log s⁻¹ := log_pos ((one_lt_inv₀ l).mpr h)
  have u := log_le_sub_one_of_pos (div_pos l n)
  rw [log_div l.ne' n.ne'] at u
  have z : -log p ≤ log s⁻¹+(s/p-1) := by rw [log_inv];linarith
  apply (mul_le_mul_of_nonneg_left z a).trans
  have eq : speed s p = (log s⁻¹-(s/p-1))/(log s⁻¹)^2 := by
    unfold speed cap debt slope
    field_simp
    ring
  rw [eq,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (s/p-1)]

structure Reg (m : ℕ) (s δ ξ : ℝ) : Prop where
  start : 0 < s
  stop : s < 1
  pos : 0 < δ
  small : δ ≤ 1/10
  err : 0 < ξ
  slack : 8*δ*cap s ≤ ξ
  base : 1 < (m:ℝ)
  prob : 2*rho m ≤ 1
  tall : 2 ≤ δ^2*(ξ*log m)
  room : cap s ≤ δ/2*(log m)^2
  mass : log (16/(δ*ξ)) + 2*log (log m) ≤ δ*log m
  narrow : 2*cap s ≤ ξ*(m:ℝ)*(log m)^3

theorem Reg.rate (r : Reg m s δ ξ) (v : p ≤ 1) (a : ξ < tangent s p) :
    0 < p ∧ ξ ≤ speed s p ∧ speed s p ≤ cap s := by
  have c := cap_pos r.start r.stop
  have f := r.err
  have b : 0 ≤ debt s := mul_nonneg r.start.le (sq_nonneg _)
  have n : 0 < p := pos_of_mul_pos_left (by unfold tangent at a;linarith : 0 < p*cap s) c.le
  rw [←speed_eq s n] at a
  have e := pos_of_mul_pos_right (f.trans a) n.le
  exact ⟨n,a.le.trans (mul_le_of_le_one_left e.le v),sub_le_self _ (div_nonneg b n.le)⟩

theorem Reg.ready (r : Reg m s δ ξ) (l : rho m/2 ≤ θ) (h : θ ≤ 2*rho m) :
    Ready m θ (width m) (wage m s ξ) := by
  have b := r.base
  have a : 1 < m := by exact_mod_cast b
  have m0 : (0:ℝ) < m := by positivity
  have c := cap_pos r.start r.stop
  have d := r.pos
  have f := r.err
  have k := log_pos b
  have g : 0 < θ := lt_of_lt_of_le (by unfold rho;positivity) l
  apply ready_of a.le
  intro p _ v u
  rw [mean] at u ⊢
  have y : ξ < tangent s p := sub_pos.mp (pos_of_mul_pos_right u (by positivity))
  obtain ⟨n,lo,hi⟩ := r.rate v y
  have pc : ξ ≤ p*cap s := by
    unfold tangent at y
    linarith only [y,show 0 ≤ debt s from mul_nonneg r.start.le (sq_nonneg _)]
  have sp := f.trans_le lo
  have q := log_cost r.start r.stop n sp.le
  unfold rho at l h
  constructor
  · rw [width,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ c
    have t1 := (div_le_iff₀ m0).mp (show log m ^ 3 / m ≤ 2*θ by linarith only [l])
    linarith only [r.narrow,mul_le_mul_of_nonneg_left t1 (show 0 ≤ ξ*m by positivity),
      mul_le_mul_of_nonneg_right pc (show 0 ≤ θ*(m:ℝ)^2 by positivity)]
  let T := speed s p*log m
  have tp : 0 < T := mul_pos sp k
  have size : ξ*log m ≤ T := mul_le_mul_of_nonneg_right lo k.le
  have fit : T ≤ δ*m*θ := by
    have t1 := (div_le_iff₀ m0).mp (show log m ^ 3 / m ≤ 2*θ by linarith only [l])
    unfold T
    linarith only [mul_le_mul_of_nonneg_right (hi.trans r.room) k.le,
      mul_le_mul_of_nonneg_left t1 d.le]
  have mass : log (8*θ/(δ*T)) ≤ (1-δ)*T*log p := by
    have k1 := (le_div_iff₀ m0).mp (show θ/2 ≤ log m ^ 3 / m by linarith only [h])
    calc
      _ ≤ log ((16/(δ*ξ))*(log m)^2/m) := by
        apply log_le_log (by positivity)
        rw [div_le_div_iff₀ (by positivity) m0]
        have eq : 16/(δ*ξ)*log m^2*(δ*(ξ*log m))=16*log m^3 := by field_simp
        exact le_trans (by linarith only [eq,k1] : 8*θ*m ≤
          16/(δ*ξ)*log m^2*(δ*(ξ*log m))) (by gcongr)
      _ = log (16/(δ*ξ)) + 2*log (log m)-log m := by
        rw [log_div (by positivity) m0.ne',log_mul (by positivity) (by positivity),log_pow]
        norm_num
      _ ≤ -(1-δ)*log m := by linarith only [r.mass]
      _ ≤ _ := by
        unfold T
        linarith only [mul_le_mul_of_nonneg_right q (show 0 ≤ (1-δ)*log m from
          mul_nonneg (by linarith [r.small]) k.le)]
  obtain ⟨W,e⟩ := Window.select d r.small g (h.trans r.prob) n v tp
    (r.tall.trans (mul_le_mul_of_nonneg_left size (sq_nonneg _))) fit mass
  refine ⟨W,?_⟩
  rw [←speed_eq s n]
  apply (le_trans _ (mul_le_mul_of_nonneg_left e (show 0 ≤ θ*p by positivity)))
  unfold T
  have ls : p*speed s p ≤ cap s := (mul_le_of_le_one_left sp.le v).trans hi
  linarith only [mul_le_mul_of_nonneg_left r.slack (show 0 ≤ θ*log m by positivity),
    mul_le_mul_of_nonneg_left ls (show 0 ≤ δ*θ*log m by positivity)]

end Sparse

end
end EpsNets3D.Transversals.Switch
