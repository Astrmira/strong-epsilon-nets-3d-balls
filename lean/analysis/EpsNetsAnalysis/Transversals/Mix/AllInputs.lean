module

public import EpsNetsAnalysis.Transversals.Mix.Moments

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Prob

variable {A B Ω Ψ I : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ψ]
  [DecidableEq A] [DecidableEq B] {m l k : ℕ} {ρ θ p ε δ γ T C : ℝ} {w : Mark → ℝ}

open Filter Real

/-- 联合界中每个位置的测试总数只按深度线性增长。 -/
theorem tests_eventually (m k : ℕ) (t : 0 < T) (d : 0 < δ) :
    ∀ᶠ l : ℕ in atTop, (k:ℝ)*↑(3*(l*m+1):ℕ) ≤ exp (T*(δ*l)) := by
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (12*k*(m+1:ℝ)/(T*δ)^2))] with l g h
  let x := T*(δ*l)/2
  have n : 0 ≤ x := by unfold x;positivity
  have u : x ≤ exp x := by linarith only [Real.add_one_le_exp x]
  rw [show T*(δ*l)=x+x by unfold x;ring,exp_add]
  apply le_trans _ (mul_self_le_mul_self n u)
  have a := (div_le_iff₀ (by positivity : 0 < (T*δ)^2)).mp h
  push_cast
  unfold x
  have b : (1:ℝ) ≤ l := by exact_mod_cast g
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg l),
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) k)]

/-- 同一个表和只依赖保留位的附加项对所有报酬和标记同时成立。 -/
structure Certified (G : Chip A) (m l : ℕ) (P : Law Bool) (δ : ℝ)
    (v : I → Mark → ℝ) (fee : (A → Bool) → ℝ) : Prop where
  card : Fintype.card A=m^l
  legal : G.legal
  bound : G.Bounded (l*m)
  positive : ∀ z,0 ≤ fee z
  cost : (product fun _ : A => P).avg fee ≤ δ*l*Fintype.card A
  always : ∀ i c,(l:ℝ)*reward c (v i) ≤ totalGood G c + fee (holds c) +
    7*δ*l*Fintype.card A

omit [DecidableEq A] in
theorem reward_max (c : A → Mark) (h : ∀ j,w j ≤ C) :
    reward c w ≤ Fintype.card A*C := by
  simpa [reward] using sum_le_sum (s:=univ) (fun i _ => h (c i))

omit [DecidableEq A] in
theorem round_loss {r u : ℕ} (h : u+r=l)
    (w0 : ∀ j,w j ≤ C) (a : 0 < δ) (e : (r:ℝ)*C ≤ δ*l) (c : A → Mark) :
    (l:ℝ)*reward c w ≤ u*reward c (debit w (5*δ)) + 6*δ*l*Fintype.card A := by
  have eq : reward c (debit w (5*δ))=reward c w-Fintype.card A*(5*δ) := by
    simp [reward,debit,sum_sub_distrib]
  rw [eq]
  subst l
  push_cast at e ⊢
  linarith only [mul_le_mul_of_nonneg_left (reward_max c w0) (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) (Fintype.card A)),
    show 0 ≤ δ*r*Fintype.card A by positivity]

set_option maxHeartbeats 750000 in
theorem all_inputs [Fintype I] [Nonempty I] (b : 2 ≤ m) (a : 0 < ρ)
    (r : ρ ≤ 1) (e : 0 < ε) (v : I → Mark → ℝ) (c : 0 < C)
    (u : ∀ i j,v i j ≤ C) (w : ∀ i,Band m ρ ε (v i)) (d : 0 < δ) :
    ∀ᶠ l : ℕ in atTop, ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A)
      (G : Chip A) (fee : (A → Bool) → ℝ),
        Certified G m l (bern ρ ⟨a.le,r⟩) δ v fee := by
  obtain ⟨k,η,k0,η0,U⟩ := Stage.moments b a r e v c u w d
  filter_upwards [eventually_ge_atTop k,tests_eventually m (Fintype.card I) η0 d,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (k*C/δ))] with l g s y
  let P := bern ρ ⟨a.le,r⟩
  have n : 0 < l/k := Nat.div_pos g k0
  obtain ⟨A,Ω,f,i,o,z,G,j,q,p⟩ := U.multiple _ n
  obtain ⟨B,h,dB,bB,F,H,J,V⟩ := Stage.padding b (l%k) η η0 P
  have eq : k*(l/k)+l%k=l := Nat.div_add_mod l k
  have num := j.join H
  rw [eq] at num
  have ex (i : I) : (G.join F).ExpBound η (k*(l/k)) (debit (v i) (5*δ)) :=
    Stage.ExpBound.join (G:=G) (F:=F) (t:=k*(l/k)) (r:=0)
      (w:=debit (v i) (5*δ)) (p i) (V _)
  obtain ⟨x,hit⟩ := (G.join F).forall_marks
    (fun i => debit (v i) (5*δ)) (ε:=δ*l) ex η0 num.2.1 s
  obtain ⟨card,lim,R,H0,t⟩ := num
  refine ⟨A × B,inferInstance,inferInstance,inferInstance,(G.join F).chip x,(G.join F).toll x,
    ⟨card,⟨R,H0,t x⟩,lim x,(G.join F).positive x,?_,?_⟩⟩
  · have ch := Stage.Charge.join (G:=G) (F:=F) q J x
    rw [add_zero] at ch
    exact ch.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_div_le l k)) d.le)
      (Nat.cast_nonneg _))
  intro i c'
  have rem : (↑(l%k):ℝ)*C ≤ δ*l := by
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt l k0).le) c.le).trans
    linarith only [(div_le_iff₀ d).mp y]
  linarith only [round_loss eq (u i) d rem c',hit i c']

end
end EpsNets3D.Transversals.Switch
