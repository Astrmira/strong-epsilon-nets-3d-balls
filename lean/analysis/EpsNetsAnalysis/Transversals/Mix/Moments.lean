module

public import EpsNetsAnalysis.Transversals.Mix.Power

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Prob

variable {A B Ω Ψ I : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ψ]
  [DecidableEq A] [DecidableEq B] {m l k : ℕ} {ρ θ p ε δ γ T C : ℝ} {w : Mark → ℝ}

namespace Stage

open Filter

theorem block_length (m : ℕ) (b : 2 ≤ m) (a : 0 < ρ)
    (d : 0 < δ) (ε : ℝ) :
    ∃ l : ℕ,0 < l ∧ delay m ε ≤ l ∧ delay m ε*C ≤ δ*l ∧
      16*C ≤ δ*↑(m^l)*ρ := by
  have ev : ∀ᶠ l : ℕ in atTop, 0 < l ∧ delay m ε ≤ l ∧ delay m ε*C ≤ δ*l ∧
      16*C ≤ δ*↑(m^l)*ρ := by
    filter_upwards [eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (delay m ε)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (delay m ε*C/δ)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16*C/(δ*ρ)))]
        with l p q r t
    have u : l ≤ m^l := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left b _)
    have y := (div_le_iff₀ (mul_pos d a)).mp (t.trans (Nat.cast_le.mpr u))
    exact ⟨p,q,by linarith only [(div_le_iff₀ d).mp r],by linarith only [y]⟩
  exact ev.exists

theorem moments (b : 2 ≤ m) (a : 0 < ρ) (r : ρ ≤ 1) (e : 0 < ε)
    (v : I → Mark → ℝ) (c : 0 < C) (u : ∀ i j,v i j ≤ C)
    (w : ∀ i,Band m ρ ε (v i)) (d : 0 < δ) :
    ∃ (k : ℕ) (η : ℝ),0 < k ∧ 0 < η ∧
      available m k (bern ρ ⟨a.le,r⟩) δ (.moment η)
        (fun i => debit (v i) (5*δ)) := by
  let θ := min (δ/C) 1
  have p : 0 < θ := lt_min (div_pos d c) one_pos
  have h : 0 ≤ θ ∧ θ ≤ 1 := ⟨p.le,min_le_right ..⟩
  have f : θ*C ≤ δ := (le_div_iff₀ c).mp (min_le_left ..)
  obtain ⟨l,n,x,y,z⟩ := block_length m b a (C:=C) d ε
  obtain ⟨A,F,E,N,K,q,H,t⟩ := Kit.exists_kit (by omega : 0 < m) l
  obtain ⟨γ,g⟩ := tolerance_exists (Fintype.card A) a c d
  have step : available m l (bern ρ ⟨a.le,r⟩) δ (.energy (Kit.factor A l C θ γ))
      (fun i => debit (v i) (3*δ)) := by
    refine ⟨A,_,F,E,N,inferInstance,K.block h c ρ l,generated_block K H q h c ρ,
      K.charges h c a r (by rw [q];exact z) _,?_⟩
    exact fun i => K.guard h p c d a r e t (w i) (u i) x y f g
  obtain ⟨k,η,k0,η0,U⟩ := step.boost n d
    (by have := g.pos;unfold Kit.factor;positivity)
    (C:=C) (fun i j => (sub_le_self _ (by positivity)).trans (u i j))
  have eq : (fun i => debit (debit (debit (v i) (3*δ)) δ) δ) =
      (fun i => debit (v i) (5*δ)) := by
    ext i j
    unfold debit
    ring
  exact ⟨k,η,k0,η0,eq ▸ U⟩

/-- 不完整的尾块只跟随标号，不再向收益提出新的要求。 -/
theorem padding (b : 2 ≤ m) (l : ℕ) (η : ℝ) (u : 0 < η) (P : Law Bool) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A) (G : Stage A Unit),
      G.Generated m l ∧ G.Charge P 0 ∧ ∀ w,G.ExpBound η 0 w := by
  obtain ⟨A,F,E,N,K,q,H,_⟩ := Kit.exists_kit (by omega : 0 < m) l
  let G : Stage A Unit := ⟨Law.pureAt (),fun _ => K.plain,fun _ _ => 0,by intros;exact le_rfl⟩
  obtain ⟨R,w,t,_,g,_⟩ := H
  refine ⟨A,F,E,N,G,⟨q,fun _ => g,R,w,fun _ => t⟩,?_,?_⟩
  · intro z
    simp [G]
  intro v c s
  apply G.law.avg_mono
  intro z
  rw [Real.exp_le_one_iff,Nat.cast_zero,zero_mul,zero_sub]
  exact mul_nonpos_of_nonneg_of_nonpos u.le (neg_nonpos.mpr (G.nonneg ..))

end Stage

end
end EpsNets3D.Transversals.Switch
