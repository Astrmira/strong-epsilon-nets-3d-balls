module

public import EpsNetsAnalysis.Transversals.Mix.Wired

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Prob

variable {A B Ω Ψ I : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ψ]
  [DecidableEq A] [DecidableEq B] {m l k : ℕ} {ρ θ p ε δ γ T C : ℝ} {w : Mark → ℝ}

namespace Stage

/-- 同一个直积递推分两次使用。第一次控制能量损失，第二次控制指数矩。 -/
inductive Test where
  | energy (D : ℝ)
  | moment (η : ℝ)

def passes (G : Stage A Ω) (t : Test) (l : ℕ) (w : Mark → ℝ) :=
  match t with
  | .energy D => G.Guard D l w
  | .moment η => G.ExpBound η l w

variable {t : Test} {P : Law Bool} {v : I → Mark → ℝ}

theorem passes_join {G : Stage A Ω} {F : Stage B Ψ}
    (g : G.passes t l w) (f : F.passes t k w) : (G.join F).passes t (l+k) w := by
  cases t with
  | energy _ => exact Guard.join g f
  | moment _ => exact ExpBound.join g f

def available (m l : ℕ) (P : Law Bool) (δ : ℝ) (t : Test) (v : I → Mark → ℝ) :=
  ∃ (A Ω : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A)
    (_ : Fintype Ω) (G : Stage A Ω), G.Generated m l ∧ G.Charge P (δ*l) ∧
      ∀ i,G.passes t l (v i)

theorem available.add (g : available m l P δ t v) (f : available m k P δ t v) :
    available m (l+k) P δ t v := by
  obtain ⟨A,Ω,_,_,_,_,G,a,b,c⟩ := g
  obtain ⟨B,Ψ,_,_,_,_,F,d,e,u⟩ := f
  refine ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,G.join F,a.join d,
    ?_,fun i => passes_join (c i) (u i)⟩
  rw [Nat.cast_add,mul_add]
  exact b.join e

theorem available.multiple (g : available m l P δ t v) (q : ℕ) (n : 0 < q) :
    available m (l*q) P δ t v := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [Nat.mul_succ]
    rcases Nat.eq_zero_or_pos q with rfl|h
    · simpa using g
    exact (ih h).add g

variable {D : ℝ}

theorem available.boost (g : available m l P δ (.energy D) v)
    (n : 0 < l) (d : 0 < δ) (z : 0 ≤ D) (bound : ∀ i j,v i j ≤ C) :
    ∃ (k : ℕ) (η : ℝ),0 < k ∧ 0 < η ∧
      available m k P δ (.moment η) (fun i => debit (debit (v i) δ) δ) := by
  obtain ⟨q,u⟩ := exists_nat_gt (D/δ)
  have h : 0 < q := by
    exact_mod_cast lt_of_le_of_lt (by positivity : 0 ≤ D/δ) u
  have p := Nat.mul_pos n h
  obtain ⟨A,Ω,f,e,r,y,G,a,b,c⟩ := g.multiple q h
  have s : D ≤ (↑(l*q):ℝ)*δ :=
    ((div_lt_iff₀ d).mp u).le.trans (mul_le_mul_of_nonneg_right (by
      exact_mod_cast Nat.le_mul_of_pos_left q n) d.le)
  obtain ⟨η,i,o⟩ := G.exponential _ p d C
  refine ⟨l*q,η,p,i,A,Ω,f,e,r,y,G,a,b,fun j => ?_⟩
  exact o _ (fun x => (sub_le_self _ d.le).trans (bound j x)) (Guard.expected (c j) z s)

end Stage

end
end EpsNets3D.Transversals.Switch
