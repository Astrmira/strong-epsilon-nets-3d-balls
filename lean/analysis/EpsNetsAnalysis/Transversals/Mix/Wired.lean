module

public import EpsNetsAnalysis.Transversals.Mix.Telescope
public import EpsNetsAnalysis.Transversals.SwitchLine.Scales

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Prob

variable {A B Ω Ψ I : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ψ]
  [DecidableEq A] [DecidableEq B] {m l k : ℕ} {ρ θ p ε δ γ T C : ℝ} {w : Mark → ℝ}

/-- 由合法单数字开关拼出的表族。每次拼接的各行、各列可以独立选表，
但同一侧必须使用同一套地址编码。 -/
inductive Wired : {A : Type} → (Chip A → Prop) → Prop where
  | zero : Wired (fun G : Chip Unit => G=idle Unit)
  | digit (m : ℕ) : Wired (fun G : Chip (Fin m) => G=sweep m ∨ ∃ i,G=scramble i)
  | permute (m : ℕ) : Wired (fun G : Chip (Fin m) =>
      ∀ x y z, z ∈ G.hit x y ↔ x < z ∧ G.move z = y)
  | join {A B : Type} {P : Chip A → Prop} {Q : Chip B → Prop}
      (h : Wired P) (g : Wired Q) :
      Wired (fun H : Chip (A × B) => ∃ (G : B → Chip A) (F : A → Chip B),
        (∀ j,P (G j)) ∧ (∀ i,Q (F i)) ∧ H=chain G F)

def Chip.legal (G : Chip A) := ∃ P : Chip A → Prop,Wired P ∧ P G

namespace Kit

def Generated (K : Kit A) (m l : ℕ) :=
  ∃ P : Chip A → Prop,Wired P ∧ P K.plain ∧ (∀ i,P (K.roll i)) ∧
    K.plain.Bounded (l*m) ∧ ∀ i,(K.roll i).Bounded (l*m)

def start : Kit Unit where
  plain := idle Unit
  roll _ := idle Unit
  star := ()
  sends := by intro;rfl

def grow (K : Kit A) (h : 0 < m) : Kit (A × Fin m) where
  plain := extendChip K.plain m
  roll z := chain (fun _ => K.roll z.1) (fun _ => scramble z.2)
  star := (K.star,⟨m-1,by omega⟩)
  sends z := Prod.ext (K.sends z.1) (scramble_star z.2)

omit [Fintype A] [DecidableEq A] in
theorem Generated.grow {K : Kit A} (u : K.Generated m l) (h : 0 < m) :
    (K.grow h).Generated m (l+1) := by
  obtain ⟨P,v,p,r,c,b⟩ := u
  have small (G : Chip (Fin m)) : G.Bounded m :=
    fun i j => by simpa using card_le_univ (G.hit i j)
  rw [Generated,Nat.succ_mul]
  exact ⟨_,v.join (.digit m),⟨_,_,fun _ => p,fun _ => Or.inl rfl,rfl⟩,
    fun z => ⟨_,_,fun _ => r z.1,fun _ => Or.inr ⟨z.2,rfl⟩,rfl⟩,
    chain_cap _ _ (fun _ => c) (fun _ => small (sweep m)),
    fun z => chain_cap _ _ (fun _ => b z.1) (fun _ => small (scramble z.2))⟩

theorem exists_kit (h : 0 < m) (l : ℕ) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A) (K : Kit A),
      Fintype.card A=m^l ∧ K.Generated m l ∧ progress K.plain m l := by
  induction l with
  | zero =>
    have e : (idle Unit).Bounded (0*m) := by intro i j;simp [idle]
    exact ⟨Unit,inferInstance,inferInstance,inferInstance,start,by simp,
      ⟨_,.zero,rfl,fun _ => rfl,e,fun _ => e⟩,progress_zero _ _⟩
  | succ l ih =>
    obtain ⟨A,f,d,n,K,q,u,p⟩ := ih
    have : Nonempty (Fin m) := ⟨⟨0,h⟩⟩
    exact ⟨A × Fin m,inferInstance,inferInstance,inferInstance,K.grow h,
      by rw [Fintype.card_prod,q,Fintype.card_fin,pow_succ],u.grow h,p.succ⟩

end Kit

namespace Stage

def Generated (G : Stage A Ω) (m l : ℕ) :=
  Fintype.card A=m^l ∧ (∀ x,(G.chip x).Bounded (l*m)) ∧
    ∃ P : Chip A → Prop,Wired P ∧ ∀ x,P (G.chip x)

theorem Generated.join {G : Stage A Ω} {F : Stage B Ψ} (g : G.Generated m l)
    (f : F.Generated m k) : (G.join F).Generated m (l+k) := by
  obtain ⟨a,b,P,h,p⟩ := g
  obtain ⟨c,d,Q,v,q⟩ := f
  refine ⟨by rw [Fintype.card_prod,a,c,pow_add],?_,_,h.join v,?_⟩
  · rintro ⟨x,y⟩
    rw [Nat.add_mul]
    exact chain_cap _ _ (fun j => b (x j)) (fun i => d (y i))
  rintro ⟨x,y⟩
  exact ⟨_,_,fun j => p (x j),fun i => q (y i),rfl⟩

omit [DecidableEq A] in
theorem generated_block [Nonempty A] (K : Kit A) (u : K.Generated m l) (a : Fintype.card A=m^l)
    (h : 0 ≤ θ ∧ θ ≤ 1) (c : 0 < C) (ρ : ℝ) : (K.block h c ρ l).Generated m l := by
  obtain ⟨P,v,p,r,g,b⟩ := u
  refine ⟨a,?_,P,v,?_⟩
  · rintro ⟨j,x⟩
    cases j
    · exact g
    exact b x
  rintro ⟨j,x⟩
  cases j
  · exact p
  exact r x

end Stage

end
end EpsNets3D.Transversals.Switch
