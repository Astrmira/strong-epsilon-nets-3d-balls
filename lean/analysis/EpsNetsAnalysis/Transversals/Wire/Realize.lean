module

public import EpsNetsAnalysis.Transversals.Wire.Exact
public import EpsNetsAnalysis.Transversals.Profile.Space

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

variable {A B : Type} {m k e : ℕ}

namespace Wire

open Filter Topology Real

variable {I J α ρ α' ρ' : Type} {b : ℕ}

/-- 先固定所有样本，随后任取互不相同的组、公共起点和独立终点。
组和表项允许重复出现，实际几何点必须两两相异。 -/
def Implements (R : ρ → α → Prop) (b : ℕ) :=
  ∀ {A I J : Type} [Fintype A] [Fintype I] [Fintype J] (G : Chip A), G.legal →
    ∀ (j : I → J) (z : I → A), ∃ p : I → α, Function.Injective p ∧
      ∀ (a : Fin b ↪ J) (x : A) (y : Fin b → A), ∃ Q : ρ,
        ∀ i, R Q (p i) ↔ ∃ k, j i=a k ∧ z i ∈ G.hit x (y k)

theorem Implements.map {R : ρ → α → Prop} {T : ρ' → α' → Prop}
    (r : Implements R b) (p : α → α') (h : Function.Injective p) (q : ρ → ρ')
    (e : ∀ Q i, R Q i ↔ T (q Q) (p i)) : Implements T b := by
  intro A I J _ _ _ G l j z
  obtain ⟨s,f,g⟩ := r G l j z
  refine ⟨p ∘ s,h.comp f,?_⟩
  intro a x y
  obtain ⟨Q,u⟩ := g a x y
  exact ⟨q Q,fun i => (e _ _).symm.trans (u i)⟩

theorem Implements.extend {R : ρ → α → Prop} {T : ρ' → α → Prop}
    (r : Implements R b) (q : ρ → ρ') (e : ∀ Q i, R Q i ↔ T (q Q) i) : Implements T b :=
  r.map id Function.injective_id q e

def number [Fintype I] (i : I) := (Fintype.equivFin I i).val

theorem numbers [Fintype I] : Function.Injective (number (I:=I)) :=
  Fin.val_injective.comp (Fintype.equivFin I).injective

def offset [Fintype I] (i : I) : ℝ := 1+number i

theorem offset_pos [Fintype I] (i : I) : 0 < offset i := by unfold offset; positivity

theorem offsets [Fintype I] : Function.Injective (offset (I:=I)) := by
  intro i j e
  unfold offset at e
  have a := add_left_cancel e
  exact numbers (by exact_mod_cast a)

def ordinate [Fintype J] (c : Code A) (a : J) (y : A) (t : ℝ) := offset a + c.signal y t

theorem ordinate_cont [Fintype J] (c : Code A) (a : J) (y : A) :
    Continuous (ordinate c a y) := continuous_const.add (c.signal_cont y)

@[simp] theorem ordinate_zero [Fintype J] (c : Code A) (a : J) (y : A) :
    ordinate c a y 0 = offset a := by simp [ordinate]

theorem ordinate_pos [Fintype J] (c : Code A) (a : J) (y : A) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < ordinate c a y t :=
  pos_near (ordinate_cont _ _ _).continuousAt (by simpa using offset_pos a)

end Wire

end
end EpsNets3D.Transversals.Switch
