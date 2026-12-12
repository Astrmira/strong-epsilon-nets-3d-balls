module

public import EpsNetsAnalysis.SampleUpper
public import EpsNetsAnalysis.TraceDimension
public import EpsNetsAnalysis.BinaryPrimal
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace EpsNets3D.SampleBound
noncomputable section
open scoped Classical
open Finset

open BinaryGrid

variable {α ρ : Type} {k j : ℕ} {R S : ρ → α → Prop}

theorem Growth.weaken (g : Growth R k) (le : k ≤ j) : Growth R j :=
  fun m hm x => (g m hm x).trans (Nat.pow_le_pow_right (by omega) le)

theorem Growth.both (g : Growth R k) (h : Growth S j) :
    Growth (fun A p => R A p ∧ S A p) (k+j) := by
  intro m hm x
  rw [pow_add]
  exact (intersection_bound x).trans (Nat.mul_le_mul (g m hm x) (h m hm x))

theorem Growth.neg (g : Growth R k) : Growth (fun A p => ¬ R A p) k :=
  fun m hm x => (complement_bound x).trans (g m hm x)

theorem Growth.restrict (g : Growth R k) {τ : Type} (f : τ → ρ) :
    Growth (fun A => R (f A)) k := by
  intro m hm x
  refine le_trans (card_le_card ?_) (g m hm x)
  intro s hs
  obtain ⟨A,hA⟩ := (mem_filter.mp hs).2
  exact mem_filter.mpr ⟨mem_univ _,f A,hA⟩

theorem LinearTest.growth (t : LinearTest R k) (n : ℕ) (e : k+1 ≤ 2^n) :
    Growth R (n+k) := by
  intro m hm x
  rw [pow_add]
  exact (t.bound x).trans (Nat.mul_le_mul_right _ (e.trans (Nat.pow_le_pow_left (by omega) n)))

def functional3 (a b c : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun w := a*w 0 + b*w 1 + c*w 2
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

def functional5 (a b c d e : ℝ) : (Fin 5 → ℝ) →ₗ[ℝ] ℝ where
  toFun w := a*w 0 + b*w 1 + c*w 2 + d*w 3 + e*w 4
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

theorem balls : Growth (ContinuousBall3.contains (F := ℝ)) 25 := by
  suffices LinearTest (ContinuousBall3.contains (F := ℝ)) 5 from
    (this.growth 3 (by decide)).weaken (by decide)
  refine ⟨fun p => ![p.1,p.2.1,p.2.2,p.1^2+p.2.1^2+p.2.2^2,1],?_⟩
  intro C
  refine ⟨functional5 (2*C.cx) (2*C.cy) (2*C.cz) (-1) (C.rSq-C.cx^2-C.cy^2-C.cz^2),?_⟩
  intro p
  simp [ContinuousBall3.contains,functional5]
  constructor <;> intro h <;> linarith

theorem ellipses : Growth (ContinuousAxisEllipse2.contains (F := ℝ)) 25 := by
  suffices LinearTest (ContinuousAxisEllipse2.contains (F := ℝ)) 5 from
    (this.growth 3 (by decide)).weaken (by decide)
  refine ⟨fun p => ![p.1,p.2,p.1^2,p.2^2,1],?_⟩
  intro C
  refine ⟨functional5 (2*C.al*C.cx) (2*C.bt*C.cy) (-C.al) (-C.bt)
    (C.rSq-C.al*C.cx^2-C.bt*C.cy^2),?_⟩
  intro p
  simp [ContinuousAxisEllipse2.contains,functional5]
  constructor <;> intro h <;> linarith

theorem halfplane {R : ρ → ℝ × ℝ → Prop}
    (h : ∀ A, ∃ a b c : ℝ, ∀ p : ℝ × ℝ, R A p ↔ 0 < a*p.1 + b*p.2 + c) :
    Growth R 5 := by
  suffices LinearTest R 3 from this.growth 2 (by decide)
  refine ⟨fun p => ![p.1,p.2,1],?_⟩
  intro A
  obtain ⟨a,b,c,h'⟩ := h A
  exact ⟨functional3 a b c,fun p => by simpa [functional3] using h' p⟩

private theorem positiveX : Growth (fun (_ : Triangle) (p : ℝ × ℝ) => 0 < p.1) 5 :=
  halfplane fun _ => ⟨1,0,0,fun p => by simp⟩
private theorem belowX : Growth (fun (T : Triangle) (p : ℝ × ℝ) => p.1 < T.a) 5 :=
  halfplane fun T => ⟨-1,0,T.a,fun p => by constructor <;> intro <;> linarith⟩
private theorem positiveY : Growth (fun (_ : Triangle) (p : ℝ × ℝ) => 0 < p.2) 5 :=
  halfplane fun _ => ⟨0,1,0,fun p => by simp⟩
private theorem belowY : Growth (fun (T : Triangle) (p : ℝ × ℝ) => p.2 < T.b) 5 :=
  halfplane fun T => ⟨0,-1,T.b,fun p => by constructor <;> intro <;> linarith⟩
private theorem above4Y : Growth (fun (T : Triangle) (p : ℝ × ℝ) => T.b < 4*p.2) 5 :=
  halfplane fun T => ⟨0,4,-T.b,fun p => by constructor <;> intro <;> linarith⟩
private theorem diagonal :
    Growth (fun (T : Triangle) (p : ℝ × ℝ) => 1 < p.1/T.a+p.2/T.b) 5 :=
  halfplane fun T => ⟨1/T.a,1/T.b,-1,fun p => by
    simp only [div_eq_mul_inv]; constructor <;> intro <;> linarith⟩

private theorem change_family {R S : ρ → α → Prop} {i j : ℕ} (h : Growth R i)
    (eq : ∀ a p, R a p ↔ S a p) (he : i = j) : Growth S j := by
  have e : R = S := funext fun a => funext fun p => propext (eq a p)
  rwa [← e,← he]

theorem triangles : Growth Triangle.contains 25 := by
  have h := positiveX.both (belowX.both (positiveY.both (belowY.both diagonal)))
  exact change_family h (fun a p => Iff.rfl) (by decide)

theorem trimmed : Growth Triangle.trimmed 25 := by
  have h := positiveX.both (belowX.both (positiveY.both (above4Y.neg.both diagonal)))
  have h' := h.restrict (fun T : {T : Triangle // 1 ≤ T.a ∧ T.a < 2} => T.val)
  exact change_family h' (fun a p => by simp only [Triangle.trimmed,not_lt]) (by decide)

end
end EpsNets3D.SampleBound
