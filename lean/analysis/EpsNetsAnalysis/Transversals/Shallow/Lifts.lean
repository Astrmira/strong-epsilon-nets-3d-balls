module

public import EpsNetsAnalysis.Transversals.Shallow.Halfspace
public import EpsNetsAnalysis.Transversals.Alteration

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Prob
variable {α ρ : Type} {R : ρ → α → Prop} {d : ℕ} {t : ℝ}

/-- 有常数坐标的线性提升。每个查询可以自行选择开、闭边界。 -/
def Lifted (R : ρ → α → Prop) (d : ℕ) : Prop :=
  ∃ (A : α → Test d) (c : Vec d), (∀ i, A i c = 1) ∧
    ∀ Q, ∃ v : Vec d, ∃ b : Bool, ∀ i, R Q i ↔ 0 < A i v ∨ (b = true ∧ A i v = 0)

theorem balls : Lifted (ContinuousBall3.contains (F := ℝ)) 4 := by
  refine ⟨fun p => SampleBound.functional5 p.1 p.2.1 p.2.2 (p.1^2+p.2.1^2+p.2.2^2) 1,
    ![0,0,0,0,1],fun p => by simp [SampleBound.functional5],?_⟩
  intro C
  refine ⟨![2*C.cx,2*C.cy,2*C.cz,-1,C.rSq-C.cx^2-C.cy^2-C.cz^2],false,?_⟩
  intro p
  simp [ContinuousBall3.contains,SampleBound.functional5]
  constructor <;> intro h <;> linarith

theorem ellipses : Lifted (ContinuousAxisEllipse2.contains (F := ℝ)) 4 := by
  refine ⟨fun p => SampleBound.functional5 p.1 p.2 (p.1^2) (p.2^2) 1,
    ![0,0,0,0,1],fun p => by simp [SampleBound.functional5],?_⟩
  intro C
  refine ⟨![2*C.al*C.cx,2*C.bt*C.cy,-C.al,-C.bt,C.rSq-C.al*C.cx^2-C.bt*C.cy^2],false,?_⟩
  intro p
  simp [ContinuousAxisEllipse2.contains,SampleBound.functional5]
  constructor <;> intro h <;> linarith

theorem Lifted.law (h : Lifted R d) (D : 4 ≤ d) (T : 1 ≤ t)
    {I : Type} [Fintype I] [DecidableEq I] (P : Law I) (x : I → α) :
    ∃ U : Finset I, (∀ i ∈ U, 0 < P.mass i) ∧ (U.card:ℝ) ≤ upper d t ∧
      ∀ Q, 1/t ≤ mass P (univ.filter (fun i => R Q (x i))) → ∃ i ∈ U, R Q (x i) := by
  obtain ⟨A,c,p,g⟩ := h
  obtain ⟨U,u,v,f⟩ := trace_net D T P (A := A ∘ x) (c := c) (fun i => p (x i))
  refine ⟨U,u,v,?_⟩
  intro Q m
  obtain ⟨w,b,a⟩ := g Q
  obtain ⟨i,s,r⟩ := f _ ⟨w,b,fun i => by simpa using a (x i)⟩ m
  exact ⟨i,s,(mem_filter.mp r).2⟩

def flat (P : Finset α) (p : P.Nonempty) : Law P where
  mass _ := (P.card:ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    have a := card_pos.mpr p
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

theorem flatten {P : Finset α} (g : α → Prop) (p : P.Nonempty) :
    mass (flat P p) (univ.filter (fun i : P => g i.val)) = ((P.filter g).card:ℝ)/P.card := by
  have e : (univ.filter (fun i : P => g i.val)).image Subtype.val = P.filter g := by
    ext i
    simp [and_comm]
  rw [←e,card_image_of_injective _ Subtype.val_injective]
  simp only [mass,flat,sum_const,nsmul_eq_mul,div_eq_mul_inv]

theorem Lifted.net (h : Lifted R d) (D : 4 ≤ d) (T : 1 ≤ t)
    {P : Finset α} (p : P.Nonempty) :
    ∃ U : Finset α, StrongNetAtLeast R (1/t) P U ∧ (U.card:ℝ) ≤ upper d t := by
  obtain ⟨V,_,c,f⟩ := h.law D T (flat P p) Subtype.val
  refine ⟨V.image Subtype.val,⟨?_,?_⟩,(Nat.cast_le.mpr card_image_le).trans c⟩
  · intro i m
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact j.property
  intro Q m
  have a : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr p
  obtain ⟨j,u,v⟩ := f Q (by rw [flatten];exact (le_div_iff₀ a).mpr m)
  exact ⟨j,mem_image_of_mem _ u,v⟩

theorem Lifted.minimum (h : Lifted R d) (D : 4 ≤ d) (T : 1 ≤ t)
    {P : Finset α} (p : P.Nonempty) :
    (smallestStrongNet R (1/t) P:ℝ) ≤ upper d t := by
  obtain ⟨U,v,c⟩ := h.net D T p
  apply le_trans _ c
  exact Nat.cast_le.mpr (Nat.sInf_le
    (show U.card ∈ {k | ∃ V, StrongNetAtLeast R (1/t) P V ∧ V.card = k} from ⟨_,v,rfl⟩))

theorem Lifted.extremal (h : Lifted R d) (D : 4 ≤ d) (T : 1 ≤ t) :
    extremalStrongNetSize R (1/t) ≤ (upper d t : EReal) :=
  iSup_le fun P => EReal.coe_le_coe_iff.mpr (h.minimum D T P.property)

end
end EpsNets3D.Transversals.Shallow
