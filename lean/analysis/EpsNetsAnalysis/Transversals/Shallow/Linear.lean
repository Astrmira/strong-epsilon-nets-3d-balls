module

public import EpsNetsAnalysis.TraceDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Filter Topology

abbrev Vec (d : ℕ) := Fin (d+1) → ℝ
abbrev Test (d : ℕ) := Vec d →ₗ[ℝ] ℝ
variable {I : Type} {d : ℕ}

/-- 有限组严格线性不等式保持不变时，可以同时避开有限组真超平面。 -/
theorem avoid (a : Test d) (P T : Finset (Vec d)) :
    ∃ b : Test d, (∀ x ∈ P, 0 < a x → 0 < b x) ∧ (∀ x ∈ T, x ≠ 0 → b x ≠ 0) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨a,fun _ _ h => h,by simp⟩
  | @insert y S _ ih =>
    obtain ⟨b,h,g⟩ := ih
    by_cases u : y ≠ 0 ∧ b y = 0
    · obtain ⟨j,z⟩ := not_forall.mp (mt funext u.1)
      let f (t : ℝ) : Test d := b + t • LinearMap.proj j
      have cont (x : Vec d) : ContinuousAt (fun t => f t x) 0 := by
        simp only [f,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply]
        exact continuousAt_const.add (continuousAt_id.mul continuousAt_const)
      have p : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ P, 0 < a x → 0 < f t x := by
        refine (Finset.eventually_all _).mpr ?_
        intro x hx
        by_cases r : 0 < a x
        · have c : 0 < f 0 x := by simpa [f] using h x hx r
          exact (continuousAt_const.eventually_lt (cont x) c).mono fun _ v _ => v
        exact Eventually.of_forall fun _ m => (r m).elim
      have q : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ S, x ≠ 0 → f t x ≠ 0 := by
        refine (Finset.eventually_all _).mpr ?_
        intro x hx
        by_cases r : x ≠ 0
        · have c : f 0 x ≠ 0 := by simpa [f] using g x hx r
          exact ((cont x).eventually_ne c).mono fun _ v _ => v
        exact Eventually.of_forall fun _ m => (r m).elim
      obtain ⟨t,⟨pt,qt⟩,ht⟩ := ((p.and q).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t)).exists
      refine ⟨f t,pt,?_⟩
      intro x hx r
      rcases mem_insert.mp hx with rfl | e
      · simp only [f,LinearMap.add_apply,u.2,zero_add,LinearMap.smul_apply,smul_eq_mul,
          LinearMap.proj_apply]
        exact mul_ne_zero ht.ne' z
      exact qt _ e r
    refine ⟨b,h,?_⟩
    intro x hx r
    rcases mem_insert.mp hx with rfl|e
    · exact fun v => u ⟨r,v⟩
    exact g _ e r

def evalOn (A : I → Test d) (S : Finset I) : Vec d →ₗ[ℝ] (S → ℝ) :=
  LinearMap.pi fun i => A i.val

theorem free (A : I → Test d) {S : Finset I} (s : S.card ≤ d) :
    ∃ x : Vec d, x ≠ 0 ∧ ∀ i ∈ S, A i x = 0 := by
  by_contra! bad
  have inj : Function.Injective (evalOn A S) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x h
    by_contra ne
    obtain ⟨i,hi,no⟩ := bad x ne
    exact no (congrFun h ⟨i,hi⟩)
  have z := LinearMap.finrank_le_finrank_of_injective inj
  simp [Vec] at z
  omega

def Regular (A : I → Test d) (U : Finset I) :=
  ∀ S ⊆ U, S.card ≤ d+1 → ∀ f : I → ℝ, ∃ x, ∀ i ∈ S, A i x = f i

theorem Regular.rigid {A : I → Test d} {U S} (h : Regular A U)
    (s : S ⊆ U) (c : S.card = d+1) {x : Vec d} (hx : ∀ i ∈ S, A i x = 0) : x = 0 := by
  have sur : Function.Surjective (evalOn A S) := by
    intro f
    obtain ⟨y,hy⟩ := h S s c.le (fun i => if e : i ∈ S then f ⟨i,e⟩ else 0)
    exact ⟨y,funext fun i => (hy i i.property).trans (dite_eq_left i.property)⟩
  have dim : Module.finrank ℝ (Vec d) = Module.finrank ℝ (S → ℝ) := by
    simp [Vec,c]
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr
    (show Function.Surjective (evalOn A S) from sur)
  exact inj (Eq.trans (funext fun i => hx _ i.property) (map_zero _).symm)

end
end EpsNets3D.Transversals.Shallow
