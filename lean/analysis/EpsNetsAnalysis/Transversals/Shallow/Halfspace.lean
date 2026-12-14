module

public import EpsNetsAnalysis.Transversals.Shallow.Strong
public import EpsNetsAnalysis.Transversals.Shallow.Half

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Prob

variable {I : Type} [DecidableEq I] [Fintype I] {m d : ℕ} {A : I → Test d}

variable {t : ℝ}

/-- 总稿 S3 的显式一致界，同时照顾开半空间与闭半空间。 -/
theorem halfspaces (D : 4 ≤ d) (T : 1 ≤ t) (P : Law I) (V : I → Fin d → ℝ) :
    ∃ U : Finset I, (∀ i ∈ U, 0 < P.mass i) ∧
      (U.card:ℝ) ≤ t * ((((d/2:ℕ):ℝ)-1)*Real.log t + 80*d*(1+Real.log (Real.log (4*t)))) ∧
      ∀ w b c, 1/t ≤ mass P (half V w b c) → ∃ i ∈ U, i ∈ half V w b c := by
  obtain ⟨U,a,l,h⟩ := strong D T P (row ∘ V)
  exact ⟨U,a,l,fun w b c => h _ (strict_half V w b c)⟩

/-- 在参数维数 d+1 的齐次表示中，同时处理两种边界约定。 -/
theorem trace_net (D : 4 ≤ d) (T : 1 ≤ t) (P : Law I) {c : Vec d} (p : ∀ i, A i c = 1) :
    ∃ U : Finset I, (∀ i ∈ U, 0 < P.mass i) ∧ (U.card:ℝ) ≤ upper d t ∧
      ∀ S : Finset I, Trace A S → 1/t ≤ mass P S → ∃ i ∈ U, i ∈ S := by
  obtain ⟨U,a,l,h⟩ := strong D T P A
  exact ⟨U,a,l,fun S u => h _ (u.strict _ p)⟩

theorem shallow_half (D : 0 < d) (n : d < Fintype.card I) {K : ℕ}
    (k : d ≤ K) (m : K ≤ Fintype.card I) (V : I → Fin d → ℝ) :
    ((univ.filter fun S : Finset I => S.card ≤ K ∧ ∃ w b c, S = half V w b c).card:ℝ) ≤
      (64:ℝ)^d * ((Fintype.card I:ℝ)/d)^(d/2) * ((K:ℝ)/d)^(d-d/2) := by
  apply shallow (A := row ∘ V) n D k m
  intro S s
  obtain ⟨a,w,b,c,rfl⟩ := (mem_filter.mp s).2
  exact ⟨strict_half V w b c,a⟩

end
end EpsNets3D.Transversals.Shallow
