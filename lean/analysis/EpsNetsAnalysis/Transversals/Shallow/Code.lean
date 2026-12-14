module

public import EpsNetsAnalysis.Transversals.Shallow.Moves

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


variable {I : Type} {d : ℕ} [DecidableEq I] {A : I → Test d}
variable [Fintype I]

def small (U : Finset I) (h : ℕ) := U.powerset.filter fun S => S.card ≤ h
def side (g : Test d) (b : Bool) : Test d := if b then -g else g

variable {U : Finset I} {x : Vec d} {w : I → Vec d}

omit [DecidableEq I] [Fintype I] in
theorem small_empty (U : Finset I) (h : ℕ) : ∅ ∈ small U h := by simp [small]

omit [DecidableEq I] [Fintype I] in
theorem smaller (T : Finset I) (g : Test d) (w : I → Vec d) (c : T.card = d) :
    ∃ b : Bool, (T.filter (fun i => side g b (w i) < 0)).card ≤ d/2 := by
  have h : (T.filter (fun i => side g false (w i) < 0)).card +
      (T.filter (fun i => side g true (w i) < 0)).card ≤ d := by
    have p := card_filter_add_card_filter_not (s := T) (fun i => g (w i) < 0)
    have sub : T.filter (fun i => side g true (w i) < 0) ⊆ T.filter (fun i => ¬g (w i) < 0) := by
      intro i e
      simp [side] at e
      exact mem_filter.mpr ⟨e.1,not_lt.mpr e.2.le⟩
    change (T.filter (fun i => g (w i) < 0)).card + _ ≤ d
    exact (Nat.add_le_add_left (card_le_card sub) _).trans_eq (p.trans c)
  by_cases u : (T.filter (fun i => side g false (w i) < 0)).card ≤ d/2
  · exact ⟨false,u⟩
  exact ⟨true,by omega⟩

theorem code (h : Regular A univ) (n : d < Fintype.card I) (g : Test d)
    (s : Slice A U x) (c : (zeros A x).card = d) (m : Moves A U x w)
    (sub : zeros A x ⊆ U) (nz : ∀ i ∈ zeros A x, g (w i) ≠ 0) :
    ∃ t ∈ (univ : Finset Bool) ×ˢ small U (d/2), t.2 ⊆ zeros A x ∧
      ∀ y, Slice A U y → t.2 ⊆ zeros A y → x ≠ y → side g t.1 x < side g t.1 y := by
  obtain ⟨b,p⟩ := smaller _ g w c
  let V := (zeros A x).filter (fun i => side g b (w i) < 0)
  have a : V ⊆ zeros A x := filter_subset _ _
  refine ⟨(b,V),mem_product.mpr ⟨mem_univ _,mem_filter.mpr
    ⟨mem_powerset.mpr (a.trans sub),p⟩⟩,a,?_⟩
  intro y t k ne
  have r : ∀ i ∈ zeros A x, side g b (w i) ≠ 0 := by
    intro i e
    cases b <;> simp [side,nz i e]
  exact exposed h n _ s c m sub r t ne fun i e f => in_zeros.mp (k (mem_filter.mpr ⟨e,f⟩))

/-- 以切片内每个顶点的入边或出边中较少的一组为编码。 -/
theorem many_sites (h : Regular A univ) (u : d < U.card) (Q : Finset (Plane I))
    (a : ∀ F ∈ Q, Realized A F ∧ supports U F) :
    Q.card ≤ 2 * (small U (d/2)).card := by
  have n : d < Fintype.card I := u.trans_le (card_le_univ _)
  have rep (F) (e : F ∈ Q) : ∃ x, Slice A U x ∧ F = signPair A x :=
    on_slice (a F e).1 (a F e).2 u
  choose! x hx using rep
  have c (F) (e : F ∈ Q) : (zeros A (x F)).card = d := by
    have k := (a _ e).1.1
    rw [(hx _ e).2] at k
    exact k
  have sub (F) (e : F ∈ Q) : zeros A (x F) ⊆ U := by
    have k := (a _ e).2.1
    rw [(hx _ e).2] at k
    exact k
  choose! w hw using fun F e => moves h (hx F e).1 (c F e)
  obtain ⟨g,_,nz⟩ := avoid (0 : Test d) ∅ ((Q ×ˢ univ).image (fun p => w p.1 p.2))
  have gen (F) (e : F ∈ Q) (i) (r : i ∈ zeros A (x F)) : g (w F i) ≠ 0 :=
    nz _ (mem_image.mpr ⟨(F,i),mem_product.mpr ⟨e,mem_univ _⟩,rfl⟩) ((hw F e).ne r)
  choose! key v using fun F e =>
    code h n g (hx F e).1 (c F e) (hw F e) (sub F e) (gen F e)
  have inj : Set.InjOn key ↑Q := by
    intro F e G m eq
    by_cases same : x F = x G
    · exact (hx F e).2.trans (by rw [same,←(hx G m).2])
    have left := (v F e).2.2 _ (hx G m).1 (by rw [eq];exact (v G m).2.1) same
    have right := (v G m).2.2 _ (hx F e).1 (by rw [←eq];exact (v F e).2.1) (Ne.symm same)
    rw [eq] at left
    exact (left.not_ge right.le).elim
  have p : Q.image key ⊆ (univ : Finset Bool) ×ˢ small U (d/2) :=
    image_subset_iff.mpr fun F e => (v F e).1
  simpa only [card_image_of_injOn inj,card_product,card_univ,Fintype.card_bool]
    using card_le_card p

end
end EpsNets3D.Transversals.Shallow
