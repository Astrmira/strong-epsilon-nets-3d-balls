module

public import EpsNetsAnalysis.ProductTable
public import Mathlib.Topology.Order.LeftRightNhds

@[expose] public section

namespace EpsNets3D.Substitution
noncomputable section
open scoped Classical
open Finset

open BinaryGrid

open Filter Topology
variable {α ρ : Type} {R : ρ → α → Prop} {F : ρ → α → ℝ}

/-- 只使用正缩放。外簇在零尺度处有严格正的极限，内簇判别式恰乘尺度平方。 -/
structure Model (R : ρ → α → Prop) (F : ρ → α → ℝ) where
  mix : ℝ → α × α → α
  shrink : ℝ → α → ρ → ρ
  G : ρ → α → α → α → ℝ → ℝ
  inside : ∀ A x, R A x ↔ F A x < 0
  parentCont : ∀ A x y, Continuous (fun s => F A (mix s (x,y)))
  start : ∀ x y, mix 0 (x,y) = x
  inner : ∀ {s}, 0 < s → ∀ x y A, F (shrink s x A) (mix s (x,y)) = s^2*F A y
  outerCont : ∀ A x z y, Continuous (G A x z y)
  outer : ∀ {s}, 0 < s → ∀ x z y A, F (shrink s x A) (mix s (z,y)) = G A x z y s
  outPos : ∀ A x z y, x ≠ z → 0 < G A x z y 0
  separate : ∀ x y z w, (x,y) ≠ (z,w) → ∀ᶠ s in 𝓝[>] (0:ℝ), mix s (x,y) ≠ mix s (z,w)

private theorem finite_all {β : Type} {p : ℝ → β → Prop} (S : Finset β)
    (h : ∀ x ∈ S, ∀ᶠ s in 𝓝[>] (0:ℝ), p s x) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ S, p s x :=
  (eventually_all_finite S.finite_toSet).mpr h

theorem Model.closed (m : Model R F) : Closed R F := by
  intro P Q T U hp hq
  have par : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ A ∈ T, ∀ x ∈ P, ∀ y ∈ Q,
      (R A (m.mix s (x,y)) ↔ R A x) ∧ F A (m.mix s (x,y)) ≠ 0 := by
    apply finite_all
    intro A ha
    apply finite_all
    intro x hx
    apply finite_all
    intro y _
    have hc : Tendsto (fun s => F A (m.mix s (x,y))) (𝓝[>] (0:ℝ)) (𝓝 (F A x)) := by
      simpa only [m.start] using
        (m.parentCont A x y).continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
    rcases lt_or_gt_of_ne (hp _ ha _ hx) with h|h
    · filter_upwards [hc.eventually_lt_const h] with s hs
      exact ⟨iff_of_true ((m.inside _ _).mpr hs) ((m.inside _ _).mpr h),hs.ne⟩
    · filter_upwards [hc.eventually_const_lt h] with s hs
      rw [m.inside,m.inside]
      exact ⟨iff_of_false hs.not_gt h.not_gt,hs.ne'⟩
  have sub : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ P, ∀ A ∈ U, ∀ z ∈ P, ∀ y ∈ Q,
      (R (m.shrink s x A) (m.mix s (z,y)) ↔ z = x ∧ R A y) ∧
      F (m.shrink s x A) (m.mix s (z,y)) ≠ 0 := by
    apply finite_all
    intro x _
    apply finite_all
    intro A ha
    apply finite_all
    intro z _
    apply finite_all
    intro y hy
    by_cases h : x = z
    · subst z
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h' := sq_pos_of_pos (show 0 < s from hs)
      rw [m.inside,m.inside,m.inner hs, and_iff_right rfl]
      exact ⟨⟨fun hn => lt_of_not_ge (fun hp => hn.not_ge (mul_nonneg h'.le hp)),mul_neg_of_pos_of_neg h'⟩,mul_ne_zero h'.ne' (hq _ ha _ hy)⟩
    · have e := (m.outerCont A x z y).continuousWithinAt (s := Set.Ioi 0) (x := 0)
      filter_upwards [self_mem_nhdsWithin,e.tendsto.eventually_const_lt (m.outPos A x z y h)] with s hs hg
      rw [m.inside,m.outer hs]
      exact ⟨iff_of_false hg.not_gt (fun hz => h hz.1.symm),hg.ne'⟩
  have inj : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ P ×ˢ Q, ∀ z ∈ P ×ˢ Q,
      m.mix s x = m.mix s z → x = z := by
    apply finite_all
    rintro ⟨x,y⟩ _
    apply finite_all
    rintro ⟨z,w⟩ _
    by_cases h : (x,y) = (z,w)
    · exact Eventually.of_forall (fun _ _ => h)
    exact (m.separate x y z w h).mono fun _ he e => (he e).elim
  obtain ⟨s,pa,su,hi⟩ := (par.and (sub.and inj)).exists
  let W := T ∪ (P ×ˢ U).image (fun z => m.shrink s z.1 z.2)
  refine ⟨W,m.mix s,⟨fun x hx z hz => hi _ hx _ hz,?_,?_⟩,?_⟩
  · exact fun A ha => ⟨A,mem_union_left _ ha,fun x hx y hy => (pa A ha x hx y hy).1⟩
  · exact fun x hx A ha => ⟨m.shrink s x A,mem_union_right _
      (mem_image.mpr ⟨(x,A),mem_product.mpr ⟨hx,ha⟩,rfl⟩),
      fun z hz y hy => (su x hx A ha z hz y hy).1⟩
  · intro A ha z hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    rcases mem_union.mp ha with h|h
    · exact (pa A h x hx y hy).2
    obtain ⟨⟨p,C⟩,hpc,rfl⟩ := mem_image.mp h
    obtain ⟨hP,hC⟩ := mem_product.mp hpc
    exact (su p hP C hC x hx y hy).2

theorem coord_sep {x y z w : ℝ} (h : x ≠ z ∨ y ≠ w) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), x+s*y ≠ z+s*w := by
  by_cases e : x = z
  · subst z
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact fun eq => h.resolve_left (not_not.mpr rfl)
      (mul_left_cancel₀ (show 0 < s from hs).ne' (add_left_cancel eq))
  have hc : Continuous (fun s : ℝ => x+s*y-(z+s*w)) := by fun_prop
  have ht : Tendsto (fun s => x+s*y-(z+s*w)) (𝓝[>] (0:ℝ)) (𝓝 (x-z)) := by
    simpa using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  filter_upwards [ht.eventually_ne (sub_ne_zero.mpr e)] with s hs
  exact fun eq => hs (sub_eq_zero.mpr eq)

theorem seed_from_grid {d : ℕ} (hd : 1 ≤ d) (p : BinaryGrid.Label → α) (C : Cell → ρ)
    (e : ∀ q ∈ cells d, ∀ r ∈ labels d, (R (C q) (p r) ↔ hit d q r) ∧ F (C q) (p r) ≠ 0) :
    ∃ (P : Finset α) (T : Finset ρ), P.card = (labels d).card ∧
      Away F P T ∧ Lower R P T (2^d) (labels d).card := by
  let T := (cells d).image C
  let P := (labels d).image p
  have rep : Represents (fun A : {A // A ∈ T} => R A.val) d p :=
    fun q hq => ⟨⟨C q,mem_image_of_mem C hq⟩,fun r hr => (e q hq r hr).1⟩
  refine ⟨P,T,card_image_of_injOn rep.inj,?_,?_⟩
  · intro A ha x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact (e q hq r hr).2
  · intro N hn
    have h : StrongNet (fun A : {A // A ∈ T} => R A.val) (1/2^d) P N := by
      refine ⟨hn.1,?_⟩
      intro A hA
      apply hn.2 _ A.property
      rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity),mul_comm] at hA
      exact_mod_cast hA
    have hb := rep.bound hd (by positivity) N h
    have he : (1:ℝ)/2^d * 2^(d-1) = 1/2 := by
      rw [div_mul_eq_mul_div,one_mul,div_eq_div_iff (by positivity) (by norm_num),
        ← pow_succ,Nat.sub_add_cancel hd,one_mul]
    rw [he] at hb
    exact_mod_cast (show ((labels d).card : ℝ) ≤ 2*N.card by linarith)

end
end EpsNets3D.Substitution
