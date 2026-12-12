module

public import EpsNetsAnalysis.SamplePairs

@[expose] public section

namespace EpsNets3D.SampleBound
noncomputable section
open scoped Classical
open Finset

variable {α ρ : Type} {m : ℕ}

def flip (S : Finset (Fin m)) (z : Pair α m) : Pair α m :=
  (fun i => if i ∈ S then z.2 i else z.1 i,fun i => if i ∈ S then z.1 i else z.2 i)

theorem flip_twice (S : Finset (Fin m)) (z : Pair α m) : flip S (flip S z) = z := by
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [flip,h]

def compatible (h : ℕ) (t : Finset (Fin m) × Finset (Fin m)) :=
  univ.filter fun S : Finset (Fin m) => h ≤ (t.1 ∪ t.2).card ∧ t.1 ⊆ S ∧ Disjoint t.2 S

theorem count_compatible (h : ℕ) (t : Finset (Fin m) × Finset (Fin m)) :
    (compatible h t).card ≤ 2^(m-h) := by
  by_cases e : h ≤ (t.1 ∪ t.2).card
  · have ub : (compatible h t).card ≤ ((t.1 ∪ t.2)ᶜ).powerset.card := by
      apply card_le_card_of_injOn (fun S => S \ (t.1 ∪ t.2))
      · intro S _
        apply mem_powerset.mpr
        exact fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2
      intro S hS U hU eq
      obtain ⟨_,s1,s2⟩ := (mem_filter.mp hS).2
      obtain ⟨_,u1,u2⟩ := (mem_filter.mp hU).2
      ext i
      by_cases h1 : i ∈ t.1
      · exact iff_of_true (s1 h1) (u1 h1)
      by_cases h2 : i ∈ t.2
      · exact iff_of_false (disjoint_left.mp s2 h2) (disjoint_left.mp u2 h2)
      have hi := Finset.ext_iff.mp eq i
      simpa [h1,h2] using hi
    rw [card_powerset,card_compl,Fintype.card_fin] at ub
    exact ub.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left e _))
  · simp [compatible,e]

theorem few_flips (R : ρ → α → Prop) (z : Pair α m) (h : ℕ) :
    (univ.filter fun S => event R h (flip S z)).card ≤
      (traces R z.1).card * (traces R z.2).card * 2^(m-h) := by
  let T := traces R z.1 ×ˢ traces R z.2
  have sub : (univ.filter fun S => event R h (flip S z)) ⊆ T.biUnion (compatible h) := by
    intro S hs
    obtain ⟨A,miss,hit⟩ := (mem_filter.mp hs).2
    refine mem_biUnion.mpr ⟨(mask (R A) z.1,mask (R A) z.2),mem_product.mpr ⟨mem_traces R z.1 A,mem_traces R z.2 A⟩,
      mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩⟩
    · apply hit.trans
      apply card_le_card
      intro i hi
      have hh := (mem_filter.mp hi).2
      by_cases e : i ∈ S
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by simpa [flip,e] using hh⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by simpa [flip,e] using hh⟩)
    · intro i hi
      by_contra hn
      exact miss i (by simpa [flip,hn] using (mem_filter.mp hi).2)
    · rw [disjoint_left]
      intro i hi he
      exact miss i (by simpa [flip,he] using (mem_filter.mp hi).2)
  have le := (card_le_card sub).trans card_biUnion_le
  have s := sum_le_sum (s := T) (fun t _ => count_compatible h t)
  rw [sum_const,smul_eq_mul,card_product _ _] at s
  exact le.trans s

theorem few_pairs [Fintype α] (R : ρ → α → Prop) {h B : ℕ}
    (growth : ∀ x : Word α m, (traces R x).card ≤ B) :
    2^m*(univ.filter (event R h : Pair α m → Prop)).card ≤
      Fintype.card (Pair α m)*(B*B*2^(m-h)) := by
  have eq (S : Finset (Fin m)) :
      ∑ z : Pair α m, (if event R h (flip S z) then 1 else 0) =
        (univ.filter (event R h : Pair α m → Prop)).card := by
    let e : Pair α m ≃ Pair α m := ⟨flip S,flip S,flip_twice S,flip_twice S⟩
    rw [card_filter]
    exact e.sum_comp (fun z => if event R h z then (1:ℕ) else 0)
  have hs := sum_le_sum (s := univ) (fun (z : Pair α m) _ =>
    (few_flips R z h).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (growth _) (growth _))))
  simp only [card_filter] at hs
  rw [sum_comm] at hs
  simp only [eq,sum_const,smul_eq_mul,card_univ,Fintype.card_finset,Fintype.card_fin] at hs
  exact hs

theorem good_sample [Fintype α] [Nonempty α] (R : ρ → α → Prop) {D h B : ℕ}
    (hh : 0 < h) (hd : 0 < D) (hm : m = 2*D*h) (cut : 2*D*(B*B) < 2^h)
    (growth : ∀ x : Word α m, (traces R x).card ≤ B) :
    ∃ x : Word α m, ∀ A, Fintype.card α ≤ D*(univ.filter (R A)).card → ∃ i, R A (x i) := by
  by_contra! fail
  have lo := many_pairs R hh hm fail
  have hi := few_pairs (h := h) R growth
  have hm' : h ≤ m := by rw [hm]; nlinarith
  have h1 : (2:ℕ)^m * Fintype.card (Pair α m) ≤
      2*D*(Fintype.card (Pair α m)*(B*B*2^(m-h))) := by
    calc
      _ ≤ _ := Nat.mul_le_mul_left _ lo
      _ = 2*D*(2^m*(univ.filter (event R h : Pair α m → Prop)).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hi
  have h2 := Nat.mul_lt_mul_of_pos_right cut (show 0 < 2^(m-h)*Fintype.card (Pair α m)
    from Nat.mul_pos (by positivity) Fintype.card_pos)
  rw [← Nat.mul_assoc (2^h),← pow_add,Nat.add_sub_of_le hm'] at h2
  exact h2.not_ge (h1.trans_eq (by ring))

theorem trace_growth_to_net (R : ρ → α → Prop) {D h B : ℕ}
    (hh : 0 < h) (hd : 0 < D) (hm : m = 2*D*h) (cut : 2*D*(B*B) < 2^h)
    (growth : ∀ x : Word α m, (traces R x).card ≤ B)
    {ε : ℝ} (he : 1 ≤ ε*D) (P : Finset α) (hp : P.Nonempty) :
    ∃ N : Finset α, StrongNetAtLeast R ε P N ∧ N.card ≤ m := by
  let _ : Nonempty P := hp.to_subtype
  let R' := fun A (x : P) => R A x.val
  have g (x : Word P m) : (traces R' x).card ≤ B := by
    apply le_trans _ (growth (fun i => (x i).val))
    apply card_le_card
    intro S hS
    obtain ⟨A,e⟩ := (mem_filter.mp hS).2
    exact mem_filter.mpr ⟨mem_univ _,A,e⟩
  obtain ⟨x,hx⟩ := good_sample R' hh hd hm cut g
  let N := univ.image (fun i => (x i).val)
  refine ⟨N,⟨?_,?_⟩,card_image_le.trans (by simp)⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (x i).property
  intro A hA
  have eq : (univ.filter (R' A)).image Subtype.val = P.filter (R A) := by
    ext z
    simp only [R',mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hz,ht⟩
      exact ⟨⟨z,hz⟩,ht,rfl⟩
  have size := congrArg Finset.card eq
  rw [card_image_of_injective _ Subtype.val_injective] at size
  have mass : Fintype.card P ≤ D*(univ.filter (R' A)).card := by
    rw [Fintype.card_coe,size]
    have e : (P.card:ℝ) ≤ D*((P.filter (R A)).card:ℝ) := by
      linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) P.card),
        mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) D)]
    exact_mod_cast e
  obtain ⟨i,hi⟩ := hx A mass
  exact ⟨_,mem_image_of_mem _ (mem_univ i),hi⟩

end
end EpsNets3D.SampleBound
