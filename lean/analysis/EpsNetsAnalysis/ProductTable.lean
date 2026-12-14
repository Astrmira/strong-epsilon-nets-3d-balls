module

public import EpsNetsAnalysis.BinaryGrid

@[expose] public section

namespace EpsNets3D.Substitution
noncomputable section
open scoped Classical
open Finset

open BinaryGrid

variable {α ρ : Type} {R : ρ → α → Prop}

/-- 分母为自然数时直接交叉相乘，保留严格阈值。 -/
def Covers (R : ρ → α → Prop) (P : Finset α) (T : Finset ρ) (D : ℕ) (N : Finset α) :=
  N ⊆ P ∧ ∀ A ∈ T, P.card < D*(P.filter (R A)).card → ∃ x ∈ N, R A x

def Lower (R : ρ → α → Prop) (P : Finset α) (T : Finset ρ) (D M : ℕ) :=
  ∀ N, Covers R P T D N → M ≤ 2*N.card

theorem lower_real {P : Finset α} {T : Finset ρ} {D M : ℕ} (hd : 0 < D)
    (h : Lower R P T D M) (N : Finset α) (hn : StrongNet R (1/(D:ℝ)) P N) :
    M ≤ 2*N.card := by
  apply h N
  refine ⟨hn.1,fun A _ hA => hn.2 A ?_⟩
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity),mul_comm]
  exact_mod_cast hA

/-- 两层替换时，父查询完整接纳或拒绝每个子簇，子查询严格局限在自己的簇。 -/
structure ProductTable (R : ρ → α → Prop) (P Q : Finset α) (T U W : Finset ρ)
    (b : α × α → α) : Prop where
  inj : Set.InjOn b ↑(P ×ˢ Q)
  parent : ∀ A ∈ T, ∃ C ∈ W, ∀ x ∈ P, ∀ y ∈ Q, R C (b (x,y)) ↔ R A x
  child : ∀ x ∈ P, ∀ A ∈ U, ∃ C ∈ W, ∀ z ∈ P, ∀ y ∈ Q, R C (b (z,y)) ↔ z = x ∧ R A y

variable {P Q : Finset α} {T U W : Finset ρ} {b : α × α → α} {D M : ℕ}

theorem ProductTable.size (h : ProductTable R P Q T U W b) :
    ((P ×ˢ Q).image b).card = P.card*Q.card := by rw [card_image_of_injOn h.inj,card_product]

theorem ProductTable.project (h : ProductTable R P Q T U W b) (hne : Q.Nonempty)
    (lo : Lower R P T D M) : Lower R ((P ×ˢ Q).image b) W D M := by
  intro N hn
  let L := (P ×ˢ Q).filter (fun z => b z ∈ N)
  have le : (L.image Prod.fst).card ≤ N.card := by
    have sub : L.image b ⊆ N := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hz).2
    have inj : Set.InjOn b ↑L := h.inj.mono (filter_subset _ _)
    exact card_image_le.trans ((card_image_of_injOn inj).symm.le.trans (card_le_card sub))
  apply le_trans _ (Nat.mul_le_mul_left 2 le)
  apply lo
  constructor
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp hz).1).1
  intro A ha heavy
  obtain ⟨C,hC,e⟩ := h.parent A ha
  have eq : ((P ×ˢ Q).image b).filter (R C) = ((P.filter (R A)) ×ˢ Q).image b := by
    ext z
    simp only [mem_filter,mem_image,mem_product]
    constructor
    · rintro ⟨⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩,hh⟩
      exact ⟨(x,y),⟨⟨hx,(e x hx y hy).mp hh⟩,hy⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨⟨hx,hh⟩,hy⟩,rfl⟩
      exact ⟨⟨(x,y),⟨hx,hy⟩,rfl⟩,(e x hx y hy).mpr hh⟩
  have inj : Set.InjOn b ↑((P.filter (R A)) ×ˢ Q) :=
    h.inj.mono (fun _ hz => mem_product.mpr
      ⟨(mem_filter.mp (mem_product.mp hz).1).1,(mem_product.mp hz).2⟩)
  obtain ⟨z,hz,hR⟩ := hn.2 C hC (by
    rw [h.size,eq,card_image_of_injOn inj,card_product,← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right heavy (card_pos.mpr hne))
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp (hn.1 hz)
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  exact ⟨x,mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨hxy,hz⟩,rfl⟩,(e x hx y hy).mp hR⟩

theorem ProductTable.sum_children (h : ProductTable R P Q T U W b) (hne : P.Nonempty)
    (lo : Lower R Q U D M) : Lower R ((P ×ˢ Q).image b) W (P.card*D) (P.card*M) := by
  intro N hn
  let L := fun x => Q.filter (fun y => b (x,y) ∈ N)
  have bound (x : α) (hx : x ∈ P) : M ≤ 2*(L x).card := by
    apply lo
    refine ⟨filter_subset _ _,?_⟩
    intro A ha heavy
    obtain ⟨C,hC,e⟩ := h.child x hx A ha
    have inj : Set.InjOn (fun y => b (x,y)) ↑(Q.filter (R A)) := by
      intro y hy z hz he
      exact (Prod.mk.inj (h.inj (mem_product.mpr ⟨hx,(mem_filter.mp hy).1⟩)
        (mem_product.mpr ⟨hx,(mem_filter.mp hz).1⟩) he)).2
    have sub : (Q.filter (R A)).image (fun y => b (x,y)) ⊆
        ((P ×ˢ Q).image b).filter (R C) := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,
        (e _ hx _ hy).mpr ⟨rfl,hy'⟩⟩
    have le := card_le_card sub
    rw [card_image_of_injOn inj] at le
    obtain ⟨z,hz,hr⟩ := hn.2 C hC (by
      rw [h.size,Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (heavy.trans_le (Nat.mul_le_mul_left D le)) (card_pos.mpr hne))
    obtain ⟨⟨u,y⟩,hu,rfl⟩ := mem_image.mp (hn.1 hz)
    obtain ⟨hu,hy⟩ := mem_product.mp hu
    obtain ⟨eq,hy'⟩ := (e u hu y hy).mp hr
    subst u
    exact ⟨y,mem_filter.mpr ⟨hy,hz⟩,hy'⟩
  let S := fun x => (L x).image (fun y => b (x,y))
  have hs (x : α) (hx : x ∈ P) : (S x).card = (L x).card := by
    apply card_image_of_injOn
    intro y hy z hz he
    exact (Prod.mk.inj (h.inj (mem_product.mpr ⟨hx,(mem_filter.mp hy).1⟩)
      (mem_product.mpr ⟨hx,(mem_filter.mp hz).1⟩) he)).2
  have sep : (↑P : Set α).PairwiseDisjoint S := by
    intro x hx z hz ne
    rw [Function.onFun,disjoint_left]
    intro u hu hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨v,hv,e⟩ := mem_image.mp hv
    exact ne (Prod.mk.inj (h.inj (mem_product.mpr ⟨hx,(mem_filter.mp hy).1⟩)
      (mem_product.mpr ⟨hz,(mem_filter.mp hv).1⟩) e.symm)).1
  have sub : P.biUnion S ⊆ N := by
    intro z hz
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  have le := card_le_card sub
  rw [card_biUnion sep,sum_congr rfl hs] at le
  have bl := sum_le_sum bound
  rw [sum_const,smul_eq_mul,← mul_sum] at bl
  exact bl.trans (Nat.mul_le_mul_left _ le)

/-- 每个深度对应精确的分母和两倍网大小下界，空表格列表表示单点。 -/
def mass : List ℕ → ℕ
  | [] => 1
  | d::ds => (labels d).card * mass ds

theorem mass_pos (ds : List ℕ) : 0 < mass ds := by
  induction ds with
  | nil => exact Nat.zero_lt_one
  | cons d ds ih =>
    exact Nat.mul_pos (card_pos.mpr ⟨(0,0,0),by simp⟩) ih

def simultaneous (R : ρ → α → Prop) (ds : List ℕ) (P : Finset α) (T : Finset ρ) :=
  P.card = mass ds ∧ ∀ l d r, ds = l ++ d::r →
    Lower R P T (mass l * 2^d) (mass l * (labels d).card)

def Away (F : ρ → α → ℝ) (P : Finset α) (T : Finset ρ) :=
  ∀ A ∈ T, ∀ x ∈ P, F A x ≠ 0

def Seed (R : ρ → α → Prop) (F : ρ → α → ℝ) :=
  ∀ d : ℕ, 1 ≤ d → ∃ (P : Finset α) (T : Finset ρ), P.card = (labels d).card ∧
    Away F P T ∧ Lower R P T (2^d) (labels d).card

def Closed (R : ρ → α → Prop) (F : ρ → α → ℝ) :=
  ∀ {P Q : Finset α} {T U : Finset ρ}, Away F P T → Away F Q U →
    ∃ W b, ProductTable R P Q T U W b ∧ Away F ((P ×ˢ Q).image b) W

theorem iterate [Nonempty α] {F : ρ → α → ℝ} (seed : Seed R F) (cl : Closed R F)
    (ds : List ℕ) (pos : ∀ d ∈ ds, 1 ≤ d) :
    ∃ P T, simultaneous R ds P T ∧ Away F P T := by
  induction ds with
  | nil =>
    obtain ⟨a⟩ := ‹Nonempty α›
    exact ⟨{a},∅,⟨rfl,by simp⟩,by simp [Away]⟩
  | cons d ds ih =>
    obtain ⟨P,T,hP,fP,lo⟩ := seed d (pos d (by simp))
    obtain ⟨Q,U,⟨hQ,sc⟩,fQ⟩ := ih (by intros; apply pos; simp_all)
    obtain ⟨W,b,h,hw⟩ := cl fP fQ
    refine ⟨_,_,⟨by rw [h.size,hP,hQ,mass],?_⟩,hw⟩
    intro l e r eq
    cases l with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      rw [mass,one_mul,one_mul,← eq.1]
      exact h.project (card_pos.mp (hQ.symm ▸ mass_pos ds)) lo
    | cons k l =>
      simp only [List.cons_append,List.cons.injEq] at eq
      have hh := h.sum_children (card_pos.mp (by rw [hP]; exact card_pos.mpr ⟨(0,0,0),by simp⟩))
        (sc l e r eq.2)
      rwa [hP,eq.1,← Nat.mul_assoc,← Nat.mul_assoc,← mass] at hh

theorem common_sample [Nonempty α] {F : ρ → α → ℝ} (seed : Seed R F) (cl : Closed R F)
    (ds : List ℕ) (pos : ∀ d ∈ ds, 1 ≤ d) :
    ∃ P : Finset α, P.card = mass ds ∧ ∀ l d r, ds = l ++ d::r →
      ∀ N, StrongNet R (1/((mass l:ℝ)*2^d)) P N → mass l*(labels d).card ≤ 2*N.card := by
  obtain ⟨P,T,⟨sz,sc⟩,_⟩ := iterate seed cl ds pos
  refine ⟨P,sz,?_⟩
  intro l d r eq N hn
  exact lower_real (Nat.mul_pos (mass_pos l) (by positivity)) (sc l d r eq) N (by push_cast; exact hn)

end
end EpsNets3D.Substitution
