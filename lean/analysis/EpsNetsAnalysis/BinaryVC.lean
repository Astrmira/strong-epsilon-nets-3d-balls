module

public import EpsNetsAnalysis.BinaryGrid
public import Mathlib.Combinatorics.SetFamily.Shatter

@[expose] public section

namespace EpsNets3D.BinaryGrid
noncomputable section
open scoped Classical
open Finset

/-- 只取二进格测试在几何数据上的迹。 -/
def tests {α : Type} (d : ℕ) (p : Label → α) : Finset (Finset α) :=
  (cells d).image fun q => ((labels d).filter (hit d q)).image p

private theorem coarser {x y i j : ℕ} (h : i ≤ j) (e : x / 2^i = y / 2^i) :
    x / 2^j = y / 2^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,e]

theorem between {d : ℕ} {q q' : Cell} {r s t : Label} (lo : r.1 ≤ s.1) (hi : s.1 ≤ t.1)
    (hr : hit d q r) (hs : hit d q s) (ht : hit d q t)
    (hr' : hit d q' r) (ht' : hit d q' t) : hit d q' s :=
  ⟨(coarser lo (hr'.1.trans hr.1.symm)).trans hs.1,
    (coarser (Nat.sub_le_sub_left hi d) (ht'.2.trans ht.2.symm)).trans hs.2⟩

variable {α ρ : Type} {ranges : ρ → α → Prop} {d : ℕ} {p : Label → α}

theorem Represents.trace_iff (rep : Represents ranges d p) (q : Cell) {r : Label}
    (hr : r ∈ labels d) :
    p r ∈ ((labels d).filter (hit d q)).image p ↔ hit d q r := by
  constructor
  · intro h
    obtain ⟨s,hs,e⟩ := mem_image.mp h
    obtain ⟨hs,hh⟩ := mem_filter.mp hs
    exact rep.inj hs hr e ▸ hh
  · exact fun h => mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,h⟩,rfl⟩

theorem Represents.vc_upper (rep : Represents ranges d p) : (tests d p).vcDim ≤ 2 := by
  apply Finset.sup_le
  intro S hS
  have sh := mem_shatterer.mp hS
  obtain ⟨T,hT,hall⟩ := sh (Subset.refl S)
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hT
  let U := (labels d).filter (fun r => p r ∈ S)
  have all : ∀ x ∈ S, ∃ r ∈ U, p r = x := by
    intro x hx
    have hx' := (mem_inter.mp (show x ∈ S ∩ ((labels d).filter (hit d q)).image p by rw [hall]; exact hx)).2
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx'
    exact ⟨r,mem_filter.mpr ⟨(mem_filter.mp hr).1,hx⟩,rfl⟩
  have common : ∀ r ∈ U, hit d q r := by
    intro r hr
    obtain ⟨hr,hp⟩ := mem_filter.mp hr
    apply (rep.trace_iff q hr).mp
    exact (mem_inter.mp (hall.symm ▸ hp : p r ∈ S ∩ ((labels d).filter (hit d q)).image p)).2
  rcases S.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  obtain ⟨r,hr,_⟩ := all x hx
  obtain ⟨a,ha,hmin⟩ := exists_min_image U Prod.fst ⟨r,hr⟩
  obtain ⟨b,hb,hmax⟩ := exists_max_image U Prod.fst ⟨r,hr⟩
  have sub : ({p a,p b} : Finset α) ⊆ S := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact (mem_filter.mp ha).2
    · exact (mem_filter.mp hb).2
  obtain ⟨W,hW,cut⟩ := sh sub
  obtain ⟨q',_,rfl⟩ := mem_image.mp hW
  have hit' (s : Label) (hs : s ∈ U) (hp : p s ∈ ({p a,p b} : Finset α)) : hit d q' s := by
    apply (rep.trace_iff q' (mem_filter.mp hs).1).mp
    rw [← cut] at hp
    exact (mem_inter.mp hp).2
  have sub' : S ⊆ ({p a,p b} : Finset α) := by
    intro z hz
    obtain ⟨s,hs,rfl⟩ := all z hz
    rw [← cut]
    refine mem_inter.mpr ⟨hz,(rep.trace_iff q' (mem_filter.mp hs).1).mpr ?_⟩
    exact between (hmin _ hs) (hmax _ hs) (common _ ha) (common _ hs) (common _ hb)
      (hit' _ ha (by simp)) (hit' _ hb (by simp))
  exact (card_le_card sub').trans ((card_insert_le _ _).trans (by simp))

theorem Represents.vc_two (rep : Represents ranges d p) (hd : 1 ≤ d) :
    (tests d p).vcDim = 2 := by
  let a : Label := (0,0,0)
  let b : Label := (d,0,0)
  have ha : a ∈ labels d := by simp [a]
  have hb : b ∈ labels d := by simp [b]
  have hne : p a ≠ p b := by
    intro e
    have h : (0:ℕ) = d := congrArg Prod.fst (rep.inj ha hb e)
    omega
  have sh : (tests d p).Shatters {p a,p b} := by
    intro S hS
    let u := if p a ∈ S then 0 else 1
    let w := if p b ∈ S then 0 else 1
    have h2 : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) (by omega)
    have hu : u < 2^d := by unfold u; split <;> omega
    have hw : w < 2^d := by unfold w; split <;> omega
    have hx : hit d (u,w) a ↔ p a ∈ S := by
      simp only [hit,a,pow_zero,Nat.div_one,Nat.mul_zero,Nat.sub_zero,Nat.div_eq_of_lt hw,and_true]
      unfold u a
      split <;> simp_all
    have hy : hit d (u,w) b ↔ p b ∈ S := by
      simp only [hit,b,pow_zero,Nat.div_one,Nat.mul_zero,Nat.sub_self,Nat.div_eq_of_lt hu,true_and]
      unfold w b
      split <;> simp_all
    refine ⟨_,mem_image.mpr ⟨(u,w),mem_cells.mpr ⟨hu,hw⟩,rfl⟩,?_⟩
    ext z
    by_cases hz : z ∈ ({p a,p b} : Finset α)
    · rw [mem_inter, and_iff_right hz]
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact (rep.trace_iff _ ha).trans hx
      · exact (rep.trace_iff _ hb).trans hy
    · simp [hz,show z ∉ S from fun h => hz (hS h)]
  exact le_antisymm rep.vc_upper (by simpa [hne] using sh.card_le_vcDim)

/-- 迹族确实由几何查询产生，且只断言这族有限查询具有低维数。 -/
theorem Represents.real_traces (rep : Represents ranges d p) :
    ∀ T ∈ tests d p, ∃ A, T = ((labels d).image p).filter (ranges A) := by
  intro T hT
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hT
  obtain ⟨A,h⟩ := rep q hq
  refine ⟨A,?_⟩
  ext z
  simp only [mem_filter,mem_image]
  constructor
  · rintro ⟨r,⟨hr,hh⟩,rfl⟩
    exact ⟨⟨r,hr,rfl⟩,(h r hr).mpr hh⟩
  · rintro ⟨⟨r,hr,rfl⟩,hh⟩
    exact ⟨r,⟨hr,(h r hr).mp hh⟩,rfl⟩

end
end EpsNets3D.BinaryGrid
