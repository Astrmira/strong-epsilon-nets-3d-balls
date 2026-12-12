module

public import EpsNetsAnalysis.NetDefinitions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace EpsNets3D.BinaryGrid
noncomputable section
open scoped Classical
open Finset

def lg (x : ℝ) := Real.log x / Real.log 2

theorem lg_pow (n : ℕ) : lg (2^n) = (n:ℝ) := by
  unfold lg
  rw [Real.log_pow,mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

theorem lg_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

/-- 标签记录层号和两个偶数块号的一半。单位格是查询，标签才是可选点。 -/
abbrev Label := ℕ × ℕ × ℕ
abbrev Cell := ℕ × ℕ

def labels (d : ℕ) : Finset Label :=
  (range (d+1)).biUnion fun i =>
    ((range (2^(d-i-1))) ×ˢ (range (2^(i-1)))).image (Prod.mk i)

def cells (d : ℕ) : Finset Cell := range (2^d) ×ˢ range (2^d)

def hit (d : ℕ) (q : Cell) (r : Label) : Prop :=
  q.1 / 2^r.1 = 2*r.2.1 ∧ q.2 / 2^(d-r.1) = 2*r.2.2

@[simp] theorem mem_cells {d : ℕ} {q : Cell} :
    q ∈ cells d ↔ q.1 < 2^d ∧ q.2 < 2^d := by simp [cells]

@[simp] theorem mem_labels {d : ℕ} {r : Label} :
    r ∈ labels d ↔ r.1 ≤ d ∧ r.2.1 < 2^(d-r.1-1) ∧ r.2.2 < 2^(r.1-1) := by
  obtain ⟨i,a,b⟩ := r
  simp [labels, and_assoc, and_comm, and_left_comm]

theorem labels_card {d : ℕ} (hd : 1 ≤ d) : 4 * (labels d).card = (d+3)*2^d := by
  unfold labels
  rw [card_biUnion]
  · have inj (i : ℕ) : Function.Injective (Prod.mk (β := ℕ × ℕ) i) := fun _ _ h => (Prod.mk.inj h).2
    simp only [card_image_of_injective _ (inj _), card_product, card_range, Finset.mul_sum]
    have e : ∀ i ∈ range (d+1), 4 * (2^(d-i-1) * 2^(i-1)) =
        (2:ℕ)^d + (if i = 0 then 2^d else 0) + (if i = d then 2^d else 0) := by
      intro i hi
      rw [mem_range] at hi
      rw [← pow_add, show (4:ℕ) = 2^2 by decide, ← pow_add]
      split_ifs <;> first | omega | (rw [show 2+(d-i-1+(i-1)) = d by omega]; omega) | (rw [show 2+(d-i-1+(i-1)) = d+1 by omega, pow_succ]; omega)
    rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib]
    simp
    ring
  · intro i _ j _ hne
    rw [Function.onFun, disjoint_left]
    intro r hi hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,e⟩ := mem_image.mp hj
    exact hne (Prod.mk.inj e).1.symm

private def bit (S : Finset Label) (i a b e : ℕ) : ℕ :=
  if (i,a,b) ∈ S then 1-e else e

private theorem bit_le (S : Finset Label) (i a b e : ℕ) (he : e ≤ 1) :
    bit S i a b e ≤ 1 := by unfold bit; split <;> omega

private def chosen (S : Finset Label) (i a b : ℕ) : Prop :=
  b%2 = bit S i (a/2) (b/2) (a%2)

private theorem choose_left (S : Finset Label) (i a b : ℕ) :
    ∃ z < 2, chosen S i (2*a+z) b := by
  let z := bit S i a (b/2) (b%2)
  have hz : z ≤ 1 := bit_le _ _ _ _ _ (by omega)
  refine ⟨z,by omega,?_⟩
  unfold chosen
  rw [show (2*a+z)/2 = a by omega, show (2*a+z)%2 = z by omega]
  unfold z bit
  split <;> omega

private def row (S : Finset Label) (u : ℕ) : ℕ :=
  2*u + bit S 0 u 0 0

private def col (S : Finset Label) (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => 2 * col S u i + bit S (i+1) (row S u / 2^(i+1) / 2) (col S u i)
      (row S u / 2^(i+1) % 2)

private theorem col_parent (S : Finset Label) (u i : ℕ) :
    col S u (i+1) / 2 = col S u i := by
  rw [col]
  have := bit_le S (i+1) (row S u / 2^(i+1) / 2) (col S u i)
      (row S u / 2^(i+1) % 2) (by omega)
  omega

private theorem col_ancestor (S : Finset Label) (u i j : ℕ) :
    col S u (i+j) / 2^j = col S u i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, pow_succ', ← Nat.div_div_eq_div_mul, col_parent, ih]

private theorem path_chosen (S : Finset Label) (u i : ℕ) :
    chosen S i (row S u / 2^i) (col S u i) := by
  cases i with
  | zero =>
    simp only [chosen, col, row, pow_zero, Nat.div_one, Nat.zero_div, Nat.zero_mod]
    have := bit_le S 0 u 0 0 (by decide)
    rw [show (2*u+bit S 0 u 0 0)/2 = u by omega,
        show (2*u+bit S 0 u 0 0)%2 = bit S 0 u 0 0 by omega]
    unfold bit
    split <;> decide
  | succ i =>
    unfold chosen
    rw [col_parent, col]
    have := bit_le S (i+1) (row S u / 2^(i+1) / 2) (col S u i)
        (row S u / 2^(i+1) % 2) (by omega)
    omega

private theorem path_onto {d : ℕ} (hd : 1 ≤ d) (S : Finset Label)
    (i a b : ℕ) (hi : i ≤ d) (ha : a < 2^(d-i)) (hb : b < 2^i)
    (hc : chosen S i a b) :
    ∃ u < 2^(d-1), row S u / 2^i = a ∧ col S u i = b := by
  induction i generalizing a b with
  | zero =>
    simp only [pow_zero, Nat.sub_zero] at ha hb
    have eb : b = 0 := by omega
    subst b
    rw [show d = d-1+1 by omega, pow_succ] at ha
    refine ⟨a/2,by omega,?_,rfl⟩
    simp only [chosen, Nat.zero_mod, Nat.zero_div] at hc
    simp only [row,pow_zero,Nat.div_one]
    unfold bit at *
    split at hc <;> simp_all <;> omega
  | succ i ih =>
    obtain ⟨z,hz,hc'⟩ := choose_left S i a (b/2)
    have h : d-i = d-(i+1)+1 := by omega
    rw [pow_succ] at hb
    obtain ⟨u,hu,ea,eb⟩ := ih (2*a+z) (b/2) (by omega)
      (by rw [h,pow_succ]; omega) (by omega) hc'
    have ra : row S u / 2^(i+1) = a := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ea]; omega
    refine ⟨u, hu, ra, ?_⟩
    unfold chosen at hc
    rw [col, ra, eb, ← hc]
    omega

private theorem even_lt {a k : ℕ} (ha : a < 2^(k-1)) : 2*a < 2^k := by
  cases k with
  | zero => simp at *; omega
  | succ k => simp only [Nat.add_sub_cancel] at ha; rw [pow_succ]; omega

private def path (S : Finset Label) (d u : ℕ) : Cell := (row S u, col S u d)

private theorem path_valid {d : ℕ} (hd : 1 ≤ d) (S : Finset Label) {u : ℕ}
    (hu : u < 2^(d-1)) : path S d u ∈ cells d := by
  rw [mem_cells]
  constructor
  · change row S u < _
    unfold row
    have := bit_le S 0 u 0 0 (by decide)
    rw [show d = d-1+1 by omega, pow_succ]; omega
  · change col S u d < _
    have h := col_ancestor S u 0 d
    simp only [zero_add, col] at h
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^d)).mp (show _ < 1 by omega) |>.trans_le
      (by simp)

private theorem path_hit (S : Finset Label) {d u i a b : ℕ} (hi : i ≤ d) :
    hit d (path S d u) (i,a,b) ↔ row S u / 2^i = 2*a ∧ col S u i = 2*b := by
  have h := col_ancestor S u i (d-i)
  rw [Nat.add_sub_of_le hi] at h
  simp only [hit, path, h]

theorem paths_cover {d : ℕ} (hd : 1 ≤ d) (S : Finset Label) :
    ∃ Q : Finset Cell, Q ⊆ cells d ∧ Q.card ≤ 2^(d-1) ∧
      (∀ q ∈ Q, ∀ r ∈ labels d, hit d q r → r ∉ S) ∧
      ∀ r ∈ labels d, r ∉ S → ∃ q ∈ Q, hit d q r := by
  refine ⟨(range (2^(d-1))).image (path S d), ?_, card_image_le.trans (by simp), ?_, ?_⟩
  · intro q hq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    exact path_valid hd S (mem_range.mp hu)
  · rintro q hq ⟨i,a,b⟩ hr hh hs
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    obtain ⟨e,f⟩ := (path_hit S (mem_labels.mp hr).1).mp hh
    have hc := path_chosen S u i
    rw [e, f] at hc
    simp [chosen, bit, hs] at hc
  · rintro ⟨i,a,b⟩ hr hs
    obtain ⟨hi,ha,hb⟩ := mem_labels.mp hr
    obtain ⟨u,hu,e,f⟩ := path_onto hd S i (2*a) (2*b) hi (even_lt ha) (even_lt hb)
      (by simp [chosen,bit,hs])
    exact ⟨_,mem_image.mpr ⟨u,mem_range.mpr hu,rfl⟩,(path_hit S hi).mpr ⟨e,f⟩⟩

def corner (d : ℕ) (r : Label) : Cell :=
  (2*r.2.1*2^r.1, 2*r.2.2*2^(d-r.1))

theorem corner_mem {d : ℕ} {r : Label} (hr : r ∈ labels d) :
    corner d r ∈ cells d := by
  obtain ⟨hi,ha,hb⟩ := mem_labels.mp hr
  rw [mem_cells]
  unfold corner
  constructor
  · exact (Nat.mul_lt_mul_of_pos_right (even_lt ha) (by positivity : 0 < 2^r.1)).trans_eq
      (by rw [← pow_add,Nat.sub_add_cancel hi])
  · exact (Nat.mul_lt_mul_of_pos_right (even_lt hb) (by positivity : 0 < 2^(d-r.1))).trans_eq
      (by rw [← pow_add,Nat.add_sub_of_le hi])

theorem corner_hit (d : ℕ) (r : Label) : hit d (corner d r) r := by
  simp [hit,corner]

private theorem distinguish {d : ℕ} {r s : Label} (hs : s ∈ labels d)
    (sub : ∀ q ∈ cells d, hit d q s → hit d q r) : s.1 ≤ r.1 := by
  by_contra! h
  let x := (corner d s).1
  let y := (corner d s).2
  have hh := corner_hit d s
  have hr : x / 2^r.1 = 2*r.2.1 := (sub _ (corner_mem hs) hh).1
  have hlt : 2^r.1 < (2:ℕ)^s.1 := pow_lt_pow_right₀ (by decide) h
  have he : (x+2^r.1) / 2^s.1 = 2*s.2.1 := by
    change (2*s.2.1 * 2^s.1 + 2^r.1) / 2^s.1 = _
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
  have hq : (x+2^r.1,y) ∈ cells d := by
    obtain ⟨hi,ha,_⟩ := mem_labels.mp hs
    refine mem_cells.mpr ⟨?_,(mem_cells.mp (corner_mem hs)).2⟩
    change x+2^r.1 < _
    have e := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^s.1)).mp (he.trans_lt (even_lt ha))
    rwa [← pow_add,Nat.sub_add_cancel hi] at e
  have e : (x+2^r.1)/2^r.1 = 2*r.2.1 := (sub _ hq ⟨he,hh.2⟩).1
  rw [Nat.add_div_right _ (by positivity), hr] at e
  omega

theorem separated {d : ℕ} {r s : Label} (hr : r ∈ labels d) (hs : s ∈ labels d)
    (e : ∀ q ∈ cells d, hit d q r ↔ hit d q s) : r = s := by
  have hi := le_antisymm (distinguish hr (fun q hq => (e q hq).mp))
    (distinguish hs (fun q hq => (e q hq).mpr))
  obtain ⟨a,b⟩ := (e _ (corner_mem hr)).mp (corner_hit d r)
  rw [← hi, (corner_hit d r).1] at a
  rw [← hi, (corner_hit d r).2] at b
  exact Prod.ext hi (Prod.ext (by omega) (by omega))

/-- 只需有限格的查询有几何代表。连续族中其余查询不影响此下界。 -/
def Represents {α ρ : Type} (ranges : ρ → α → Prop) (d : ℕ) (p : Label → α) : Prop :=
  ∀ q ∈ cells d, ∃ A, ∀ r ∈ labels d, ranges A (p r) ↔ hit d q r

variable {α ρ : Type} {ranges : ρ → α → Prop} {d : ℕ} {p : Label → α}

theorem Represents.inj (rep : Represents ranges d p) : Set.InjOn p ↑(labels d) := by
  intro r hr s hs e
  apply separated hr hs
  intro q hq
  obtain ⟨A,h⟩ := rep q hq
  rw [← h r hr, ← h s hs, e]

theorem Represents.bound (rep : Represents ranges d p) (hd : 1 ≤ d)
    {ε : ℝ} (he : 0 ≤ ε) (N : Finset α) (hN : StrongNet ranges ε ((labels d).image p) N) :
    ((labels d).card : ℝ) * (1 - ε * (2:ℝ)^(d-1)) ≤ N.card := by
  let P := (labels d).image p
  let S := (labels d).filter fun r => p r ∈ N
  let trace := fun q => ((labels d).filter (hit d q)).image p
  have hc : P.card = (labels d).card := card_image_of_injOn rep.inj
  obtain ⟨Q,hQ,hcQ,avoid,cover⟩ := paths_cover hd S
  have small : ∀ q ∈ Q, ((trace q).card : ℝ) ≤ ε * P.card := by
    intro q hq
    obtain ⟨A,h⟩ := rep q (hQ hq)
    have et : trace q = P.filter (ranges A) := by
      ext z
      simp only [trace,P,mem_filter,mem_image]
      constructor
      · rintro ⟨r,⟨hr,hh⟩,rfl⟩
        exact ⟨⟨r,hr,rfl⟩,(h r hr).mpr hh⟩
      · rintro ⟨⟨r,hr,rfl⟩,hh⟩
        exact ⟨r,⟨hr,(h r hr).mp hh⟩,rfl⟩
    rw [et]
    by_contra! hbig
    obtain ⟨z,hz,ha⟩ := hN.2 A hbig
    obtain ⟨r,hr,rfl⟩ := mem_image.mp (hN.1 hz)
    exact avoid q hq r hr ((h r hr).mp ha) (mem_filter.mpr ⟨hr,hz⟩)
  have sub : P ⊆ N ∪ Q.biUnion trace := by
    intro z hz
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
    by_cases hn : p r ∈ N
    · exact mem_union_left _ hn
    obtain ⟨q,hq,hh⟩ := cover r hr (fun e => hn (mem_filter.mp e).2)
    exact mem_union_right _ (mem_biUnion.mpr ⟨q,hq,mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,hh⟩,rfl⟩⟩)
  have sumle : (P.card : ℝ) ≤ N.card + ∑ q ∈ Q, ((trace q).card : ℝ) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le (s := Q) (t := trace)) _))
  have bound := sumle.trans (add_le_add_right (sum_le_sum small) _)
  rw [sum_const,nsmul_eq_mul] at bound
  have nonneg : 0 ≤ ε * P.card := by positivity
  have hq : (Q.card : ℝ) ≤ 2^(d-1) := by exact_mod_cast hcQ
  have h := bound.trans (add_le_add_right (mul_le_mul_of_nonneg_right hq nonneg) _)
  rw [hc] at h
  linarith

/-- 用实对数写成以二为底的下界。 -/
def logBound (ε : ℝ) := Real.log (1/ε) / Real.log 2 / (9*ε)

theorem choose_depth {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/2) :
    ∃ d : ℕ, 1 ≤ d ∧ 2/3 ≤ ε * 2^d ∧ ε * 2^d ≤ 4/3 ∧
      logBound ε ≤ ((labels d).card : ℝ) * (1 - ε * (2:ℝ)^(d-1)) := by
  obtain ⟨m,lo,hi⟩ := exists_nat_pow_near (x := 2/(3*ε)) (y := (2:ℝ))
    ((le_div_iff₀ (by positivity)).mpr (by linarith)) (by norm_num)
  rw [le_div_iff₀ (by positivity)] at lo
  rw [div_lt_iff₀ (by positivity)] at hi
  let d := m+1
  have hd : 1 ≤ d := Nat.succ_pos _
  have h1 : 2/3 ≤ ε * 2^d := by dsimp [d]; linarith
  have h2 : ε * 2^d ≤ 4/3 := by dsimp [d]; rw [pow_succ]; linarith
  refine ⟨d,hd,h1,h2,?_⟩
  have hl : Real.log (1/ε) / Real.log 2 ≤ (d:ℝ)+3 := by
    have hle : 1/ε ≤ (2:ℝ)^(d+1) := by
      rw [div_le_iff₀ he,pow_succ]
      linarith
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_pow, Nat.cast_add,Nat.cast_one] at hlog
    exact ((div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hlog).trans (by linarith)
  have hc : 4 * ((labels d).card : ℝ) = (d+3 : ℝ)*2^d := by exact_mod_cast labels_card hd
  have ht : 4/9 ≤ ε*2^d*(1-ε*2^d/2) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have hp : (2:ℝ)^(d-1) = 2^d/2 := by
    rw [eq_div_iff (by norm_num), ← pow_succ, Nat.sub_add_cancel hd]
  unfold logBound
  rw [div_le_iff₀ (by positivity),hp]
  apply hl.trans
  rw [show ((labels d).card : ℝ) = (d+3 : ℝ)*2^d/4 by linarith only [hc]]
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (d:ℝ)+3)]

theorem Represents.lower (rep : Represents ranges d p) (hd : 1 ≤ d)
    {ε : ℝ} (he : 0 < ε)
    (hb : logBound ε ≤ ((labels d).card : ℝ) * (1 - ε * (2:ℝ)^(d-1))) :
    ((labels d).image p).Nonempty ∧
    ∀ N, StrongNet ranges ε ((labels d).image p) N → logBound ε ≤ N.card := by
  refine ⟨?_,fun N hN => hb.trans (rep.bound hd he.le N hN)⟩
  exact ⟨p (0,0,0),mem_image.mpr ⟨_,mem_labels.mpr (by simp),rfl⟩⟩

end
end EpsNets3D.BinaryGrid
