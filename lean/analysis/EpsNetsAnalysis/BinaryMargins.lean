module

public import EpsNetsAnalysis.BinaryScales

@[expose] public section

namespace EpsNets3D.BinaryGrid
noncomputable section
open scoped Classical
open Finset

def X (d : ℕ) (r : Label) := A d (corner d r).1 - σ (d-r.1)^3/4
def Y (d : ℕ) (r : Label) := B d (corner d r).2 * σ (d-r.1)^2

theorem X_range (d : ℕ) (r : Label) : 3/4 < X d r ∧ X d r < 2 := by
  unfold X
  have h := A_range d (corner d r).1
  have hs := σ_pos (d-r.1)
  constructor <;> linarith [σ_le (d-r.1),σ_cube (d-r.1),show 0 < σ (d-r.1)^3 by positivity]

theorem Y_pos (d : ℕ) (r : Label) : 0 < Y d r := by
  unfold Y
  have := B_pos d (corner d r).2
  have := σ_pos (d-r.1)
  positivity

private theorem x_sides {i j u s : ℕ} (hu : u < 2^(j+i)) (hs : s < 2^(j+i))
    (h0 : u/2^i * 2^i = u) :
    let Δ := A (j+i) s - (A (j+i) u - σ j ^ 3/4)
    (s/2^i = u/2^i → σ j ^ 3/4 ≤ Δ ∧ Δ ≤ σ j ^ 3/2) ∧
    (s/2^i ≠ u/2^i → Δ ≤ -(2*σ j ^ 2) ∨ 2*σ j ^ 2 ≤ Δ) := by
  dsimp only
  constructor
  · intro e
    have le : u ≤ s := h0 ▸ (show u/2^i * 2^i ≤ s by rw [← e]; exact Nat.div_mul_le_self _ _)
    have f := (A_tail i j s).2
    rw [e] at f
    constructor <;> linarith [A_mono le hs,(A_tail i j u).1,σ_decay j]
  · intro e
    have h := mul_le_mul_of_nonneg_left (σ_le j) (σ_pos j).le
    rcases lt_or_gt_of_ne e with hlt|hlt
    · left; linarith [A_gap hlt hu,σ_cube j,σ_pos j]
    · right; linarith [A_gap hlt hs,σ_pos j,show 0 < σ j ^ 3 by have := σ_pos j; positivity]

private theorem y_sides {i j w t : ℕ} (hw : w < 2^(i+j)) (ht : t < 2^(i+j))
    (h0 : w/2^j * 2^j = w) :
    let h := B (i+j) w * σ j ^ 2 / B (i+j) t
    (t/2^j = w/2^j → σ j ^ 3 ≤ h ∧ h ≤ σ j ^ 2) ∧
    (t/2^j ≠ w/2^j → 2 ≤ h ∨ h ≤ σ j ^ 5) := by
  dsimp only
  have ht' := B_pos (i+j) t
  have hp := σ_pos j
  constructor
  · intro e
    have le : w ≤ t := h0 ▸ (show w/2^j * 2^j ≤ t by rw [← e]; exact Nat.div_mul_le_self _ _)
    rw [le_div_iff₀ ht', div_le_iff₀ ht']
    constructor
    · linarith only [mul_le_mul_of_nonneg_right (B_close (i := i) e.symm)
        (sq_nonneg (σ j))]
    · linarith only [mul_le_mul_of_nonneg_right (B_mono le ht) (sq_nonneg (σ j))]
  · intro e
    rw [le_div_iff₀ ht', div_le_iff₀ ht']
    rcases lt_or_gt_of_ne e with hlt|hlt
    · left
      linarith only [B_gap hlt hw, mul_le_mul_of_nonneg_right (σ_le j)
        (show 0 ≤ σ j ^ 2 * B (i+j) w by have := B_pos (i+j) w; positivity), ht']
    · right
      linarith only [mul_le_mul_of_nonneg_right (B_gap hlt ht) (sq_nonneg (σ j))]

/-- 统一的严格内外余量。外点分为过高、过左、过右三种情形。 -/
theorem margins {d : ℕ} {r : Label} {q : Cell} (hr : r ∈ labels d) (hq : q ∈ cells d) :
    let Δ := A d q.1 - X d r
    let h := Y d r / B d q.2
    (hit d q r → 0 < Δ ∧ Δ ≤ h/2 ∧ 4*h < 1) ∧
    (¬ hit d q r → 2 ≤ h ∨ Δ ≤ -(2*h) ∨ 2*h ≤ Δ) := by
  let i := r.1
  let j := d-i
  let u := (corner d r).1
  let w := (corner d r).2
  obtain ⟨hi,ha,hb⟩ := mem_labels.mp hr
  obtain ⟨hu,hw⟩ := mem_cells.mp (corner_mem hr)
  obtain ⟨hs,ht⟩ := mem_cells.mp hq
  have hij : i+j = d := Nat.add_sub_of_le hi
  have hji : j+i = d := Nat.sub_add_cancel hi
  have ex : u/2^i = 2*r.2.1 := (corner_hit d r).1
  have ey : w/2^j = 2*r.2.2 := (corner_hit d r).2
  have xs := x_sides (j := j) (i := i) (u := u) (s := q.1) (by rwa [hji]) (by rwa [hji])
    (by rw [ex]; rfl)
  have ys := y_sides (i := i) (j := j) (w := w) (t := q.2) (by rwa [hij]) (by rwa [hij])
    (by rw [ey]; rfl)
  rw [hji] at xs
  rw [hij] at ys
  dsimp only at xs ys ⊢
  change (q.1/2^i = 2*r.2.1 ∧ q.2/2^j = 2*r.2.2 → _) ∧
    (¬ (q.1/2^i = 2*r.2.1 ∧ q.2/2^j = 2*r.2.2) → _)
  rw [← ex,← ey]
  let Δ := A d q.1 - (A d u - σ j ^ 3/4)
  let h := B d w * σ j ^ 2 / B d q.2
  have hp := σ_pos j
  have hc : 0 < σ j ^ 3 := by positivity
  have hs2 : σ j ^ 2 ≤ 1/16 := by nlinarith [σ_le j]
  have hs5 : σ j ^ 5 ≤ σ j ^ 3 / 16 := by
    linarith only [mul_le_mul_of_nonneg_right hs2 hc.le]
  have hs3 : σ j ^ 3 ≤ σ j ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right (σ_le j) (sq_nonneg (σ j)),sq_nonneg (σ j)]
  constructor
  · rintro ⟨a,b⟩
    change 0 < Δ ∧ Δ ≤ h/2 ∧ 4*h < 1
    have x : σ j ^ 3/4 ≤ Δ ∧ Δ ≤ σ j ^ 3/2 := xs.1 a
    have y : σ j ^ 3 ≤ h ∧ h ≤ σ j ^ 2 := ys.1 b
    constructor
    · linarith only [hc,x.1]
    constructor <;> linarith only [x.2,y.1,y.2,hs2]
  · intro miss
    change 2 ≤ h ∨ Δ ≤ -(2*h) ∨ 2*h ≤ Δ
    by_cases b : q.2/2^j = w/2^j
    · have y : h ≤ σ j ^ 2 := (ys.1 b).2
      have x : Δ ≤ -(2*σ j ^ 2) ∨ 2*σ j ^ 2 ≤ Δ := xs.2 (fun a => miss ⟨a,b⟩)
      rcases x with x|x
      · right; left; linarith only [x,y]
      · right; right; linarith only [x,y]
    · have y : 2 ≤ h ∨ h ≤ σ j ^ 5 := ys.2 b
      rcases y with y|y
      · exact Or.inl y
      by_cases a : q.1/2^i = u/2^i
      · have x : σ j ^ 3/4 ≤ Δ := (xs.1 a).1
        right; right; linarith only [x,y,hs5,hc]
      · have x : Δ ≤ -(2*σ j ^ 2) ∨ 2*σ j ^ 2 ≤ Δ := xs.2 a
        rcases x with x|x
        · right; left; linarith only [x,y,hs5,hs3,hc]
        · right; right; linarith only [x,y,hs5,hs3,hc]

end
end EpsNets3D.BinaryGrid
