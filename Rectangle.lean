import Density

/-! Identification of the indexed window with the half-open geometric
rectangle used in the paper. -/

noncomputable section
namespace Honey.Block
open Real Set

/-- Horizontal and vertical inequalities in integer coordinates. -/
theorem mem_window_int {n : ℕ} {p : ZPt} :
    p ∈ window n ↔ vertex p ∧ 0 ≤ 2*p.1-p.2 ∧ 2*p.1-p.2 < 6*(n:ℤ) ∧
      0 ≤ p.2 ∧ p.2 < 2*(n:ℤ) := by
  rcases p with ⟨i,j⟩
  simp only [window, indices, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, vertex]
  constructor
  · rintro ⟨⟨a,b⟩, hm, he⟩
    simp only [rowPoint, Prod.mk.injEq] at he
    split_ifs at he <;> omega
  · intro h
    let m := i - j/2 - 1
    refine ⟨(2*(m/3) + (if m%3 = 0 then 0 else 1), j), ?_, ?_⟩
    · dsimp [m]
      split_ifs <;> omega
    · simp only [rowPoint, Prod.mk.injEq, and_true, m]
      split_ifs <;> omega

/-- The same window in Cartesian coordinates, before scaling. -/
theorem mem_window {n : ℕ} {p : ZPt} :
    p ∈ window n ↔ vertex p ∧ (pt p).re ∈ Ico (0:ℝ) (3*n) ∧
      (pt p).im ∈ Ico (0:ℝ) (√3*n) := by
  rw [mem_window_int, mem_Ico, mem_Ico]
  have k : (0 ≤ 2*p.1-p.2 ∧ 2*p.1-p.2 < 6*(n:ℤ) ∧ 0 ≤ p.2 ∧ p.2 < 2*(n:ℤ)) ↔
      (0 ≤ 2*(p.1:ℝ)-p.2 ∧ 2*(p.1:ℝ)-p.2 < 6*n ∧ 0 ≤ (p.2:ℝ) ∧ (p.2:ℝ) < 2*n) := by
    norm_cast
  rw [k]
  apply and_congr_right
  intro _
  change _ ↔ (0 ≤ (p.1:ℝ)-p.2/2 ∧ (p.1:ℝ)-p.2/2 < 3*n) ∧
    0 ≤ √3*(p.2:ℝ)/2 ∧ √3*(p.2:ℝ)/2 < √3*n
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨by linarith,by linarith⟩, by positivity,
      by linarith [mul_lt_mul_of_pos_left d sqrt3pos]⟩
  · rintro ⟨⟨a,b⟩,c,d⟩
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ √3*(p.2:ℝ)) sqrt3pos
    · apply lt_of_mul_lt_mul_left _ sqrt3pos.le
      linarith

open Filter
open scoped Classical

def located (p : ZPt) : ℂ := (scale:ℂ) * pt p

private theorem nz : (scale:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by unfold scale; positivity)

theorem located_injective : Function.Injective located := by
  intro p q h
  have eq : pt p = pt q := mul_left_cancel₀ nz h
  have im := congrArg Complex.im eq
  have re := congrArg Complex.re eq
  change √3 * (p.2:ℝ) / 2 = √3 * (q.2:ℝ) / 2 at im
  change (p.1:ℝ) - p.2/2 = (q.1:ℝ) - q.2/2 at re
  have he := mul_left_cancel₀ sqrt3pos.ne' ((div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp im)
  have he' : (p.1:ℝ) = (q.1:ℝ) := by linarith
  exact Prod.ext (by exact_mod_cast he') (by exact_mod_cast he)

/-- This is W_n, as a finite set of points in the original plane. -/
def rectangle (n : ℕ) := (window n).image located

theorem mem_rectangle {n : ℕ} {z : ℂ} :
    z ∈ rectangle n ↔ z ∈ honeycomb scale ∧
      (z / (scale:ℂ)).re ∈ Ico (0:ℝ) (3*n) ∧
      (z / (scale:ℂ)).im ∈ Ico (0:ℝ) (√3*n) := by
  rw [rectangle, Finset.mem_image]
  constructor
  · rintro ⟨⟨i,j⟩, hp, rfl⟩
    obtain ⟨hv,hb⟩ := mem_window.mp hp
    unfold located
    rw [mul_div_cancel_left₀ _ nz]
    exact ⟨⟨i,j,hv, by rw [pt_eq]⟩, hb⟩
  · rintro ⟨⟨i,j,hv,rfl⟩, hb⟩
    rw [← pt_eq, mul_div_cancel_left₀ _ nz] at hb
    exact ⟨(i,j), mem_window.mpr ⟨hv,hb⟩, by unfold located; rw [pt_eq]⟩

theorem rectangle_card (n : ℕ) : (rectangle n).card = 4*n^2 := by
  rw [rectangle, Finset.card_image_of_injective _ located_injective, window_size]

/-- Count covered vertices in the half-open rectangle once each. -/
def covered (C : Set ℂ) (n : ℕ) :=
  (rectangle n).filter (fun z => z ∈ ⋃ c ∈ C, Metric.closedBall c 1)

theorem covered_card (C : Set ℂ) (n : ℕ) : (covered C n).card = count C n := by
  unfold covered rectangle
  rw [Finset.filter_image, Finset.card_image_of_injective _ located_injective]
  rfl

/-- Both bounds in Theorem 3, with a literal limsup and a strict comparison. -/
theorem rectangle_bound (C : Set ℂ)
    (h : C.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1))) :
    (∀ n : ℕ, 131/100 * ((covered C n).card:ℝ) ≤ (3*(n:ℝ)+14) * (√3*n+14)) ∧
    (limsup (fun n : ℕ => ((covered C n).card:ℝ) / ((rectangle n).card:ℝ)) atTop
        ≤ 75*√3/131) ∧ 75*√3/131 < 1 := by
  constructor
  · intro n
    rw [covered_card, mul_comm (√3)]
    convert count_area C h n using 2
    norm_num
  constructor
  · simp only [covered_card, rectangle_card, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    apply le_of_forall_pos_lt_add
    intro ε hε
    apply lt_of_le_of_lt (b := 75*√3/131 + ε/2)
    · exact limsup_le_of_le (isCoboundedUnder_le_of_le (atTop : Filter ℕ) (x := (0:ℝ))
        (by intro n; positivity))
        ((density C h (ε/2) (by positivity)).mono fun _ he => he.le)
    · linarith
  · nlinarith [sq3, sq_nonneg (75*√3-131)]

/-- Finite numerical consequence for the very same rectangle W_25000. -/
theorem rectangle_deficit (C : Set ℂ)
    (h : C.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1))) :
    19655208 + (covered C 25000).card ≤ (rectangle 25000).card := by
  have bound : ∀ k : ℕ, 131/100 * (k:ℝ) ≤ (3*(25000:ℝ)+14) * (√3*25000+14) →
      19655208 + k ≤ 4*25000^2 := by
    intro k hk
    have h3 : √3 < (1.7320508076:ℝ) := by nlinarith [sq3, sqrt3pos]
    have h0 : (k:ℝ) < 2480344793 := by linarith
    have h1 : k < 2480344793 := by exact_mod_cast h0
    omega
  rw [rectangle_card]
  apply bound
  have he := (rectangle_bound C h).1 25000
  simp only [Nat.cast_ofNat] at he
  exact he

/-- Finite numerical consequence for the smaller rectangle W_1514. -/
theorem small_deficit (C : Set ℂ)
    (h : C.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1))) :
    9 + (covered C 1514).card ≤ (rectangle 1514).card := by
  have bound : ∀ k : ℕ, 131/100 * (k:ℝ) ≤ (3*(1514:ℝ)+14) * (√3*1514+14) →
      9 + k ≤ 4*1514^2 := by
    intro k hk
    have h3 : √3 < (1.7320508076:ℝ) := by nlinarith [sq3, sqrt3pos]
    have h0 : (k:ℝ) < 9168776 := by linarith
    have h1 : k < 9168776 := by exact_mod_cast h0
    omega
  rw [rectangle_card]
  apply bound
  have he := (rectangle_bound C h).1 1514
  simp only [Nat.cast_ofNat] at he
  exact he

end Honey.Block
end
