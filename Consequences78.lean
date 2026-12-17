import Bounds78

/-! The complementary fraction and three examples in the same windows. -/
noncomputable section
namespace Honey.Refined
open Honey.Block Real Set Filter
open scoped Classical

/-- Distinct vertices left uncovered, with tangencies still counted as covered. -/
def omitted (C : Set ℂ) (n : ℕ) := rectangle n \ covered C n

lemma mem_omitted {C : Set ℂ} {n : ℕ} {z : ℂ} :
    z ∈ omitted C n ↔ z ∈ rectangle n ∧ ∀ c ∈ C, 1 < dist z c := by
  rw [omitted, Finset.mem_sdiff,covered,Finset.mem_filter]
  apply and_congr_right
  intro h
  simp [h,Metric.mem_closedBall]

/-- The uncovered proportion has lower limit at least 1/78. -/
theorem omitted_liminf (C : Set ℂ)
    (h : C.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1))) :
    1/78 ≤ liminf (fun n : ℕ => ((omitted C n).card:ℝ) / ((rectangle n).card:ℝ)) atTop := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  have sum (n) : ((omitted C n).card:ℝ) + ((covered C n).card:ℝ) = (rectangle n).card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card
      (show covered C n ⊆ rectangle n from Finset.filter_subset _ _)
  have low : (1:ℝ)/78 - ε/2 ≤
      liminf (fun n : ℕ => ((omitted C n).card:ℝ) / ((rectangle n).card:ℝ)) atTop := by
    refine le_liminf_of_le ?_ ?_
    · refine isCoboundedUnder_ge_of_eventually_le (atTop : Filter ℕ) (x := (1:ℝ)) ?_
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have pos : (0:ℝ) < (rectangle n).card := by rw [rectangle_card]; positivity
      apply (div_le_one pos).mpr
      linarith only [sum n, Nat.cast_nonneg (α:=ℝ) (covered C n).card]
    filter_upwards [eventually_gt_atTop (0:ℕ), density C h (ε/2) (by positivity)] with n hn he
    have s := sum n
    rw [covered_card,rectangle_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at s
    rw [rectangle_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have hm : ((omitted C n).card:ℝ)/(4*(n:ℝ)^2) + (count C n:ℝ)/(4*(n:ℝ)^2) = 1 := by
      rw [← add_div,s,div_self (by positivity)]
    linarith only [hm,he]
  linarith only [low,hε]

private theorem deficit_of_strict {C : Set ℂ} {n k a : ℕ}
    (h : C.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1)))
    (cut : (3*(n:ℝ)+14) * (√3*n+14) < (117*√3/154) * (k:ℝ))
    (left : a + k = 4*n^2 + 1) : a + (covered C n).card ≤ (rectangle n).card := by
  have lt := ((rectangle_bound C h).1 n).trans_lt cut
  have num : (covered C n).card < k := by
    have hb := lt_of_mul_lt_mul_left lt price_pos.le
    exact_mod_cast hb
  rw [rectangle_card]
  omega

/-- At least 789 of the four million vertices in W_1000 are missed. -/
theorem deficit_1000 (C : Set ℂ)
    (h : C.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1))) :
    789 + (covered C 1000).card ≤ (rectangle 1000).card := by
  apply deficit_of_strict (k:=3999212) h _ (by norm_num)
  have u : 1.7320508075 < √3 := by nlinarith [sq3,sqrt3pos]
  push_cast
  linarith only [u]

theorem deficit_1514 (C : Set ℂ)
    (h : C.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1))) :
    41179 + (covered C 1514).card ≤ (rectangle 1514).card := by
  apply deficit_of_strict (k:=9127606) h _ (by norm_num)
  have u : 1.7320508075 < √3 := by nlinarith [sq3,sqrt3pos]
  push_cast
  linarith only [u]

theorem deficit_25000 (C : Set ℂ)
    (h : C.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1))) :
    30792522 + (covered C 25000).card ≤ (rectangle 25000).card := by
  apply deficit_of_strict (k:=2469207479) h _ (by norm_num)
  have u : 1.7320508075 < √3 := by nlinarith [sq3,sqrt3pos]
  push_cast
  linarith only [u]

end Honey.Refined
end
