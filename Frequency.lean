import Pattern

/-! Counting the one missed residue class of a periodic packing in the actual
half-open windows. Horizontal rows avoid any appeal to a density theorem. -/

noncomputable section
namespace Honey.Block
open Real Set Filter
open scoped Classical Topology

/-- The fraction of distinct vertices covered in the prescribed window. -/
def ratio (C : Set ℂ) (n : ℕ) : ℝ :=
  ((covered C n).card:ℝ) / ((rectangle n).card:ℝ)

/-- Upper limiting fractions for the admissible sets of centres. -/
def rates : Set ℝ :=
  {r | ∃ C : Set ℂ, C.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1)) ∧
    limsup (ratio C) atTop = r}

/-- Optimal upper limiting fraction at spacing 2/√39. -/
def alpha : ℝ := sSup rates

private def gaps (n : ℕ) :=
  (window n).filter fun p => (7*p.1-5*p.2)%39 = 13

-- In row j, the allowed horizontal integer coordinates begin at a = ⌈j/2⌉.
-- The omitted class has i ≡ 13 + 23j (mod 39), and therefore i + j ≡ 1 (mod 3).
private theorem mem_gaps {i j : ℤ} {n : ℕ} :
    (i,j) ∈ gaps n ↔
      0 ≤ j ∧ j < 2*(n:ℤ) ∧ 0 ≤ i - (j+1)/2 ∧ i - (j+1)/2 < 3*(n:ℤ) ∧
      (i - (j+1)/2)%39 = (13 + 23*j - (j+1)/2)%39 := by
  simp only [gaps, Finset.mem_filter, mem_window_int, vertex]
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨⟨-, a, b, c, d⟩, e⟩
    refine ⟨c, d, by omega, by omega, ?_⟩
    refine ⟨28*((7*i-5*j)/39) - 5*i + 3*j + 9, ?_⟩
    linarith [Int.emod_add_mul_ediv (7*i-5*j) 39]
  · rintro ⟨c, d, a, b, k, hk⟩
    have hi : i = 13 + 23*j + 39*k := by linarith
    have hv : i+j = 1 + 3*(4+8*j+13*k) := by linarith
    have hr : 7*i-5*j = 13 + 39*(7*k+4*j+2) := by linarith
    exact ⟨⟨by rw [hv]; omega, by omega, by omega, c, d⟩, by rw [hr]; omega⟩

private def blocks (n m : ℕ) :=
  (Finset.Ico (0:ℤ) (m:ℤ)) ×ˢ Finset.Ico (0:ℤ) (2*(n:ℤ))

private theorem blocks_card (n m : ℕ) : (blocks n m).card = m * (2*n) := by
  rw [blocks, Finset.card_product, Int.card_Ico, Int.card_Ico]
  congr 1

-- One omitted vertex per complete run of 39 horizontal indices, with at
-- most one more in the final (possibly empty) run of each of the 2n rows.
private theorem gaps_bounds (n : ℕ) :
    n/13 * (2*n) ≤ (gaps n).card ∧ (gaps n).card ≤ ((n+12)/13) * (2*n) := by
  constructor
  · let f := fun p : ZPt =>
      ((p.2+1)/2 + (13 + 23*p.2 - (p.2+1)/2)%39 + 39*p.1, p.2)
    rw [← blocks_card]
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨k,j⟩ h
      simp only [blocks, Finset.mem_coe, Finset.mem_product, Finset.mem_Ico] at h
      simp only [f, Finset.mem_coe, mem_gaps]
      refine ⟨h.2.1, h.2.2, by omega, by omega, ?_⟩
      simp [add_assoc,add_comm,Int.add_emod]
    · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h,rfl⟩ := he
      congr 1
      omega
  · let g := fun p : ZPt => ((p.1 - (p.2+1)/2)/39, p.2)
    rw [← blocks_card]
    apply Finset.card_le_card_of_injOn g
    · rintro ⟨i,j⟩ h
      simp only [Finset.mem_coe, mem_gaps] at h
      simp only [g, blocks, Finset.mem_coe, Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, h.1, h.2.1⟩
    · rintro ⟨i,j⟩ hi ⟨k,l⟩ hk he
      simp only [g, Prod.mk.injEq] at he
      obtain ⟨h,rfl⟩ := he
      simp only [Finset.mem_coe, mem_gaps] at hi hk
      congr 1
      omega

private theorem partition_card (n : ℕ) :
    (covered Pattern.centres n).card + (gaps n).card = 4*n^2 := by
  let P : ZPt → Prop := fun p => located p ∈ ⋃ c ∈ Pattern.centres, Metric.closedBall c 1
  have he : gaps n = (window n).filter (fun p => ¬ P p) := by
    apply Finset.filter_congr
    intro p hp
    simp only [P, Pattern.covered_iff p (mem_window_int.mp hp).1, ne_eq, not_not]
  rw [he, covered_card, ← window_size]
  exact Finset.card_filter_add_card_filter_not P

/-- Finite-size error in the missed count. Here (n+12)/13 denotes natural-number
division, so this upper bound uses the ceiling of n/13. -/
theorem periodic_count (n : ℕ) :
    n/13 * (2*n) ≤ 4*n^2 - (covered Pattern.centres n).card ∧
    4*n^2 - (covered Pattern.centres n).card ≤ ((n+12)/13) * (2*n) := by
  rw [← partition_card, Nat.add_sub_cancel_left]
  exact gaps_bounds n

/-- The proportion is exact for a window with a positive multiple of 13 periods. -/
theorem periodic_exact (m : ℕ) (hm : 0 < m) :
    ratio Pattern.centres (13*m) = 25/26 := by
  have h := gaps_bounds (13*m)
  rw [show 13*m/13 = m by omega, show (13*m+12)/13 = m by omega] at h
  have hcard := partition_card (13*m)
  rw [le_antisymm h.2 h.1] at hcard
  have he : ((covered Pattern.centres (13*m)).card:ℝ) + (m:ℝ)*(2*(13*m)) =
      4*(13*(m:ℝ))^2 := by exact_mod_cast hcard
  rw [ratio, rectangle_card]
  push_cast
  field_simp
  linarith

/-- A uniform estimate for the proportion in arbitrary windows. -/
theorem periodic_error (n : ℕ) (hn : 0 < n) :
    |ratio Pattern.centres n - 25/26| ≤ 1/(2*(n:ℝ)) := by
  obtain ⟨hs,ht⟩ := gaps_bounds n
  have hlo : n ≤ 13 * (n/13) + 13 := by omega
  have hhi : 13 * ((n+12)/13) ≤ n + 13 := by omega
  have lo : 2*n^2 ≤ 13*(gaps n).card + 26*n := by
    nlinarith only [Nat.mul_le_mul_right (2*n) hlo, hs]
  have hi : 13*(gaps n).card ≤ 2*n^2 + 26*n := by
    nlinarith only [Nat.mul_le_mul_right (2*n) hhi, ht]
  have lo' : 2*(n:ℝ)^2 ≤ 13*((gaps n).card:ℝ) + 26*n := by exact_mod_cast lo
  have hi' : 13*((gaps n).card:ℝ) ≤ 2*(n:ℝ)^2 + 26*n := by exact_mod_cast hi
  have sum : ((covered Pattern.centres n).card:ℝ) + ((gaps n).card:ℝ) = 4*(n:ℝ)^2 := by
    exact_mod_cast partition_card n
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  rw [ratio, rectangle_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, abs_le]
  constructor <;> field_simp <;> linarith only [lo',hi',sum]

/-- The specified periodic packing has a genuine limit in the geometric windows. -/
theorem periodic_limit : Tendsto (ratio Pattern.centres) atTop (𝓝 (25/26)) := by
  have err : Tendsto (fun n : ℕ => 1/(2*(n:ℝ))) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [err.eventually (gt_mem_nhds hε), eventually_gt_atTop (0:ℕ)] with n he hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (periodic_error n hn) he

theorem periodic_rate : (25/26:ℝ) ∈ rates :=
  ⟨Pattern.centres, Pattern.packing, periodic_limit.limsup_eq⟩

theorem rates_nonempty : rates.Nonempty := ⟨_,periodic_rate⟩

theorem rates_bounded : BddAbove rates := by
  refine ⟨1, ?_⟩
  rintro _ ⟨C, -, rfl⟩
  apply limsup_le_of_le (isCoboundedUnder_le_of_le (atTop : Filter ℕ) (x := (0:ℝ))
    (by intro n; unfold ratio; positivity))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h : (covered C n).card ≤ (rectangle n).card := Finset.card_filter_le _ _
  have pos : (0:ℝ) < (rectangle n).card := by rw [rectangle_card]; positivity
  exact (div_le_one pos).mpr (by exact_mod_cast h)

/-- The lower bound on the optimum follows from the explicit packing. -/
theorem alpha_lower : 25/26 ≤ alpha := le_csSup rates_bounded periodic_rate


/-- Uniformity of the rectangle estimate passes to the supremum over packings. -/
theorem alpha_upper : alpha ≤ 75*√3/131 := by
  apply csSup_le rates_nonempty
  rintro _ ⟨C,h,rfl⟩
  exact (rectangle_bound C h).2.1

/-- The two quantitative estimates for the optimal covered proportion. -/
theorem alpha_bounds : 25/26 ≤ alpha ∧ alpha ≤ 75*√3/131 ∧ 75*√3/131 < 1 :=
  ⟨alpha_lower,alpha_upper,(rectangle_bound Pattern.centres Pattern.packing).2.2⟩

end Honey.Block
end
