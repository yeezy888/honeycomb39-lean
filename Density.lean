import Honeycomb39

/-! Quantitative extension to arbitrary rectangular blocks of periods.
The finite endpoint proof uses the same area coefficient. -/
noncomputable section
namespace Honey.Block
open MeasureTheory Real Set Filter
open scoped ENNReal Topology

def indices (n : ℕ) := (Finset.Ico (0:ℤ) (2*(n:ℤ))) ×ˢ (Finset.Ico (0:ℤ) (2*(n:ℤ)))
def window (n : ℕ) := (indices n).image rowPoint

theorem window_size (n : ℕ) : (window n).card = 4*n^2 := by
  have inj : Function.Injective rowPoint := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    simp only [rowPoint,Prod.mk.injEq] at he
    obtain ⟨h,rfl⟩ := he
    split_ifs at h <;> congr 1 <;> omega
  rw [window,Finset.card_image_of_injective _ inj,indices,Finset.card_product,
      Int.card_Ico]
  rw [show (2*(n:ℤ)-0).toNat = 2*n by omega]
  ring

theorem window_coords {n : ℕ} {p : ZPt} (hp : p ∈ window n) :
    vertex p ∧ (0 ≤ (pt p).re ∧ (pt p).re ≤ 3*(n:ℝ)) ∧
      (0 ≤ (pt p).im ∧ (pt p).im ≤ (n:ℝ) * √3) := by
  obtain ⟨⟨i,j⟩,hm,rfl⟩ := Finset.mem_image.mp hp
  simp only [indices,Finset.mem_product,Finset.mem_Ico] at hm
  have b : 0 ≤ 2*(rowPoint (i,j)).1-j ∧ 2*(rowPoint (i,j)).1-j ≤ 6*n := by
    dsimp [rowPoint]
    split_ifs <;> omega
  have b' : 0 ≤ 2*((rowPoint (i,j)).1:ℝ)-j ∧ 2*((rowPoint (i,j)).1:ℝ)-j ≤ 6*n := by
    exact_mod_cast b
  have jl : (0:ℝ) ≤ j := by exact_mod_cast hm.2.1
  have ju : (j:ℝ) < 2*(n:ℝ) := by exact_mod_cast hm.2.2
  refine ⟨?_,?_,?_⟩
  · unfold vertex
    dsimp [rowPoint]
    split_ifs <;> omega
  · change 0 ≤ ((rowPoint (i,j)).1:ℝ)-j/2 ∧ ((rowPoint (i,j)).1:ℝ)-j/2 ≤ 3*(n:ℝ)
    constructor <;> linarith [b'.1,b'.2]
  · change 0 ≤ √3*(j:ℝ)/2 ∧ √3*(j:ℝ)/2 ≤ (n:ℝ) * √3
    constructor
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_left ju.le sqrt3pos.le]

def outerRect (n : ℕ) : Set (ℝ × ℝ) := Icc (-7) (3*(n:ℝ)+7) ×ˢ Icc (-7) ((n:ℝ) * √3 + 7)

private theorem rect_size (n : ℕ) :
    volume (Complex.measurableEquivRealProd ⁻¹' outerRect n) =
      ENNReal.ofReal ((3*(n:ℝ)+14) * ((n:ℝ) * √3 + 14)) := by
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
        (show MeasurableSet (outerRect n) from measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  change (volume.prod volume) (outerRect n) = _
  rw [outerRect,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,← ENNReal.ofReal_mul (by linarith [Nat.cast_nonneg (α:=ℝ) n])]
  congr 1
  ring

private theorem rect_inside {n : ℕ} {z c : ℂ} {p : ZPt} (hp : p ∈ window n)
    (hc : dist (pt p) c ^ 2 ≤ 39/4) (hz : dist z c < 3.56) :
    z ∈ Complex.measurableEquivRealProd ⁻¹' outerRect n := by
  obtain ⟨_,⟨a,b⟩,⟨f,g⟩⟩ := window_coords hp
  have hu : dist (pt p) c < 3.2 := by nlinarith
  have h : ‖z - pt p‖ < 7 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right z (pt p) c]
  have h₁ := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h)
  have h₂ := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt h)
  rw [Complex.sub_re] at h₁
  rw [Complex.sub_im] at h₂
  change (-7 ≤ z.re ∧ z.re ≤ (3*(n:ℝ)+7)) ∧ (-7 ≤ z.im ∧ z.im ≤ (n:ℝ) * √3 + 7)
  constructor <;> constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

/-- Area estimate for a rectangle of arbitrary size. The chosen centres are
indexed by vertices, and several vertices may choose the same centre. -/
theorem window_capacity {n : ℕ} {W : Finset ZPt} (hw : W ⊆ window n) (f : ZPt → ℂ)
    (inside : ∀ p ∈ W, dist (pt p) (f p) ^ 2 ≤ 39/4)
    (sep : packed (W.image f)) : 1.31 * (W.card:ℝ) ≤ (3*(n:ℝ)+14) * ((n:ℝ)*√3+14) := by
  classical
  let S := W.image f
  let F := fun c => W.filter (fun p => f p = c)
  have h : Assignment S F := by
    refine ⟨sep,?_,?_⟩
    · intro c _ p hp
      obtain ⟨hm,e⟩ := Finset.mem_filter.mp hp
      rw [← e]
      exact ⟨(window_coords (hw hm)).1, inside p hm⟩
    · intro c _ d _ hne
      exact Finset.disjoint_left.mpr fun _ hp hq =>
        hne ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
  have cnt : ∑ c ∈ S, (F c).card = W.card := by
    rw [show F = fun c => W.filter (fun p => f p = c) from rfl,
      Finset.sum_card_fiberwise_eq_card_filter]
    exact congrArg Finset.card (Finset.filter_true_of_mem fun p hp => Finset.mem_image_of_mem f hp)
  have cnt' : ∑ c ∈ S, ((F c).card:ℝ) = W.card := by
    rw [← Nat.cast_sum,cnt]
  have sub : (⋃ c ∈ S, cell S c) ⊆ Complex.measurableEquivRealProd ⁻¹' outerRect n := by
    intro z hz
    obtain ⟨c,hc,hm⟩ := mem_iUnion₂.mp hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
    exact rect_inside (hw hp) (inside _ hp) (Metric.mem_ball.mp hm.1)
  have m := (packing_bound h).trans (measureReal_mono sub (by rw [rect_size]; finiteness))
  rw [cnt',Measure.real,rect_size,ENNReal.toReal_ofReal (by positivity)] at m
  exact m

private theorem centres {c d : ℂ}
    (h : Disjoint (interior (Metric.closedBall c 1)) (interior (Metric.closedBall d 1))) :
    2 ≤ dist c d := by
  rw [interior_closedBall _ one_ne_zero, interior_closedBall _ one_ne_zero] at h
  by_contra! e
  have hl : midpoint ℝ c d ∈ Metric.ball c 1 := by
    rw [Metric.mem_ball, dist_midpoint_left]
    norm_num; linarith
  have hr : midpoint ℝ c d ∈ Metric.ball d 1 := by
    rw [Metric.mem_ball, dist_midpoint_right]
    norm_num; linarith
  exact Set.disjoint_left.mp h hl hr



private theorem scale_dist (z w : ℂ) :
    4 * dist (z / (scale:ℂ)) (w / (scale:ℂ)) ^ 2 = 39 * dist z w ^ 2 := by
  have hs : scale ^ 2 = 4 / 39 := by
    rw [scale, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hp : 0 < scale := by unfold scale; positivity
  rw [dist_eq_norm,dist_eq_norm,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,div_pow,hs]
  ring

/-- Uniform bound for any subset of the finite window covered by arbitrary disks. -/
theorem covered_bound {n : ℕ} (C : Set ℂ)
    (h : C.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1)))
    {W : Finset ZPt} (hw : W ⊆ window n)
    (e : ∀ p ∈ W, (scale:ℂ)*pt p ∈ ⋃ c ∈ C, Metric.closedBall c 1) :
    1.31 * (W.card:ℝ) ≤ (3*(n:ℝ)+14) * ((n:ℝ)*√3+14) := by
  classical
  have cover (p) (hp : p ∈ W) :
      ∃ c ∈ C, dist ((scale:ℂ)*pt p) c ≤ 1 := by
    obtain ⟨c,hc,hz⟩ := mem_iUnion₂.mp (e p hp)
    exact ⟨c,hc,Metric.mem_closedBall.mp hz⟩
  choose! f hf hd using cover
  let g := fun p => f p / (scale:ℂ)
  apply window_capacity hw g
  · intro p hp
    have hn : (scale:ℂ) ≠ 0 := by
      exact_mod_cast (show scale ≠ 0 by unfold scale; positivity)
    have v := scale_dist ((scale:ℂ)*pt p) (f p)
    rw [mul_div_cancel_left₀ _ hn] at v
    unfold g
    nlinarith [hd p hp, dist_nonneg (x:=(scale:ℂ)*pt p) (y:=f p)]
  · intro c hc d hd' hne
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hd'
    have ne : f p ≠ f q := by
      intro eq
      apply hne
      simp only [g,eq]
    have sep := centres (h (hf p hp) (hf q hq) ne)
    unfold g
    nlinarith [scale_dist (f p) (f q)]


open scoped Classical in
def count (C : Set ℂ) (n : ℕ) : ℕ :=
  ((window n).filter (fun p => (scale:ℂ)*pt p ∈ ⋃ c ∈ C, Metric.closedBall c 1)).card

theorem count_area (C : Set ℂ)
    (h : C.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1))) (n : ℕ) :
    1.31 * (count C n : ℝ) ≤ (3*(n:ℝ)+14) * ((n:ℝ)*√3+14) := by
  classical
  unfold count
  exact covered_bound C h (Finset.filter_subset _ _) (fun _ hp => (Finset.mem_filter.mp hp).2)

theorem density (C : Set ℂ)
    (h : C.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (count C n : ℝ) / (4*(n:ℝ)^2) < 75*√3/131 + ε := by
  have ht : Tendsto (fun n : ℕ => 14/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => (3+14/(n:ℝ))*(√3+14/(n:ℝ))/5.24)
      atTop (𝓝 (75*√3/131)) := by
    convert ((tendsto_const_nhds (x:=(3:ℝ)) |>.add ht).mul
      (tendsto_const_nhds (x:=√3) |>.add ht)).div_const 5.24 using 2
    ring
  filter_upwards [hu.eventually (gt_mem_nhds (show 75*√3/131 < 75*√3/131+ε by linarith)),
    eventually_gt_atTop (0:ℕ)] with n hm hn
  refine lt_of_le_of_lt ?_ hm
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  change (count C n:ℝ) / (4*(n:ℝ)^2) ≤ (3+14/(n:ℝ))*(√3+14/(n:ℝ))/5.24
  field_simp
  linarith [count_area C h n]

#print axioms Honey.Block.density
end Honey.Block
end
