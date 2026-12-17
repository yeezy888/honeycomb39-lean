import Consequences78

/-!
# The normalization of Coins on a Honeycomb

Here the edges have length 1 and the coins have diameter √39. The window
is a half-open Cartesian rectangle in the *same* plane as the coins. We
identify counts and the supremum exactly with those for unit disks at
spacing 2/√39. In particular the change of scale is onto on packings.
-/

noncomputable section
namespace Honey.Article
open Real Set Filter
open scoped Classical Topology

def W (n : ℕ) : Finset ℂ := (Block.window n).image pt

theorem mem_W {n : ℕ} {z : ℂ} :
    z ∈ W n ↔
      (∃ i j : ℤ, (i+j)%3 ≠ 0 ∧ z.re = (i:ℝ)-j/2 ∧ z.im = √3*(j:ℝ)/2) ∧
      z.re ∈ Ico (0:ℝ) (3*n) ∧ z.im ∈ Ico (0:ℝ) (√3*n) := by
  rw [W,Finset.mem_image]
  constructor
  · rintro ⟨⟨i,j⟩,h,rfl⟩
    obtain ⟨a,b⟩ := Block.mem_window.mp h
    exact ⟨⟨i,j,a,rfl,rfl⟩,b⟩
  · rintro ⟨⟨i,j,h,h₁,h₂⟩,b⟩
    have e : z = pt (i,j) := Complex.ext h₁ h₂
    rw [e] at b
    exact ⟨(i,j),Block.mem_window.mpr ⟨h,b⟩,e.symm⟩

lemma pt_inj : Function.Injective pt := by
  intro p q he
  exact Block.located_injective (show (scale:ℂ)*pt p = (scale:ℂ)*pt q by rw [he])

theorem card_W (n : ℕ) : (W n).card = 4*n^2 := by
  rw [W,Finset.card_image_of_injective _ pt_inj,Block.window_size]

def isPacking (C : Set ℂ) : Prop :=
  C.PairwiseDisjoint (fun c => interior (Metric.closedBall c (√39/2)))

def M (C : Set ℂ) (n : ℕ) :=
  ((W n).filter (fun z => ∃ c ∈ C, dist z c ≤ √39/2)).card

def fraction (C : Set ℂ) (n : ℕ) : ℝ := (M C n:ℝ)/(4*(n:ℝ)^2)

def alpha : ℝ :=
  sSup {x : ℝ | ∃ C : Set ℂ, isPacking C ∧ limsup (fraction C) atTop = x}

def shrink (z : ℂ) : ℂ := (scale:ℂ)*z

private theorem positive : 0 < scale := by unfold scale; positivity
private theorem nz : (scale:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr positive.ne'
theorem shrink_inj : Function.Injective shrink := fun _ _ e => mul_left_cancel₀ nz e

theorem shrink_onto : Function.Surjective shrink := by
  intro z
  exact ⟨z/(scale:ℂ),mul_div_cancel₀ z nz⟩

lemma shrink_dist (z w : ℂ) : dist (shrink z) (shrink w) = scale * dist z w := by
  rw [shrink,shrink,dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos positive]

private lemma factor : scale * (√39/2) = 1 := by
  unfold scale
  field_simp

lemma radius_iff (z w : ℂ) : dist (shrink z) (shrink w) ≤ 1 ↔ dist z w ≤ √39/2 := by
  rw [shrink_dist,← factor,mul_le_mul_iff_right₀ positive]

private lemma in_iff (z w : ℂ) :
    shrink z ∈ interior (Metric.closedBall (shrink w) 1) ↔
    z ∈ interior (Metric.closedBall w (√39/2)) := by
  rw [interior_closedBall _ one_ne_zero,interior_closedBall _ (by positivity),
    Metric.mem_ball,Metric.mem_ball,shrink_dist,← factor,mul_lt_mul_iff_right₀ positive]

theorem packing_iff (C : Set ℂ) :
    isPacking C ↔ (shrink '' C).PairwiseDisjoint (fun c => interior (Metric.closedBall c 1)) := by
  constructor
  · rintro h _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩ n
    apply Set.disjoint_left.mpr
    intro z hz hw
    obtain ⟨w,rfl⟩ := shrink_onto z
    exact Set.disjoint_left.mp (h hc hd (fun e => n (congrArg shrink e)))
      ((in_iff w c).mp hz) ((in_iff w d).mp hw)
  · intro h c hc d hd n
    apply Set.disjoint_left.mpr
    intro z hz hw
    exact Set.disjoint_left.mp (h (mem_image_of_mem _ hc) (mem_image_of_mem _ hd)
      (fun e => n (shrink_inj e))) ((in_iff z c).mpr hz) ((in_iff z d).mpr hw)

theorem count_eq (C : Set ℂ) (n : ℕ) : M C n = (Block.covered (shrink '' C) n).card := by
  rw [M,W,Block.covered,Block.rectangle,Finset.filter_image,Finset.filter_image,
    Finset.card_image_of_injective _ pt_inj,
    Finset.card_image_of_injective _ Block.located_injective]
  congr 1
  ext p
  simp only [Finset.mem_filter, mem_iUnion, Metric.mem_closedBall]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨c,hc,e⟩
    exact ⟨shrink c,mem_image_of_mem shrink hc,(radius_iff (pt p) c).mpr e⟩
  · rintro ⟨_,⟨c,hc,rfl⟩,e⟩
    exact ⟨c,hc,(radius_iff (pt p) c).mp e⟩

theorem fraction_eq (C : Set ℂ) : fraction C = Block.ratio (shrink '' C) := by
  ext n
  rw [fraction,Block.ratio,count_eq,Block.rectangle_card]
  push_cast
  rfl

/-- The two normalizations have the very same set of achievable upper limits. -/
theorem rates_eq :
    {x : ℝ | ∃ C : Set ℂ, isPacking C ∧ limsup (fraction C) atTop = x} = Block.rates := by
  ext x
  constructor
  · rintro ⟨C,h,rfl⟩
    exact ⟨shrink '' C,(packing_iff C).mp h,by rw [fraction_eq]⟩
  · rintro ⟨C,h,rfl⟩
    have eq : shrink '' (shrink ⁻¹' C) = C := Set.image_preimage_eq C shrink_onto
    refine ⟨shrink ⁻¹' C,(packing_iff _).mpr ?_,?_⟩
    · rwa [eq]
    · rw [fraction_eq,eq]

theorem alpha_eq : alpha = Block.alpha := by rw [alpha,rates_eq,Block.alpha]

theorem finite_bound (C : Set ℂ) (h : isPacking C) (n : ℕ) :
    (117*√3/154)*(M C n : ℝ) ≤ (3*(n:ℝ)+14)*(√3*n+14) := by
  rw [count_eq]
  exact (Refined.rectangle_bound _ ((packing_iff _).mp h)).1 n

theorem limsup_bound (C : Set ℂ) (h : isPacking C) :
    limsup (fun n : ℕ => (M C n:ℝ)/(4*(n:ℝ)^2)) atTop ≤ 77/78 := by
  change limsup (fraction C) atTop ≤ _
  rw [fraction_eq]
  exact (Refined.rectangle_bound _ ((packing_iff _).mp h)).2.1

theorem finite_example (C : Set ℂ) (h : isPacking C) :
    789 + M C 1000 ≤ 4000000 := by
  rw [count_eq]
  have a := Refined.deficit_1000 _ ((packing_iff _).mp h)
  rw [Block.rectangle_card] at a
  exact a

theorem missed_bound (C : Set ℂ) (h : isPacking C) :
    1/78 ≤ liminf (fun n : ℕ => ((4*n^2 - M C n : ℕ):ℝ) / (4*(n:ℝ)^2)) atTop := by
  have low := Refined.omitted_liminf _ ((packing_iff _).mp h)
  have aux (n : ℕ) :
      (Refined.omitted (shrink '' C) n).card = 4*n^2 - M C n := by
    rw [Refined.omitted,Finset.card_sdiff_of_subset
      (show Block.covered (shrink '' C) n ⊆ Block.rectangle n from Finset.filter_subset _ _),
      Block.rectangle_card,count_eq]
  simp only [aux,Block.rectangle_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at low
  exact low

theorem periodic_witness :
    ∃ C : Set ℂ, isPacking C ∧ Tendsto (fraction C) atTop (𝓝 (25/26)) := by
  have eq : shrink '' (shrink ⁻¹' Pattern.centres) = Pattern.centres :=
    Set.image_preimage_eq _ shrink_onto
  refine ⟨shrink ⁻¹' Pattern.centres,(packing_iff _).mpr ?_,?_⟩
  · rw [eq]
    exact Pattern.packing
  · rw [fraction_eq,eq]
    exact Block.periodic_limit

theorem bounds : 25/26 ≤ alpha ∧ alpha ≤ 77/78 ∧ (77:ℝ)/78 < 1 := by
  rw [alpha_eq]
  exact Block.alpha_bounds_78

theorem comparison : (77:ℝ)/78 - 25/26 = 1/39 ∧ (77:ℝ)/78 < 75*√3/131 := by
  constructor
  · norm_num
  · nlinarith [sq3,sqrt3pos]

end Honey.Article
end
