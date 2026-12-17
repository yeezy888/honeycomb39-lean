import Consequences78

/-!
# A statement independent of the project's definitions

Coordinates below are in the original, unscaled plane. The statement
specifies every point of each window by an iff, tests coverage by distance
at most one and allows any set of centres at mutual distances at least two.
The same windows serve the upper estimate and the construction.
-/

open Real Set Filter Honey Honey.Block
open scoped Classical Topology
noncomputable section

private theorem window_cartesian (n : ℕ) (z : ℂ) :
    z ∈ rectangle n ↔ ∃ i j : ℤ, (i+j)%3 ≠ 0 ∧ 0 ≤ 2*i-j ∧ 2*i-j < 6*n ∧
      0 ≤ j ∧ j < 2*n ∧ z.re = (2*(i:ℝ)-j)/√39 ∧ z.im = √3*(j:ℝ)/√39 := by
  have coords (i j : ℤ) :
      (located (i,j)).re = (2*(i:ℝ)-j)/√39 ∧ (located (i,j)).im = √3*(j:ℝ)/√39 := by
    simp [located,scale,pt,emb]
    ring
  rw [rectangle,Finset.mem_image]
  constructor
  · rintro ⟨⟨i,j⟩,hm,rfl⟩
    obtain ⟨hv,h₁,h₂,h₃,h₄⟩ := mem_window_int.mp hm
    exact ⟨i,j,hv,h₁,h₂,h₃,h₄,coords i j⟩
  · rintro ⟨i,j,hv,h₁,h₂,h₃,h₄,hx,hy⟩
    exact ⟨(i,j),mem_window_int.mpr ⟨hv,h₁,h₂,h₃,h₄⟩,
      Complex.ext ((coords i j).1.trans hx.symm) ((coords i j).2.trans hy.symm)⟩

private theorem radius_one_sep (C : Set ℂ) :
    (∀ c ∈ C, ∀ d ∈ C, c ≠ d → 2 ≤ dist c d) ↔
    C.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1)) := by
  constructor
  · intro h c hc d hd ne
    change Disjoint (interior (Metric.closedBall c 1)) (interior (Metric.closedBall d 1))
    rw [interior_closedBall _ one_ne_zero,interior_closedBall _ one_ne_zero]
    exact Metric.ball_disjoint_ball (by linarith [h c hc d hd ne])
  · intro h c hc d hd ne
    have hdj : Disjoint (interior (Metric.closedBall c 1))
        (interior (Metric.closedBall d 1)) := h hc hd ne
    rw [interior_closedBall _ one_ne_zero,interior_closedBall _ one_ne_zero] at hdj
    by_contra! lt
    have h₁ : midpoint ℝ c d ∈ Metric.ball c 1 := by
      rw [Metric.mem_ball,dist_midpoint_left]
      norm_num
      linarith
    have h₂ : midpoint ℝ c d ∈ Metric.ball d 1 := by
      rw [Metric.mem_ball,dist_midpoint_right]
      norm_num
      linarith
    exact Set.disjoint_left.mp hdj h₁ h₂

/-- No auxiliary hypotheses on the packing, and no imported project
definitions in the statement. The witness W is unique by extensionality. -/
theorem honeycomb_77_78_cartesian :
    ∃ W : ℕ → Finset ℂ,
      (∀ n : ℕ, ∀ z : ℂ, z ∈ W n ↔ ∃ i j : ℤ, (i+j)%3 ≠ 0 ∧
        0 ≤ 2*i-j ∧ 2*i-j < 6*n ∧ 0 ≤ j ∧ j < 2*n ∧
        z.re = (2*(i:ℝ)-j)/√39 ∧ z.im = √3*(j:ℝ)/√39) ∧
      (∀ n : ℕ, (W n).card = 4*n^2) ∧
      (let M := fun (C : Set ℂ) (n : ℕ) =>
         ((W n).filter (fun z => ∃ c ∈ C, dist z c ≤ 1)).card
       let fraction := fun (C : Set ℂ) (n : ℕ) => (M C n:ℝ) / (4*(n:ℝ)^2)
       (∀ C : Set ℂ, (∀ c ∈ C, ∀ d ∈ C, c ≠ d → 2 ≤ dist c d) →
         (∀ n : ℕ, (117*√3/154) * (M C n:ℝ) ≤ (3*(n:ℝ)+14) * (√3*n+14)) ∧
         limsup (fraction C) atTop ≤ 77/78) ∧
       (∃ C : Set ℂ, (∀ c ∈ C, ∀ d ∈ C, c ≠ d → 2 ≤ dist c d) ∧
         Tendsto (fraction C) atTop (𝓝 (25/26)))) := by
  have eq (C : Set ℂ) (n : ℕ) :
      ((rectangle n).filter (fun z => ∃ c ∈ C, dist z c ≤ 1)) = covered C n := by
    ext z
    simp [covered,Metric.mem_closedBall]
  refine ⟨rectangle,window_cartesian,rectangle_card,?_⟩
  dsimp only
  simp only [eq]
  constructor
  · intro C sep
    have u := Refined.rectangle_bound C ((radius_one_sep C).mp sep)
    refine ⟨u.1,?_⟩
    simpa only [rectangle_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using u.2.1
  · refine ⟨Pattern.centres,(radius_one_sep _).mpr Pattern.packing,?_⟩
    simpa only [ratio,rectangle_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      using (show Tendsto (fun n => ratio Pattern.centres n) atTop (𝓝 (25/26)) from periodic_limit)

end
