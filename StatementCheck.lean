import Honeycomb39

/-! A second statement with no project-specific definitions in its type.
It counts actual complex points, and expresses disk separation and missed
vertices only by distances. -/

open Real Set
noncomputable section

theorem honeycomb39_cartesian :
    ∃ T : Finset ℂ, T.card = 2500000000 ∧
    (∀ z ∈ T, ∃ i j : ℤ, (i+j)%3 ≠ 0 ∧
      z.re = (2*(i:ℝ) - j) / √39 ∧ z.im = √3 * (j:ℝ) / √39) ∧
    (∀ C : Set ℂ, (∀ c ∈ C, ∀ d ∈ C, c ≠ d → 2 ≤ dist c d) →
      ∃ U : Finset ℂ, U ⊆ T ∧ 19655208 ≤ U.card ∧
        ∀ z ∈ U, ∀ c ∈ C, 1 < dist z c) := by
  classical
  let g := fun p : ℤ × ℤ => (Honey.scale:ℂ) * Honey.pt p
  have coords (p : ℤ × ℤ) :
      (g p).re = (2*(p.1:ℝ)-p.2)/√39 ∧ (g p).im = √3 * (p.2:ℝ)/√39 := by
    simp [g, Honey.scale, Honey.pt, Honey.emb]
    ring
  have inj : Function.Injective g := by
    intro p q h
    have a := coords p
    rw [h,(coords q).1,(coords q).2] at a
    have nz : √39 ≠ 0 := by positivity
    have hi := (div_left_inj' nz).mp a.1
    have hj := (div_left_inj' nz).mp a.2
    have he := mul_left_cancel₀ Honey.sqrt3pos.ne' hj
    have hf : (q.1:ℝ) = p.1 := by linarith
    apply Prod.ext
    · exact_mod_cast hf.symm
    · exact_mod_cast he.symm
  refine ⟨Honey.window.image g, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj,Honey.window_size]
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨p.1,p.2,(Honey.window_coords hp).1,coords p⟩
  intro C h
  have sep : C.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1)) := by
    intro c hc d hd ne
    change Disjoint (interior (Metric.closedBall c 1)) (interior (Metric.closedBall d 1))
    rw [interior_closedBall _ one_ne_zero,interior_closedBall _ one_ne_zero]
    exact Metric.ball_disjoint_ball (by linarith [h c hc d hd ne])
  refine ⟨(Honey.missed C).image g, Finset.image_mono g (show Honey.missed C ⊆ Honey.window from Finset.filter_subset _ _), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj]
    exact Honey.deficit C sep
  · intro z hz c hc
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    by_contra! e
    exact (Finset.mem_filter.mp hp).2 (mem_iUnion₂.mpr ⟨c,hc,Metric.mem_closedBall.mpr e⟩)

#print axioms honeycomb39_cartesian
end
