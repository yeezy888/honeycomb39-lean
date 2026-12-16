import Honeycomb39

/-!
# All centres of disks containing 26 honeycomb vertices

The action is by isometric bijections of the Euclidean plane preserving the
whole honeycomb. A rotation by 60 degrees and translations in the deleted
sublattice suffice to reach every equality centre from (1/2, 0).
-/

noncomputable section
namespace Honey.Orbit
open Real Set

private def indices (z : ℂ) : Set ZPt :=
  {p | vertex p ∧ dist (pt p) z ^ 2 ≤ 39 / 4}

private theorem mem_honey {z : ℂ} :
    z ∈ honeycomb 1 ↔ ∃ i j : ℤ, (i+j)%3 ≠ 0 ∧ z = pt (i,j) := by
  simp only [honeycomb, mem_setOf_eq, Complex.ofReal_one, one_mul, pt_eq]

private theorem pt_inj : Function.Injective pt := by
  rintro ⟨i,j⟩ ⟨a,b⟩ h
  have e := congrArg Complex.im h
  have f := congrArg Complex.re h
  change √3 * (j:ℝ) / 2 = √3 * (b:ℝ) / 2 at e
  change (i:ℝ) - (j:ℝ)/2 = (a:ℝ) - (b:ℝ)/2 at f
  have h₁ := mul_left_cancel₀ sqrt3pos.ne' ((div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp e)
  have h₂ : (i:ℝ) = (a:ℝ) := by linarith
  exact Prod.ext (by exact_mod_cast h₂) (by exact_mod_cast h₁)

private theorem indexed (z : ℂ) :
    (honeycomb 1 ∩ Metric.closedBall z (√39/2)).encard = (indices z).encard := by
  have sq (w : ℂ) : dist w z ≤ √39/2 ↔ dist w z ^ 2 ≤ 39/4 := by
    have h : (√39/2:ℝ)^2 = 39/4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [← h, sq_le_sq₀ dist_nonneg (by positivity)]
  have eq : honeycomb 1 ∩ Metric.closedBall z (√39/2) = pt '' indices z := by
    ext w
    rw [mem_inter_iff, mem_honey, Metric.mem_closedBall, sq]
    constructor
    · rintro ⟨⟨i,j,hv,rfl⟩,hd⟩
      exact ⟨(i,j), ⟨hv,hd⟩, rfl⟩
    · rintro ⟨⟨i,j⟩,⟨hv,hd⟩,rfl⟩
      exact ⟨⟨i,j,hv,rfl⟩,hd⟩
  rw [eq, pt_inj.encard_image]

private theorem finite_indices (z : ℂ) : (indices z).Finite := by
  by_contra inf
  obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq inf 27
  have inside : holds z s := fun _ hp => hs hp
  have h := Honey.capacity inside
  omega

private theorem toFinset_holds (z : ℂ) : holds z (finite_indices z).toFinset :=
  fun _ hp => (finite_indices z).mem_toFinset.mp hp

private theorem card_eq (z : ℂ) :
    (honeycomb 1 ∩ Metric.closedBall z (√39/2)).encard =
      ((finite_indices z).toFinset.card : ℕ∞) := by
  rw [indexed, ← Set.encard_coe_eq_coe_finsetCard, (finite_indices z).coe_toFinset]

/-- Cardinality in the complex plane, with the literal closed disk. -/
theorem capacity (z : ℂ) :
    (honeycomb 1 ∩ Metric.closedBall z (√39/2)).encard ≤ 26 := by
  rw [card_eq]
  exact_mod_cast Honey.capacity (toFinset_holds z)

private def witnesses : Finset ZPt :=
  {(-3,-2), (-3,-1), (-2,-3), (-2,-2), (-2,0), (-2,1), (-1,-3), (-1,-1),
   (-1,0), (-1,2), (0,-2), (0,-1), (0,1), (0,2), (1,-2), (1,0), (1,1),
   (1,3), (2,-1), (2,0), (2,2), (2,3), (3,-1), (3,1), (3,2), (4,1)}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The representative centre P attains the bound. -/
theorem at_P :
    (honeycomb 1 ∩ Metric.closedBall (half (1,0)) (√39/2)).encard = 26 := by
  have size : witnesses.card = 26 := by decide +kernel
  have check : ∀ p ∈ witnesses, (p.1+p.2)%3 ≠ 0 ∧ iq (2*p.1-1) (2*p.2-0) ≤ 39 :=
    by decide +kernel
  have sub : (witnesses : Set ZPt) ⊆ indices (half (1,0)) := by
    intro p hp
    obtain ⟨hv,hi⟩ := check p hp
    refine ⟨hv, ?_⟩
    have e := pt_dist p (1,0)
    have hi' : (iq (2*p.1-1) (2*p.2-0):ℝ) ≤ 39 := by exact_mod_cast hi
    change 4 * dist (pt p) (half (1,0)) ^ 2 = (iq (2*p.1-1) (2*p.2-0):ℝ) at e
    linarith
  refine le_antisymm (capacity _) ?_
  rw [indexed]
  have bound := Set.encard_le_encard sub
  rw [Set.encard_coe_eq_coe_finsetCard,size] at bound
  exact_mod_cast bound

/-! A rotation and a family of translations preserving the point set. -/

private theorem unit_norm : ‖pt (1,1)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [pt, emb, Int.cast_one]
  nlinarith [sq3]

private def turn : ℂ ≃ᵢ ℂ :=
  IsometryEquiv.mk' (fun z => z * pt (1,1)) (fun z => z / pt (1,1))
    (fun z => div_mul_cancel₀ _ (norm_ne_zero_iff.mp (by rw [unit_norm]; norm_num)))
    (isometry_iff_dist_eq.mpr fun z w => by
      rw [dist_eq_norm, dist_eq_norm, ← sub_mul, norm_mul, unit_norm, mul_one])

private theorem turn_emb (x y : ℝ) : turn (emb x y) = emb (x-y) x := by
  change emb x y * pt (1,1) = _
  apply Complex.ext
  · simp only [pt, emb, Int.cast_one, Complex.mul_re]
    linear_combination (-y/4) * sq3
  · simp only [pt, emb, Int.cast_one, Complex.mul_im]
    ring

private theorem turn_pt (i j : ℤ) : turn (pt (i,j)) = pt (i-j,i) := by
  simp only [pt, turn_emb, Int.cast_sub]

private theorem turn_half (i j : ℤ) : turn (half (i,j)) = half (i-j,i) := by
  simp only [half, turn_emb, Int.cast_sub, sub_div]

private theorem turn_preserves : turn '' honeycomb 1 = honeycomb 1 := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨i,j,hv,rfl⟩ := mem_honey.mp hw
    exact mem_honey.mpr ⟨i-j,i,by omega,turn_pt _ _⟩
  · intro h
    obtain ⟨i,j,hv,rfl⟩ := mem_honey.mp h
    exact ⟨pt (j,j-i), mem_honey.mpr ⟨j,j-i,by omega,rfl⟩, by rw [turn_pt, sub_sub_cancel]⟩

private theorem shift_pt (i j a b : ℤ) :
    IsometryEquiv.addRight (pt (a,b)) (pt (i,j)) = pt (i+a,j+b) := by
  change pt (i,j) + pt (a,b) = _
  rw [pt_eq, pt_eq, pt_eq]
  push_cast
  ring

private theorem shift_preserves (a b : ℤ) (h : (a+b)%3 = 0) :
    IsometryEquiv.addRight (pt (a,b)) '' honeycomb 1 = honeycomb 1 := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨i,j,hv,rfl⟩ := mem_honey.mp hw
    exact mem_honey.mpr ⟨i+a,j+b,by omega,shift_pt _ _ _ _⟩
  · intro hz
    obtain ⟨i,j,hv,rfl⟩ := mem_honey.mp hz
    exact ⟨pt (i-a,j-b), mem_honey.mpr ⟨i-a,j-b,by omega,rfl⟩,
      by rw [shift_pt, sub_add_cancel, sub_add_cancel]⟩

private def inOrbit (p : ZPt) :=
  ∃ e : ℂ ≃ᵢ ℂ, e '' honeycomb 1 = honeycomb 1 ∧ e (half (1,0)) = half p

private theorem orbit_step {i j : ℤ} (h : inOrbit (i,j)) :
    inOrbit (i-j,i) := by
  obtain ⟨e,he,hp⟩ := h
  refine ⟨e.trans turn, ?_, by rw [IsometryEquiv.trans_apply, hp, turn_half]⟩
  change (fun z => turn (e z)) '' honeycomb 1 = honeycomb 1
  rw [← Set.image_image, he, turn_preserves]

private theorem orbit_shift {i j : ℤ} (h : inOrbit (i,j)) (x y : ℤ)
    (hx : (x-i)%2 = 0) (hy : (y-j)%2 = 0) (hs : (x+y-i-j)%3 = 0) :
    inOrbit (x,y) := by
  let a := (x-i)/2
  let b := (y-j)/2
  have ha : x = i + 2*a := by dsimp [a]; omega
  have hb : y = j + 2*b := by dsimp [b]; omega
  have hab : (a+b)%3 = 0 := by omega
  obtain ⟨e,he,hp⟩ := h
  refine ⟨e.trans (IsometryEquiv.addRight (pt (a,b))), ?_, ?_⟩
  · change (fun z => IsometryEquiv.addRight (pt (a,b)) (e z)) '' honeycomb 1 = _
    rw [← Set.image_image, he, shift_preserves _ _ hab]
  · rw [IsometryEquiv.trans_apply, hp]
    change half (i,j) + pt (a,b) = half (x,y)
    rw [ha,hb]
    apply Complex.ext <;> simp [half, pt, emb] <;> ring

/-- The six doubled representatives are (1,0), (1,1), (0,1) and their negatives.
Their coordinate parities and sums modulo three distinguish them. -/
private theorem orbit_of_residues (p : ZPt) (hp : p.1%2 ≠ 0 ∨ p.2%2 ≠ 0)
    (hv : vertex p) : inOrbit p := by
  have h₀ : inOrbit (1,0) := ⟨IsometryEquiv.refl ℂ, Set.image_id _, rfl⟩
  have h₁ : inOrbit (1,1) := orbit_step h₀
  have h₂ : inOrbit (0,1) := orbit_step h₁
  have h₃ : inOrbit (-1,0) := orbit_step h₂
  have h₄ : inOrbit (-1,-1) := orbit_step h₃
  have h₅ : inOrbit (0,-1) := orbit_step h₄
  rcases p with ⟨x,y⟩
  simp only [vertex] at hp hv
  by_cases hx : x%2 = 0
  · by_cases hs : (x+y)%3 = 1
    · exact orbit_shift h₂ x y (by omega) (by omega) (by omega)
    · exact orbit_shift h₅ x y (by omega) (by omega) (by omega)
  by_cases hy : y%2 = 0
  · by_cases hs : (x+y)%3 = 1
    · exact orbit_shift h₀ x y (by omega) (by omega) (by omega)
    · exact orbit_shift h₃ x y (by omega) (by omega) (by omega)
  by_cases hs : (x+y)%3 = 1
  · exact orbit_shift h₄ x y (by omega) (by omega) (by omega)
  · exact orbit_shift h₁ x y (by omega) (by omega) (by omega)

private theorem residues_of_equality (z : ℂ)
    (h : (honeycomb 1 ∩ Metric.closedBall z (√39/2)).encard = 26) :
    ∃ p : ZPt, z = half p ∧ (p.1%2 ≠ 0 ∨ p.2%2 ≠ 0) ∧ vertex p := by
  rw [card_eq] at h
  have eq : (finite_indices z).toFinset.card = 26 := by exact_mod_cast h
  exact (Honey.full (toFinset_holds z) eq.ge).2

/-- The equality centres are exactly the orbit of P under all isometric
bijections of the plane preserving the honeycomb. -/
theorem equality_iff (z : ℂ) :
    (honeycomb 1 ∩ Metric.closedBall z (√39/2)).encard = 26 ↔
      ∃ e : ℂ ≃ᵢ ℂ, e '' honeycomb 1 = honeycomb 1 ∧ e (half (1,0)) = z := by
  constructor
  · intro h
    obtain ⟨p,rfl,hp,hv⟩ := residues_of_equality z h
    exact orbit_of_residues p hp hv
  · rintro ⟨e,he,rfl⟩
    have eq := e.injective.encard_image (honeycomb 1 ∩ Metric.closedBall (half (1,0)) (√39/2))
    rw [Set.image_inter e.injective, he, e.image_closedBall, at_P] at eq
    exact eq

/-- The congruences on the doubled centre are also sufficient. -/
theorem congruences_iff (z : ℂ) :
    (honeycomb 1 ∩ Metric.closedBall z (√39/2)).encard = 26 ↔
      ∃ p : ZPt, z = half p ∧ (p.1%2 ≠ 0 ∨ p.2%2 ≠ 0) ∧ vertex p := by
  refine ⟨residues_of_equality z, ?_⟩
  rintro ⟨p,rfl,hp,hv⟩
  exact (equality_iff _).mpr (orbit_of_residues p hp hv)

/-! The contact bound without any disjointness assumption between the
neighbours' vertex sets. The packing itself may be infinite. -/

private theorem separation {C : Set ℂ}
    (h : C.PairwiseDisjoint (fun c => interior (Metric.closedBall c (√39/2))))
    {x y : ℂ} (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    39 ≤ dist x y ^ 2 := by
  have d : Disjoint (interior (Metric.closedBall x (√39/2)))
      (interior (Metric.closedBall y (√39/2))) := h hx hy hne
  have nz : (√39/2:ℝ) ≠ 0 := by positivity
  rw [interior_closedBall _ nz, interior_closedBall _ nz] at d
  have hs : √39 ≤ dist x y := by
    by_contra! e
    have hl : midpoint ℝ x y ∈ Metric.ball x (√39/2) := by
      rw [Metric.mem_ball, dist_midpoint_left]
      norm_num
      linarith
    have hr : midpoint ℝ x y ∈ Metric.ball y (√39/2) := by
      rw [Metric.mem_ball, dist_midpoint_right]
      norm_num
      linarith
    exact Set.disjoint_left.mp d hl hr
  have bound := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rwa [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 39)] at bound

private theorem point_in_disk {p : ZPt} {z : ℂ} (h : p ∈ (finite_indices z).toFinset) :
    pt p ∈ honeycomb 1 ∩ Metric.closedBall z (√39/2) := by
  obtain ⟨hv,hd⟩ := toFinset_holds z p h
  refine ⟨mem_honey.mpr ⟨p.1,p.2,hv,rfl⟩, Metric.mem_closedBall.mpr ?_⟩
  apply (sq_le_sq₀ dist_nonneg (by positivity : (0:ℝ) ≤ √39/2)).mp
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num
  exact hd

/-- Among the tangent neighbours with 26 vertices, at most four share
no honeycomb vertex with the central disk. No condition is imposed on
shared vertices of two neighbours. -/
theorem contact_bound {C : Set ℂ}
    (h : C.PairwiseDisjoint (fun c => interior (Metric.closedBall c (√39/2))))
    {c : ℂ} (hc : c ∈ C)
    (full_c : (honeycomb 1 ∩ Metric.closedBall c (√39/2)).encard = 26) :
    {d ∈ C | dist c d = √39 ∧
      (honeycomb 1 ∩ Metric.closedBall d (√39/2)).encard = 26 ∧
      Disjoint (honeycomb 1 ∩ Metric.closedBall c (√39/2))
        (honeycomb 1 ∩ Metric.closedBall d (√39/2))}.encard ≤ 4 := by
  classical
  let N := {d ∈ C | dist c d = √39 ∧
    (honeycomb 1 ∩ Metric.closedBall d (√39/2)).encard = 26 ∧
    Disjoint (honeycomb 1 ∩ Metric.closedBall c (√39/2))
      (honeycomb 1 ∩ Metric.closedBall d (√39/2))}
  change N.encard ≤ 4
  have finite_bound (T : Finset ℂ) (hT : (T : Set ℂ) ⊆ N) : T.card ≤ 4 := by
    let S := insert c T
    have sub : (S : Set ℂ) ⊆ C := by
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl|ht
      · exact hc
      · exact (hT ht).1
    have sep : packed S := fun _ hx _ hy hne => separation h (sub hx) (sub hy) hne
    have number (z : ℂ) (hz : (honeycomb 1 ∩ Metric.closedBall z (√39/2)).encard = 26) :
        (finite_indices z).toFinset.card = 26 := by
      rw [card_eq] at hz
      exact_mod_cast hz
    refine touch_le_four (F := fun z => (finite_indices z).toFinset) sep
      (fun d _ => toFinset_holds d) (Finset.mem_insert_self c T)
      (number c full_c).ge ?_ ?_
    · intro d hd
      obtain ⟨_,hdist,hfull,_⟩ := hT hd
      have hne : c ≠ d := dist_pos.mp (by rw [hdist]; positivity)
      exact ⟨Finset.mem_insert_of_mem hd, hne, (number d hfull).ge, by
        rw [hdist, Real.sq_sqrt (by norm_num)]⟩
    · intro d hd
      exact Finset.disjoint_left.mpr fun _ hp hq =>
        Set.disjoint_left.mp (hT hd).2.2.2 (point_in_disk hp) (point_in_disk hq)
  have hfin : N.Finite := by
    by_contra inf
    obtain ⟨t,ht,he⟩ := Set.Infinite.exists_subset_card_eq inf 5
    have hbound := finite_bound t ht
    omega
  have bound := finite_bound hfin.toFinset (by rw [hfin.coe_toFinset])
  rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast bound

end Honey.Orbit
end
