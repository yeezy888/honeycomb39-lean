import LensIntegral

/-!
# Geometric half-lenses in the plane

In coordinates parallel and perpendicular to the line joining two
centers, the part cut off by the perpendicular bisector is bounded
by a region between continuous functions. Boundary points on the
bisector are included. All areas are Lebesgue areas.
-/
noncomputable section
namespace Honey.Refined
open MeasureTheory Set Real
open scoped ENNReal ComplexConjugate

def segment (c d : ℂ) := Metric.ball c t ∩ {z | dist z d ≤ dist z c}

private def spin (u : ℂ) (h : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := z*u
  invFun z := z/u
  left_inv z := mul_div_cancel_right₀ z (norm_ne_zero_iff.mp (by rw [h]; norm_num))
  right_inv z := div_mul_cancel₀ z (norm_ne_zero_iff.mp (by rw [h]; norm_num))
  map_add' x y := add_mul x y u
  map_smul' r z := by simp [Complex.real_smul, mul_assoc]
  norm_map' z := by simp [h]

private theorem segment_coords {c d : ℂ} (hne : c ≠ d) :
    ∃ f : ℂ → ℝ × ℝ, MeasurePreserving f volume (volume.prod volume) ∧
      ∀ z ∈ segment c d, (f z).1^2 + (f z).2^2 < t^2 ∧ dist c d ≤ 2*(f z).1 := by
  let u := d-c
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  let v : ℂ := conj u / (‖u‖ : ℂ)
  have hv : ‖v‖ = 1 := by
    simp [v, div_self hn.ne']
  let f := Complex.measurableEquivRealProd ∘ (spin v hv) ∘ (fun z => z + (-c))
  refine ⟨f, Complex.volume_preserving_equiv_real_prod.comp
    ((spin v hv).measurePreserving.comp (measurePreserving_add_right volume (-c))), ?_⟩
  intro z hz
  change dist z c < t ∧ dist z d ≤ dist z c at hz
  change ((z + -c)*v).re^2 + ((z + -c)*v).im^2 < t^2 ∧
    dist c d ≤ 2*((z + -c)*v).re
  rw [← sub_eq_add_neg]
  rw [dist_eq_norm, dist_eq_norm] at hz
  constructor
  · have h := Complex.sq_norm ((z-c)*v)
    rw [norm_mul,hv, mul_one, Complex.normSq_apply] at h
    nlinarith [norm_nonneg (z-c),hz.1]
  · have h : ‖(z-c)-u‖^2 ≤ ‖z-c‖^2 := by
      dsimp [u]
      rw [sub_sub_sub_cancel_right]
      exact pow_le_pow_left₀ (norm_nonneg _) hz.2 2
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub, ← Complex.sq_norm u] at h
    rw [dist_comm,dist_eq_norm]
    change ‖u‖ ≤ _
    have re : ((z-c)*v).re = ((z-c) * conj u).re / ‖u‖ := by
      rw [show (z-c)*v = ((z-c)*conj u) / (‖u‖:ℂ) by dsimp [v]; ring]
      simp
    rw [re, ← mul_div_assoc, le_div_iff₀ hn]
    nlinarith

theorem segment_bound {c d : ℂ} {a : ℝ} (ha : 0 < a) (hat : a ≤ t)
    (hd : 2*a ≤ dist c d) : volume.real (segment c d) ≤ halfLens a := by
  have hne : c ≠ d := dist_pos.mp (by linarith)
  obtain ⟨f,hfvol,hcoord⟩ := segment_coords hne
  let V := regionBetween (fun x => -top x) top (Icc a t)
  have ct : Continuous top := by unfold top; fun_prop
  have meas : MeasurableSet V :=
    measurableSet_regionBetween ct.neg.measurable ct.measurable measurableSet_Icc
  have sub : segment c d ⊆ f ⁻¹' V := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := hcoord z hz
    have h : (f z).2^2 < 13 - (f z).1^2 := by linarith [t_sq]
    have b : (f z).1 < t := by nlinarith [t_pos]
    have l : -(f z).2 < top (f z).1 :=
      Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; exact h)
    exact ⟨⟨by linarith, b.le⟩,neg_lt.mp l,Real.lt_sqrt_of_sq_lt h⟩
  have e : volume (f ⁻¹' V) = ENNReal.ofReal (halfLens a) := by
    rw [hfvol.measure_preimage meas.nullMeasurableSet]
    unfold V
    rw [volume_regionBetween_eq_integral (ct.neg.integrableOn_Icc) (ct.integrableOn_Icc)
      measurableSet_Icc (fun x _ => neg_le_self (show 0 ≤ top x by unfold top; positivity)),
      integral_Icc_eq_integral_Ioc,halfLens,intervalIntegral.integral_of_le hat]
    have same : (top - (fun x => -top x) : ℝ → ℝ) = chord := by
      funext x
      simp only [chord,Pi.sub_apply]
      ring
    rw [same]
  have m := measureReal_mono (μ:=volume) sub (by rw [e]; finiteness)
  unfold Measure.real at m
  rwa [e, ENNReal.toReal_ofReal (halfLens_nn hat)] at m

theorem segment_near {c d : ℂ} (h : 39 ≤ dist c d ^ 2) :
    volume.real (segment c d) ≤ L₀ / 2 := by
  rw [← halfLens_at_R]
  exact segment_bound R_pos R_t.le (by nlinarith [dist_nonneg (x:=c) (y:=d),R_sq,R_pos])

theorem segment_far {c d : ℂ} (h : 163/4 ≤ dist c d ^ 2) :
    volume.real (segment c d) ≤ (L₀-gain) / 2 := by
  have v := segment_bound (c:=c) (d:=d) B_pos B_t.le
    (by nlinarith [dist_nonneg (x:=c) (y:=d),B_sq,B_pos])
  linarith only [v,halfLens_gap,halfLens_at_R]

end Honey.Refined
end
