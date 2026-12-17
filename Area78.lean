import ShortCount
import LensArea

/-!
# Area per distinct assigned vertex

We charge one half-lens per directed edge. Subtracting all the caps
can only underestimate the disjoint truncated cells, even when the
enlarged disks have triple overlaps. The full union bound is a corollary.
-/
noncomputable section
namespace Honey.Refined
open MeasureTheory Set Real Honey.Sweep
open scoped ENNReal Classical

def cell (S : Finset ℂ) (c : ℂ) :=
  Metric.ball c t \ ⋃ d ∈ adj S 52 c, segment c d

theorem cell_sub (S : Finset ℂ) (c : ℂ) : cell S c ⊆ Metric.ball c t :=
  fun _ h => h.1

theorem cell_meas (S : Finset ℂ) (c : ℂ) : MeasurableSet (cell S c) := by
  apply measurableSet_ball.diff
  apply MeasurableSet.biUnion (Finset.countable_toSet _)
  intro d _
  exact measurableSet_ball.inter (measurableSet_le (by fun_prop) (by fun_prop))

theorem cell_finite (S : Finset ℂ) (c : ℂ) : volume (cell S c) ≠ ∞ :=
  ne_of_lt ((measure_mono (cell_sub S c)).trans_lt (by rw [Complex.volume_ball]; finiteness))

private theorem closer {S : Finset ℂ} {z c d : ℂ} (hz : z ∈ cell S c)
    (hd : d ∈ S) (hne : c ≠ d) : dist z c < dist z d := by
  by_contra! h
  have hball := Metric.mem_ball.mp hz.1
  have hn : d ∈ adj S 52 c := mem_adj.mpr ⟨hd,hne,by
    have zt : dist c d < 2*t := by
      linarith [dist_triangle_left c d z,dist_comm c z,dist_comm d z]
    nlinarith [t_sq,dist_nonneg (x:=c) (y:=d)]⟩
  exact hz.2 (mem_iUnion₂.mpr ⟨d,hn,hz.1,h⟩)

theorem cell_disjoint (S : Finset ℂ) : (S : Set ℂ).PairwiseDisjoint (cell S) := by
  intro c hc d hd hne
  exact Set.disjoint_left.mpr fun z hz hw =>
    (closer hz hd hne).not_ge (closer hw hc (Ne.symm hne)).le


theorem ball_exact (c : ℂ) : volume.real (Metric.ball c t) = 13*π := by
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal t_pos.le, ENNReal.coe_toReal]
  change t^2 * π = 13*π
  rw [t_sq]

theorem cell_account (S : Finset ℂ) (c : ℂ) :
    13*π ≤ volume.real (cell S c) + ∑ d ∈ adj S 52 c, volume.real (segment c d) := by
  let U := ⋃ d ∈ adj S 52 c, segment c d
  have e : cell S c ∪ U = Metric.ball c t := by
    have sub : U ⊆ Metric.ball c t := by
      intro z hz
      obtain ⟨d,_,m⟩ := mem_iUnion₂.mp hz
      exact m.1
    change (Metric.ball c t \ U) ∪ U = _
    exact sdiff_union_of_subset sub
  calc
    _ ≤ volume.real (Metric.ball c t) := (ball_exact c).ge
    _ = volume.real (cell S c ∪ U) := by rw [e]
    _ ≤ volume.real (cell S c) + volume.real U := measureReal_union_le _ _
    _ ≤ _ := add_le_add le_rfl (measureReal_biUnion_finset_le _ _)

variable {S : Finset ℂ} {F : ℂ → Finset ZPt}

theorem sum_segments (P : packed S) :
    (∑ d ∈ darts S 52, volume.real (segment d.1 d.2)) ≤
    ((darts S 52).card:ℝ) * ((L₀-gain)/2) +
    ((darts S (163/4)).card:ℝ) * (gain/2) := by
  have eq : (darts S 52).filter (fun d => dist d.1 d.2 ^ 2 < 163/4) =
      darts S (163/4) := by
    ext d
    simp only [Finset.mem_filter,mem_darts]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2⟩,
      fun h => ⟨⟨h.1,h.2.1,h.2.2.1,by linarith [h.2.2.2]⟩,h.2.2.2⟩⟩
  calc
    _ ≤ ∑ d ∈ darts S 52, ((L₀-gain)/2 +
        if dist d.1 d.2 ^ 2 < 163/4 then gain/2 else 0) := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨a,b,n,_⟩ := mem_darts.mp hd
      split
      · linarith only [segment_near (P _ a _ b n)]
      · rename_i h
        rw [add_zero]
        exact segment_far (le_of_not_gt h)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter,eq,
        Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]

/-- The counts in this identity are directed. The coefficient of the
deficiency is three times the gain. -/
theorem accounting {n m z e g a : ℝ}
    (cnt : z + m ≤ 26*n) (all : e ≤ 6*n) (few : g ≤ 4*n + 6*m)
    (area : n*(13*π) ≤ a + e*((L₀-gain)/2) + g*(gain/2)) :
    price * z ≤ a := by
  have he := mul_le_mul_of_nonneg_right all (show 0 ≤ (L₀-gain)/2 by linarith [gain_le])
  have hg := mul_le_mul_of_nonneg_right few (show 0 ≤ gain/2 by linarith [gain_pos])
  have hm := mul_le_mul_of_nonneg_left cnt price_pos.le
  unfold L₀ gain A price at *
  linarith only [he,hg,hm,area]

theorem cells_bound (H : Assignment S F) :
    price * (∑ c ∈ S, ((F c).card:ℝ)) ≤ volume.real (⋃ c ∈ S, cell S c) := by
  have m := Finset.sum_le_sum (s:=S) (fun c _ => cell_account S c)
  rw [Finset.sum_const,nsmul_eq_mul, Finset.sum_add_distrib] at m
  have b := sum_segments H.sep
  rw [sum_darts] at b
  rw [measureReal_biUnion_finset (cell_disjoint S) (fun c _ => cell_meas S c)
    (fun c _ => cell_finite S c)]
  apply accounting (n:=S.card) (m:=deficient S F) (e:=(darts S 52).card)
    (g:=(darts S (163/4)).card)
  · rw [← Nat.cast_sum]
    exact_mod_cast allocation H
  · exact_mod_cast all_count H.sep
  · exact_mod_cast short_count H
  · linarith only [m,b]

/-- The exact finite area bound for the union of the enlarged disks. -/
theorem union_bound (H : Assignment S F) :
    (117*√3/154) * (∑ c ∈ S, ((F c).card:ℝ)) ≤
      volume.real (⋃ c ∈ S, Metric.ball c (√13)) := by
  apply (cells_bound H).trans
  apply measureReal_mono
  · intro x hx
    obtain ⟨c,hc,h⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨c,hc,cell_sub S c h⟩
  · apply ne_of_lt
    apply lt_of_le_of_lt (measure_biUnion_finset_le _ _)
    apply ENNReal.sum_lt_top.mpr
    intro c _
    rw [Complex.volume_ball]
    finiteness

end Honey.Refined
end
