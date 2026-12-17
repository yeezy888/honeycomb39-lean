import SweepCount
import TriangleParity

/-!
# The short-edge estimate for assignments

Each deficient center pays one extra unit on its incident directed
edges. Every triangular face of short edges then costs at least four.
-/
noncomputable section
namespace Honey.Refined
open Honey.Sweep
open scoped Classical
variable {S : Finset ℂ} {F : ℂ → Finset ZPt}

def missing (F : ℂ → Finset ZPt) (c : ℂ) : ℕ := if (F c).card < 26 then 1 else 0
def deficient (S : Finset ℂ) (F : ℂ → Finset ZPt) : ℕ := ∑ c ∈ S, missing F c

theorem allocation (H : Assignment S F) :
    (∑ c ∈ S, (F c).card) + deficient S F ≤ 26 * S.card := by
  rw [deficient,← Finset.sum_add_distrib]
  have h : ∀ c ∈ S, (F c).card + missing F c ≤ 26 := by
    intro c hc
    have n := capacity (H.inside c hc)
    unfold missing
    split <;> omega
  simpa [mul_comm] using Finset.sum_le_sum h

theorem short_degree (P : packed S) {c : ℂ} (hc : c ∈ S) :
    (adj S (163/4) c).card ≤ 6 := by
  apply le_trans _ (near_le_six P hc)
  apply Finset.card_le_card
  intro d hd
  obtain ⟨h,n,t⟩ := mem_adj.mp hd
  exact mem_near.mpr ⟨h,n,by nlinarith⟩

theorem short_count (H : Assignment S F) :
    (darts S (163/4)).card ≤ 4 * S.card + 6 * deficient S F := by
  let w := fun c => 1 + missing F c
  have tri (a b c : ℂ) (hab : (a,b) ∈ darts S (163/4))
      (hbc : (b,c) ∈ darts S (163/4)) (hca : (c,a) ∈ darts S (163/4)) :
      4 ≤ w a + w b + w c := by
    simp only [mem_darts] at hab hbc hca
    have h : (F a).card < 26 ∨ (F b).card < 26 ∨ (F c).card < 26 := by
      by_contra! n
      have h' := Parity.no_full_triangle H hab.1 hbc.1 hca.1 hab.2.2.1
        (Ne.symm hca.2.2.1) hbc.2.2.1 n.1 n.2.1 n.2.2
        (by linarith [hab.2.2.2]) (by rw [dist_comm];linarith [hca.2.2.2])
      linarith [hbc.2.2.2]
    unfold w missing
    split_ifs <;> omega
  have main := weighted_count H.sep (show (163/4 : ℝ) ≤ 52 by norm_num) w 4
    (fun v => Nat.le_add_right _ _) (by decide) tri
  have cost : ∑ d ∈ darts S (163/4), missing F d.1 ≤ 6 * deficient S F := by
    rw [sum_darts, deficient, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c hc
    change (∑ _d ∈ adj S (163/4) c, missing F c) ≤ 6 * missing F c
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (short_degree H.sep hc)
  simp only [w,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at main
  omega

theorem all_count (P : packed S) :
    (darts S 52).card ≤ 6 * S.card := six_average P le_rfl

end Honey.Refined
end
