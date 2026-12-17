import Honeycomb39

/-!
# No short triangle can be full at all three vertices

Only the extraction of the two short displacements uses geometry.
All six possible doubled-center residue types are then checked by kernel reduction.
-/
noncomputable section
namespace Honey.Short
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem triangle_table :
    ∀ r ∈ reps, ∀ w ∈ steps, eligible r w →
      ∀ u ∈ steps, eligible r u → compatible r w u →
        163 ≤ iq (w.1-u.1) (w.2-u.2) := by
  have h : reps.all (fun r => steps.all (fun w =>
      !(decide (eligible r w)) || steps.all (fun u =>
        decide (eligible r u → compatible r w u →
            163 ≤ iq (w.1-u.1) (w.2-u.2))))) = true := by
    decide +kernel
  intro r hr w hw he u hu
  have g := List.all_eq_true.mp (List.all_eq_true.mp h r hr) w hw
  rw [decide_eq_true he] at g
  exact of_decide_eq_true (List.all_eq_true.mp g u hu)

theorem no_full_triangle {S : Finset ℂ} {F : ℂ → Finset ZPt} (H : Assignment S F)
    {c d e : ℂ} (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (nc : 26 ≤ (F c).card) (nd : 26 ≤ (F d).card) (ne : 26 ≤ (F e).card)
    (d₁ : 4 * dist c d ^ 2 < 163) (d₂ : 4 * dist c e ^ 2 < 163) :
    163 ≤ 4 * dist d e ^ 2 := by
  classical
  let T : Finset ℂ := {d,e}
  have hT : ∀ z ∈ T, z ∈ S ∧ c ≠ z ∧ 26 ≤ (F z).card ∧ 4 * dist c z ^ 2 < 163 := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨hd,hcd,nd,d₁⟩
    · exact ⟨he,hce,ne,d₂⟩
  obtain ⟨p,ep,hp,hv⟩ := (full (H.inside c hc) nc).2
  obtain ⟨r,hr,hs⟩ := representative p hp hv
  have aux (d) (hd : d ∈ T) :
      ∃ w ∈ steps, eligible r w ∧ d = half (p+w) := by
    obtain ⟨hdS,hn,nd,dt⟩ := hT d hd
    obtain ⟨q,eq,hq,hqv⟩ := (full (H.inside d hdS) nd).2
    let w := q-p
    have ed : d = half (p+w) := by rw [eq]; simp [w]
    have ec : c = half (p+(0,0)) := by rw [ep,show ((0,0):ZPt) = 0 from rfl, add_zero]
    have comp : compatible r w (0,0) :=
      pair hs (ed ▸ H.inside d hdS : holds (half (p+w)) (F d))
        (ec ▸ H.inside c hc : holds (half (p+(0,0))) (F c))
        nd nc (H.disj d hdS c hc hn.symm)
        (by rw [← ed,← ec]; exact H.sep d hdS c hc hn.symm)
    refine ⟨w,mem_steps ?_,⟨?_,?_,comp⟩,ed⟩
    · have hlow := comp.1
      simp only [sub_zero] at hlow
      have dd := half_dist q p
      rw [← eq,← ep,dist_comm] at dd
      have hhigh : (iq w.1 w.2 : ℝ) < 163 := by
        simp only [w,Prod.fst_sub,Prod.snd_sub]
        linarith
      exact ⟨hlow,by exact_mod_cast hhigh⟩
    · simp only [w,Prod.fst_sub,Prod.snd_sub]
      unfold same at hs
      omega
    · simp only [w,Prod.fst_sub,Prod.snd_sub]
      unfold same at hs
      unfold vertex at hqv
      omega

  obtain ⟨w,hw,ew,ed⟩ := aux d (by simp [T])
  obtain ⟨u,hu,eu,ee⟩ := aux e (by simp [T])
  have cp := pair hs (ed ▸ H.inside d hd : holds (half (p+w)) (F d))
    (ee ▸ H.inside e he : holds (half (p+u)) (F e))
    nd ne (H.disj d hd e he hde)
    (by rw [← ed,← ee]; exact H.sep d hd e he hde)
  have i := triangle_table r hr w hw ew u hu eu cp
  rw [ed,ee,half_dist]
  simp only [Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub]
  exact_mod_cast i

end Honey.Short
end
