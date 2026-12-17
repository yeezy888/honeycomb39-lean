import Sweep

/-! # Transport of vertical order along an edge

For a fixed edge e, a second edge d is below it just to the right of
e's left endpoint, or it starts strictly between the two endpoint
abscissas below e. This is equivalent to the corresponding alternative
at the right endpoint. Shared endpoints use a slope comparison.
-/
noncomputable section
namespace Honey.Sweep
open scoped Classical

variable {S : Finset ℂ} {r k : ℝ} {d e : Edge}

def through (k : ℝ) (d : Edge) (v : ℂ) :=
  lo k d < X k v ∧ X k v < hi k d ∧ Y k d (X k v) < v.im
def inside (k : ℝ) (e : Edge) (v : ℂ) :=
  lo k e < X k v ∧ X k v < hi k e ∧ v.im < Y k e (X k v)
def atLeft (k : ℝ) (e d : Edge) :=
  through k d e.1 ∨ (d.1 = e.1 ∧ slope k d < slope k e) ∨ inside k e d.1
def atRight (k : ℝ) (e d : Edge) :=
  through k d e.2 ∨ (d.2 = e.2 ∧ slope k e < slope k d) ∨ inside k e d.2

theorem left_at {k : ℝ} (a : lo k d < hi k e) (b : lo k e < hi k d)
    (h : lo k d ≠ lo k e) :
    atLeft k e d ↔ Y k d (max (lo k d) (lo k e)) < Y k e (max (lo k d) (lo k e)) := by
  have ne : d.1 ≠ e.1 := fun g => h (congrArg (X k) g)
  change ((lo k d < lo k e ∧ lo k e < hi k d ∧ Y k d (lo k e) < e.1.im) ∨
     (d.1 = e.1 ∧ _) ∨ (lo k e < lo k d ∧ lo k d < hi k e ∧ d.1.im < Y k e (lo k d))) ↔ _
  rcases lt_or_gt_of_ne h with m|m
  · simp [ne,m,b,max_eq_right m.le,not_lt.mpr m.le,y_lo]
  · simp [ne,m,a,max_eq_left m.le,not_lt.mpr m.le,y_lo]

theorem right_at (hd : d ∈ U S r k) (he : e ∈ U S r k)
    (a : lo k d < hi k e) (b : lo k e < hi k d) (h : hi k d ≠ hi k e) :
    atRight k e d ↔ Y k d (min (hi k d) (hi k e)) < Y k e (min (hi k d) (hi k e)) := by
  have ne : d.2 ≠ e.2 := fun g => h (congrArg (X k) g)
  change ((lo k d < hi k e ∧ hi k e < hi k d ∧ Y k d (hi k e) < e.2.im) ∨
     (d.2 = e.2 ∧ _) ∨ (lo k e < hi k d ∧ hi k d < hi k e ∧ d.2.im < Y k e (hi k d))) ↔ _
  rcases lt_or_gt_of_ne h with m|m
  · simp [ne,m,b,min_eq_left m.le,not_lt.mpr m.le,y_hi hd]
  · simp [ne,m,a,min_eq_right m.le,not_lt.mpr m.le,y_hi he]

private theorem overlap (hd : d ∈ U S r k) (he : e ∈ U S r k)
    (h : atLeft k e d ∨ atRight k e d) : lo k d < hi k e ∧ lo k e < hi k d := by
  have h₁ := (mem_U.mp hd).2.2.2.2
  have h₂ := (mem_U.mp he).2.2.2.2
  unfold lo hi at *
  simp only [atLeft,atRight,inside,through,lo,hi] at h
  rcases h with (⟨p,q,_⟩|⟨p,_⟩|⟨p,q,_⟩)|(⟨p,q,_⟩|⟨p,_⟩|⟨p,q,_⟩)
  · exact ⟨p.trans h₂,q⟩
  · rw [p] at h₁ ⊢; exact ⟨h₂,h₁⟩
  · exact ⟨q,p.trans h₁⟩
  · exact ⟨p,h₂.trans q⟩
  · rw [p] at h₁ ⊢; exact ⟨h₁,h₂⟩
  · exact ⟨h₁.trans q,p⟩

theorem transport (G : Drawing S r k) (hd : d ∈ U S r k) (he : e ∈ U S r k) :
    atLeft k e d ↔ atRight k e d := by
  by_cases non : atLeft k e d ∨ atRight k e d
  swap
  · exact iff_of_false (fun h => non (.inl h)) (fun h => non (.inr h))
  obtain ⟨a,b⟩ := overlap hd he non
  obtain ⟨d₁,d₂,_,_,sd⟩ := mem_U.mp hd
  obtain ⟨e₁,e₂,_,_,se⟩ := mem_U.mp he
  have span : max (lo k d) (lo k e) < min (hi k d) (hi k e) :=
    max_lt (lt_min sd a) (lt_min b se)
  by_cases l : lo k d = lo k e
  · have l' : d.1 = e.1 := G.inj d₁ e₁ l
    by_cases h : hi k d = hi k e
    · have eq : d = e := Prod.ext l' (G.inj d₂ e₂ h)
      subst d
      simp [atLeft,atRight,through,inside,lo,hi]
    rw [right_at hd he a b h]
    have p : 0 < min (hi k d) (hi k e) - lo k e :=
      sub_pos.mpr ((le_max_right _ _).trans_lt span)
    rw [Y,Y,l,l',add_lt_add_iff_left,mul_lt_mul_iff_left₀ p]
    simp [atLeft,through,inside,lo,l']
  by_cases h : hi k d = hi k e
  · have h' : d.2 = e.2 := G.inj d₂ e₂ h
    rw [left_at a b l]
    have p : max (lo k d) (lo k e) - hi k e < 0 :=
      sub_neg.mpr (span.trans_le (min_le_right _ _))
    have pr (a b : ℝ) : a*(max (lo k d) (lo k e)-hi k e) < b*(max (lo k d) (lo k e)-hi k e) ↔ b < a := by
      constructor
      · exact fun z => lt_of_not_ge (fun m => z.not_ge (mul_le_mul_of_nonpos_right m p.le))
      · exact fun z => mul_lt_mul_of_neg_right z p
    rw [y_end hd,y_end he,h,h',add_lt_add_iff_left,pr]
    simp [atRight,through,inside,hi,h']
  rw [left_at a b l,right_at hd he a b h]
  exact order_same G hd he (fun q => l (congrArg (X k) q))
    (fun q => a.ne (congrArg (X k) q)) (fun q => b.ne (congrArg (X k) q.symm))
    (fun q => h (congrArg (X k) q))
    (le_max_left _ _) (le_max_right _ _) (min_le_left _ _) (min_le_right _ _) span.le

end Honey.Sweep
end
