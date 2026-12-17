import SweepRank

/-!
# Two plane graph estimates, including the weighted triangle correction

A label class with a jump contains at least three darts. Unless a
triangle has already formed there must be a fourth dart. A triangle
can pay for the fourth dart through one of its marked vertices.
-/
noncomputable section
namespace Honey.Sweep
open scoped Classical
variable {S : Finset ℂ} {r k : ℝ}

private theorem class_cost (G : Drawing S r k) (w : ℂ → ℕ) (q : ℕ)
    (hw : ∀ v, 1 ≤ w v) (hq : q ≤ 4)
    (tri : ∀ a b c : ℂ, (a,b) ∈ darts S r → (b,c) ∈ darts S r →
        (c,a) ∈ darts S r → q ≤ w a + w b + w c)
    (a : Values S (U S r k)) (ha : a ∈ labels (darts S r) (face S r k)) :
    q ≤ ∑ d ∈ active (darts S r) (face S r k) with face S r k d = a, w d.1 := by
  let D := darts S r
  let L := face S r k
  let B := (active D L).filter (fun d => L d = a)
  have mem (d : Edge) (hd : d ∈ B) : d ∈ D ∧ L d ≠ L d.swap ∧ L d = a := by
    obtain ⟨h,hh⟩ := Finset.mem_filter.mp hd
    obtain ⟨j,m⟩ := Finset.mem_filter.mp h
    exact ⟨j,m,hh⟩
  have follow (x y : ℂ) (hh : (x,y) ∈ B) :
      ∃ z : ℂ, (y,z) ∈ B ∧ x ≠ z ∧ y ≠ z := by
    obtain ⟨m,n,l⟩ := mem _ hh
    obtain ⟨⟨b,z⟩,h,bx,eq,j⟩ :=
      next_dart G (allFlows_balance S _) m n
    change b = y at bx
    subst b
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h,j⟩,eq.trans l⟩,?_,
      (mem_darts.mp h).2.2.1⟩
    intro e
    subst z
    exact n eq.symm
  obtain ⟨⟨x,y⟩,hd,eq⟩ := Finset.mem_image.mp ha
  have h₁ : (x,y) ∈ B := Finset.mem_filter.mpr ⟨hd,eq⟩
  have n₁ : x ≠ y := (mem_darts.mp (mem _ h₁).1).2.2.1
  obtain ⟨z,h₂,n₂,n₃⟩ := follow x y h₁
  obtain ⟨t,h₃,n₄,n₅⟩ := follow y z h₂
  let T : Finset Edge := {(x,y),(y,z),(z,t)}
  have sub : T ⊆ B := by
    intro d m
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> assumption
  have sum : ∑ d ∈ T, w d.1 = w x + w y + w z := by
    simp [T,n₁,n₂,n₃,add_assoc]
  change q ≤ ∑ d ∈ B, w d.1
  by_cases n : x = t
  · apply le_trans _ (Finset.sum_le_sum_of_subset sub)
    rw [sum]
    subst t
    exact tri x y z (mem _ h₁).1 (mem _ h₂).1 (mem _ h₃).1
  obtain ⟨b,h₄,_,_⟩ := follow z t h₃
  have nt : (t,b) ∉ T := by simp [T,Ne.symm n,Ne.symm n₄,Ne.symm n₅]
  have sub' : insert (t,b) T ⊆ B := Finset.insert_subset h₄ sub
  apply le_trans _ (Finset.sum_le_sum_of_subset sub')
  rw [Finset.sum_insert nt,sum]
  change q ≤ w t + (w x + w y + w z)
  exact hq.trans (by have := hw t; have := hw x; have := hw y; have := hw z; omega)

/-- A weighted form of the elementary plane graph edge bound. The
cardinality on the left counts both orientations of every edge. -/
theorem weighted_count (P : packed S) (R : r ≤ 52) (w : ℂ → ℕ) (q : ℕ)
    (hw : ∀ v, 1 ≤ w v) (hq : q ≤ 4)
    (tri : ∀ a b c : ℂ, (a,b) ∈ darts S r → (b,c) ∈ darts S r →
        (c,a) ∈ darts S r → q ≤ w a + w b + w c) :
    q * (darts S r).card ≤ 2 * (q * S.card + ∑ d ∈ darts S r, w d.1) := by
  obtain ⟨k,hk⟩ := exists_regular S
  have G : Drawing S r k := ⟨P,R,hk⟩
  let D := darts S r
  let L := face S r k
  let B := labels D L
  have n : q * B.card ≤ ∑ d ∈ D, w d.1 := by
    calc
      _ = ∑ _a ∈ B, q := by rw [Finset.sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ a ∈ B, ∑ d ∈ active D L with L d = a, w d.1 :=
        Finset.sum_le_sum fun a ha => class_cost G w q hw hq tri a ha
      _ = ∑ d ∈ active D L, w d.1 :=
        Finset.sum_fiberwise_of_maps_to (fun _ h => Finset.mem_image_of_mem L h) _
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [darts_card G, mul_left_comm]
  apply Nat.mul_le_mul_left
  have b : (U S r k).card ≤ S.card + B.card := face_rank S r k
  exact (Nat.mul_le_mul_left q b).trans (by rw [Nat.mul_add]; exact Nat.add_le_add_left n _)

theorem six_average (P : packed S) (R : r ≤ 52) : (darts S r).card ≤ 6 * S.card := by
  have t := weighted_count P R (fun _ => 1) 3 (fun _ => le_rfl) (by decide)
      (fun _ _ _ _ _ _ => le_rfl)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at t
  omega

def adj (S : Finset ℂ) (r : ℝ) (c : ℂ) :=
  S.filter (fun d => c ≠ d ∧ dist c d ^ 2 < r)
theorem mem_adj {c d : ℂ} : d ∈ adj S r c ↔ d ∈ S ∧ c ≠ d ∧ dist c d ^ 2 < r :=
  Finset.mem_filter

theorem sum_darts {A : Type} [AddCommMonoid A] (S : Finset ℂ) (r : ℝ) (w : Edge → A) :
    ∑ d ∈ darts S r, w d = ∑ c ∈ S, ∑ d ∈ adj S r c, w (c,d) := by
  simp only [darts, adj, Finset.sum_filter, Finset.sum_product]

theorem degree_sum (S : Finset ℂ) (r : ℝ) : ∑ c ∈ S, (adj S r c).card = (darts S r).card := by
  simpa using (sum_darts S r (fun _ => (1:ℕ))).symm

end Honey.Sweep
end
