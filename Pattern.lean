import Rectangle

/-!
The periodic packing with centre offset (1/2,0) and periods (7,2), (5,7).
Distances are tested at unit radius. The quotient of the triangular lattice
by the period lattice is identified with ℤ/39ℤ by (i,j) ↦ 7i − 5j.
-/

noncomputable section
namespace Honey.Pattern
open Real Set

/-- A period vector in oblique coordinates. -/
def period (a b : ℤ) : ZPt := (7*a + 5*b, 2*a + 7*b)

/-- The residue of an index pair modulo the period lattice. -/
def residue (p : ZPt) : ℤ := (7*p.1 - 5*p.2) % 39

theorem same_class (p q : ZPt) :
    residue p = residue q ↔ ∃ a b : ℤ, p - q = period a b := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  simp only [residue, period, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  constructor
  · intro h
    let a := (7*i - 5*j)/39 - (7*k - 5*l)/39
    refine ⟨a, 22*a - 4*(i-k) + 3*(j-l), ?_, ?_⟩ <;> dsimp [a] <;> omega
  · rintro ⟨a,b,h₁,h₂⟩
    omega

/-- A centre in the original coordinates, at unit disk radius. -/
def centre (u : ZPt) : ℂ := (scale:ℂ) * half (1+2*u.1, 2*u.2)

def centres : Set ℂ := {c | ∃ a b : ℤ, c = centre (period a b)}

private theorem scale_sq (z w : ℂ) :
    39 * dist ((scale:ℂ)*z) ((scale:ℂ)*w) ^ 2 = 4 * dist z w ^ 2 := by
  have hs : scale ^ 2 = 4 / 39 := by
    rw [scale, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hp : 0 < scale := by unfold scale; positivity
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hp, mul_pow, hs]
  ring

/-- The squared distance between two centres in terms of their coefficients. -/
theorem centre_dist (a b c d : ℤ) :
    dist (centre (period a b)) (centre (period c d)) ^ 2 =
      (4:ℝ) * (((a:ℝ)-c)^2 + ((a:ℝ)-c)*((b:ℝ)-d) + ((b:ℝ)-d)^2) := by
  unfold centre period
  apply mul_left_cancel₀ (show (39:ℝ) ≠ 0 by norm_num)
  rw [scale_sq,half_dist]
  simp only [iq]
  push_cast
  ring

theorem packing :
    centres.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1)) := by
  rintro _ ⟨a,b,rfl⟩ _ ⟨c,d,rfl⟩ hne
  have hpos : 1 ≤ (a-c)^2 + (a-c)*(b-d) + (b-d)^2 := by
    by_contra! h
    have hz : (a-c)^2 + (a-c)*(b-d) + (b-d)^2 ≤ 0 := by omega
    have ha : a = c := by nlinarith [sq_nonneg ((a-c)+2*(b-d))]
    have hb : b = d := by nlinarith [sq_nonneg (2*(a-c)+(b-d))]
    exact hne (by rw [ha,hb])
  have hreal : (1:ℝ) ≤ ((a:ℝ)-c)^2 + ((a:ℝ)-c)*((b:ℝ)-d) + ((b:ℝ)-d)^2 := by
    exact_mod_cast hpos
  change Disjoint (interior (Metric.closedBall _ 1)) (interior (Metric.closedBall _ 1))
  rw [interior_closedBall _ one_ne_zero,interior_closedBall _ one_ne_zero]
  apply Metric.ball_disjoint_ball
  have h := centre_dist a b c d
  nlinarith [dist_nonneg (x:=centre (period a b)) (y:=centre (period c d))]

/-- The 26 indices in the disk at (1/2,0). -/
def central : Finset ZPt :=
  {(-3,-2),(-3,-1),(-2,-3),(-2,-2),(-2,0),(-2,1),(-1,-3),(-1,-1),(-1,0),(-1,2),
    (0,-2),(0,-1),(0,1),(0,2),(1,-2),(1,0),(1,1),(1,3),(2,-1),(2,0),(2,2),(2,3),
    (3,-1),(3,1),(3,2),(4,1)}

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem central_card : central.card = 26 := by decide +kernel

theorem central_holds : holds (half (1,0)) central := by
  have h : ∀ p ∈ central, (p.1+p.2)%3 ≠ 0 ∧ iq (2*p.1-1) (2*p.2-0) ≤ 39 := by
    decide +kernel
  intro p hp
  obtain ⟨hv,hi⟩ := h p hp
  refine ⟨hv, ?_⟩
  have hd := pt_dist p (1,0)
  have hi' : (iq (2*p.1-1) (2*p.2-0):ℝ) ≤ 39 := by exact_mod_cast hi
  change 4 * dist (pt p) (half (1,0)) ^ 2 = (iq (2*p.1-1) (2*p.2-0):ℝ) at hd
  linarith

/-- The exact residue set of the central disk. -/
theorem central_residues :
    central.image residue =
      (Finset.Ico (0:ℤ) 39).filter (fun r => r%3 ≠ 0 ∧ r ≠ 13) := by
  decide +kernel

/-- The only repeated class in the central disk is the pair of antipodes
(-3,-1) and (4,1). Both appear on the closed disk boundary. -/
theorem repeated_pair :
    ∀ p ∈ central, ∀ q ∈ central, p ≠ q → residue p = residue q →
      (p = (-3,-1) ∧ q = (4,1)) ∨ (p = (4,1) ∧ q = (-3,-1)) := by
  decide +kernel

private theorem in_disk (p u : ZPt) :
    Block.located p ∈ Metric.closedBall (centre u) 1 ↔
      dist (pt (p-u)) (half (1,0)) ^ 2 ≤ 39/4 := by
  have hd : 39 * dist (Block.located p) (centre u) ^ 2 =
      4 * dist (pt (p-u)) (half (1,0)) ^ 2 := by
    rw [Block.located,centre,scale_sq,pt_dist,pt_dist]
    simp only [Prod.fst_sub,Prod.snd_sub,iq]
    push_cast
    ring
  rw [Metric.mem_closedBall]
  constructor <;> intro h <;>
    nlinarith [dist_nonneg (x:=Block.located p) (y:=centre u)]

/-- Precisely one of the 26 honeycomb residue classes is missed by the packing. -/
theorem covered_iff (p : ZPt) (hp : vertex p) :
    Block.located p ∈ ⋃ c ∈ centres, Metric.closedBall c 1 ↔ (7*p.1-5*p.2)%39 ≠ 13 := by
  change _ ↔ residue p ≠ 13
  constructor
  · intro hz
    obtain ⟨_,⟨a,b,rfl⟩,h⟩ := mem_iUnion₂.mp hz
    let q := p - period a b
    have hv : vertex q := by
      unfold vertex at *
      simp only [q,period,Prod.fst_sub,Prod.snd_sub]
      omega
    have hq : q ∈ central :=
      saturated central_holds central_card.ge hv ((in_disk _ _).mp h)
    have he : residue p = residue q :=
      (same_class p q).mpr ⟨a,b,by simp [q]⟩
    have hm := Finset.mem_image_of_mem residue hq
    rw [central_residues,← he] at hm
    exact (Finset.mem_filter.mp hm).2.2
  · intro hr
    have hm : residue p ∈ central.image residue := by
      rw [central_residues,Finset.mem_filter,Finset.mem_Ico]
      refine ⟨?_,?_,hr⟩ <;> unfold vertex at hp <;> unfold residue <;> omega
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hm
    obtain ⟨a,b,hab⟩ := (same_class p q).mp eq.symm
    refine mem_iUnion₂.mpr ⟨centre (period a b),⟨a,b,rfl⟩, (in_disk _ _).mpr ?_⟩
    rw [← hab,sub_sub_cancel]
    exact (central_holds q hq).2

end Honey.Pattern
end
