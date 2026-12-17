import Honeycomb39

/-!
# A second, arithmetic proof of the short-triangle obstruction

This proof follows the two cases in the manuscript. It is independent
of the displacement list and of the finite check in FullTriangle.lean.
All lattice coordinates refer to doubled centers unless stated otherwise.
-/
namespace Honey.Parity
set_option maxHeartbeats 1600000

private lemma sq_mod (x : ℤ) : x^2 % 3 = 0 ∧ x%3 = 0 ∨ x^2 % 3 = 1 ∧ x%3 ≠ 0 := by
  have e : (x%3)^2 % 3 = x^2 % 3 := (Int.mod_modEq x 3).pow 2
  rcases (show x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 by omega) with h|h|h <;>
    rw [h] at e <;> norm_num at e <;> omega

lemma mod_three (x y : ℤ) :
    (iq x y % 3 = 0 ∧ (x+y)%3 = 0) ∨ (iq x y % 3 = 1 ∧ (x+y)%3 ≠ 0) := by
  have eq : iq x y = (x+y)^2 + (-(x*y))*3 := by unfold iq; ring
  rw [eq,Int.add_mul_emod_self_right]
  exact sq_mod (x+y)

lemma even_pair {x y : ℤ} (h : iq x y % 2 = 0) : x%2 = 0 ∧ y%2 = 0 := by
  have a := Int.mod_modEq x 2
  have b := Int.mod_modEq y 2
  have e : iq (x%2) (y%2) % 2 = iq x y % 2 :=
    ((a.pow 2).sub (a.mul b)).add (b.pow 2)
  rw [h] at e
  rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with i|i <;>
    rcases (show y%2 = 0 ∨ y%2 = 1 by omega) with j|j <;>
    rw [i,j] at e <;> norm_num [iq] at e
  omega

lemma quarter {x y : ℤ} (h : iq x y % 2 = 0) :
    iq x y = 4 * iq (x/2) (y/2) := by
  obtain ⟨a,b⟩ := even_pair h
  have u : x = 2*(x/2) := by omega
  have v : y = 2*(y/2) := by omega
  calc
    _ = iq (2*(x/2)) (2*(y/2)) := congrArg₂ iq u v
    _ = _ := by unfold iq; ring

private lemma no_159 (x y : ℤ) : iq x y ≠ 159 := by
  intro h
  have H := mod_three x y
  let k := (x+y)/3
  have hy : y = 3*k - x := by dsimp [k]; omega
  have m : 53 = x^2 - 3*x*k + 3*k^2 := by
    have e : iq x (3*k-x) = 159 := by rw [← hy,h]
    unfold iq at e
    linarith
  have q : x^2 = 53 + 3*(x*k-k^2) := by linarith
  have z := sq_mod x
  omega

/-- Only two squared lengths occur between doubled centers on a short edge. -/
theorem two_lengths {x y : ℤ} (lo : 156 ≤ iq x y) (hi : iq x y < 163) :
    iq x y = 156 ∨ iq x y = 157 := by
  have t := mod_three x y
  have v := no_159 x y
  by_contra! h
  have h₁ := quarter (x:=x) (y:=y) (by omega)
  have h₂ := quarter (x:=x/2) (y:=y/2) (by omega)
  have h₃ := quarter (x:=(x/2)/2) (y:=(y/2)/2) (by omega)
  omega


def d (p q : ZPt) : ℤ := iq (p.1-q.1) (p.2-q.2)
def colour (p : ZPt) : ℤ := (p.1+p.2)%3
def integral_contact (p q : ZPt) : Prop :=
  (p.1+q.1)%4 = 0 ∧ (p.2+q.2)%4 = 0

private lemma edge_colour {p q : ZPt} (lo : 156 ≤ d p q) (hi : d p q < 163) :
    (d p q = 156 ∧ colour p = colour q) ∨
    (d p q = 157 ∧ colour p ≠ colour q) := by
  unfold d colour at *
  have e := two_lengths lo hi
  have a := mod_three (p.1-q.1) (p.2-q.2)
  omega

/-- The altitude to the side of squared length 156 would be an integral
lattice vector of squared length 118. -/
theorem two_colours {p q r : ZPt} (a : d p q = 156) (b : d q r = 157)
    (c : d r p = 157) : False := by
  let x := 2*r.1-p.1-q.1
  let y := 2*r.2-p.2-q.2
  have h : iq x y = 472 := by
    calc
      _ = 2*d r p + 2*d q r - d p q := by unfold x y d iq; ring
      _ = _ := by rw [a,b,c]; norm_num
  have k := quarter (x:=x) (y:=y) (by omega)
  have m : iq (x/2) (y/2) = 118 := by omega
  have l := quarter (x:=x/2) (y:=y/2) (by omega)
  omega

private lemma tangent_parity {p q : ZPt} (h : d p q = 156) :
    (p.1-q.1)%2 = 0 ∧ (p.2-q.2)%2 = 0 ∧
    ((p.1-q.1)%4 ≠ 0 ∨ (p.2-q.2)%4 ≠ 0) := by
  unfold d at h
  have e : iq (p.1-q.1) (p.2-q.2)%2 = 0 := by omega
  obtain ⟨a,b⟩ := even_pair e
  have i := quarter e
  by_contra! u
  have v : iq ((p.1-q.1)/2) ((p.2-q.2)/2)%2 = 0 := by
    have k : (p.1-q.1)/2 = 2*((p.1-q.1)/4) := by omega
    have l : (p.2-q.2)/2 = 2*((p.2-q.2)/4) := by omega
    rw [k,l]
    have m (x y : ℤ) : iq (2*x) (2*y) = 4*iq x y := by unfold iq; ring
    rw [m]
    omega
  omega

/-- With one colour, the three side vectors between original centres
have all three nonzero parities. One of the tangencies is integral. -/
theorem one_colour {p q r : ZPt} (hp : p.1%2 ≠ 0 ∨ p.2%2 ≠ 0)
    (a : d p q = 156) (b : d q r = 156) (c : d r p = 156) :
    integral_contact p q ∨ integral_contact q r ∨ integral_contact r p := by
  have i := tangent_parity a
  have j := tangent_parity b
  have k := tangent_parity c
  unfold integral_contact
  omega

/-- For a short edge, a lattice point of tangency would have to be
a honeycomb vertex, since its coordinate sum does not vanish mod 3. -/
private lemma short_pair {S : Finset ℂ} {F : ℂ → Finset ZPt} (H : Assignment S F)
    {c d' : ℂ} (hc : c ∈ S) (hd : d' ∈ S) (hne : c ≠ d')
    (nc : 26 ≤ (F c).card) (nd : 26 ≤ (F d').card)
    {p q : ZPt} (ec : c = half p) (ed : d' = half q) (vp : vertex p)
    (near : 4 * dist c d' ^ 2 < 163) :
    ((d p q = 156 ∧ colour p = colour q) ∨
     (d p q = 157 ∧ colour p ≠ colour q)) ∧
    (d p q = 156 → ¬ integral_contact p q) := by
  have ec' : c = half ((0:ZPt)+p) := by rw [zero_add,ec]
  have ed' : d' = half ((0:ZPt)+q) := by rw [zero_add,ed]
  have comp := Short.pair (p:=0) (r:=0) (w:=p) (u:=q) ⟨rfl,rfl,rfl⟩
    (ec' ▸ H.inside c hc : holds (half ((0:ZPt)+p)) (F c))
    (ed' ▸ H.inside d' hd : holds (half ((0:ZPt)+q)) (F d'))
    nc nd (H.disj c hc d' hd hne)
    (by rw [← ec',← ed']; exact H.sep c hc d' hd hne)
  have hi : d p q < 163 := by
    rw [ec,ed,half_dist] at near
    unfold d
    exact_mod_cast near
  have side := edge_colour comp.1 hi
  refine ⟨side,?_⟩
  intro a m
  have eq : colour p = colour q := (side.resolve_right (by rintro ⟨w,_⟩; omega)).2
  obtain ⟨x,y⟩ := m
  have hc0 := comp.2 a (by simpa using x) (by simpa using y)
  simp only [Prod.fst_zero,Prod.snd_zero,zero_add,mul_zero] at hc0
  unfold colour at eq
  unfold vertex at vp
  omega

/-- Every short triangle has at least one deficient vertex. -/
theorem no_full_triangle {S : Finset ℂ} {F : ℂ → Finset ZPt} (H : Assignment S F)
    {c d' e : ℂ} (hc : c ∈ S) (hd : d' ∈ S) (he : e ∈ S)
    (hcd : c ≠ d') (hce : c ≠ e) (hde : d' ≠ e)
    (nc : 26 ≤ (F c).card) (nd : 26 ≤ (F d').card) (ne : 26 ≤ (F e).card)
    (d₁ : 4 * dist c d' ^ 2 < 163) (d₂ : 4 * dist c e ^ 2 < 163) :
    163 ≤ 4 * dist d' e ^ 2 := by
  by_contra! d₃
  obtain ⟨p,ep,hp,vp⟩ := (full (H.inside c hc) nc).2
  obtain ⟨q,eq,_,vq⟩ := (full (H.inside d' hd) nd).2
  obtain ⟨r,er,_,vr⟩ := (full (H.inside e he) ne).2
  obtain ⟨a,x⟩ := short_pair H hc hd hcd nc nd ep eq vp d₁
  obtain ⟨b,y⟩ := short_pair H hd he hde nd ne eq er vq d₃
  obtain ⟨g,z⟩ := short_pair H he hc hce.symm ne nc er ep vr (by rwa [dist_comm])
  rcases a with ⟨a,ha⟩|⟨a,ha⟩ <;> rcases b with ⟨b,hb⟩|⟨b,hb⟩ <;>
    rcases g with ⟨g,hg⟩|⟨g,hg⟩
  · exact (one_colour hp a b g).elim (x a) (fun h => h.elim (y b) (z g))
  · exact hg (hb.symm.trans ha.symm)
  · exact hb (ha.symm.trans hg.symm)
  · exact two_colours a b g
  · exact ha (hg.symm.trans hb.symm)
  · exact two_colours b g a
  · exact two_colours g a b
  · unfold colour at ha hb hg
    unfold vertex at vp vq vr
    omega

end Honey.Parity
