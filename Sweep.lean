import Honeycomb39

/-!
# A straight-line drawing and a generic sweep

At our scale two vertices are separated by squared distance 39. Every
edge used below has squared length < 52. Choose an affine x-coordinate
that distinguishes all the vertices. The height order of two edges
cannot reverse during a sweep. No general planar embedding theorem
or topological assumption is used.
-/
noncomputable section
namespace Honey.Sweep
open scoped Classical

abbrev Edge := ℂ × ℂ

def darts (S : Finset ℂ) (r : ℝ) :=
  (S ×ˢ S).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 ^ 2 < r)

theorem mem_darts {S : Finset ℂ} {r : ℝ} {e : Edge} :
    e ∈ darts S r ↔ e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 ∧ dist e.1 e.2 ^ 2 < r := by
  simp only [darts, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem swap_dart {S : Finset ℂ} {r : ℝ} {e : Edge} (he : e ∈ darts S r) :
    e.swap ∈ darts S r := by
  obtain ⟨a,b,c,d⟩ := mem_darts.mp he
  exact mem_darts.mpr ⟨b,a,c.symm, by simpa only [Prod.fst_swap,Prod.snd_swap,dist_comm] using d⟩

def X (k : ℝ) (v : ℂ) := v.re + k*v.im
def regular (S : Finset ℂ) (k : ℝ) := Set.InjOn (X k) (S : Set ℂ)

theorem exists_regular (S : Finset ℂ) : ∃ k, regular S k := by
  obtain ⟨k,hk⟩ := Finset.exists_notMem ((S ×ˢ S).image fun e =>
    (e.2.re-e.1.re) / (e.1.im-e.2.im))
  refine ⟨k, ?_⟩
  intro v hv w hw eq
  unfold X at eq
  by_cases hy : v.im = w.im
  · exact Complex.ext (by rw [hy] at eq; linarith) hy
  apply False.elim
  apply hk
  refine Finset.mem_image.mpr ⟨(v,w), Finset.mem_product.mpr ⟨hv,hw⟩, ?_⟩
  exact (div_eq_iff (sub_ne_zero.mpr hy)).mpr (by linarith)

def lo (k : ℝ) (e : Edge) := X k e.1
def hi (k : ℝ) (e : Edge) := X k e.2
def slope (k : ℝ) (e : Edge) := (e.2.im-e.1.im)/(hi k e-lo k e)
def Y (k : ℝ) (e : Edge) (x : ℝ) := e.1.im + slope k e * (x-lo k e)
def U (S : Finset ℂ) (r k : ℝ) :=
  (darts S r).filter (fun e => lo k e < hi k e)

structure Drawing (S : Finset ℂ) (r k : ℝ) : Prop where
  pack : packed S
  rad : r ≤ 52
  inj : regular S k

variable {S : Finset ℂ} {r k : ℝ} {d e : Edge}

theorem mem_U :
    e ∈ U S r k ↔ e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 ∧
      dist e.1 e.2 ^ 2 < r ∧ lo k e < hi k e := by
  simp only [U, Finset.mem_filter, mem_darts, and_assoc]

theorem y_lo (k : ℝ) (e : Edge) : Y k e (lo k e) = e.1.im := by simp [Y]

theorem y_hi (he : e ∈ U S r k) : Y k e (hi k e) = e.2.im := by
  have hl := (Finset.mem_filter.mp he).2
  rw [Y,slope,div_mul_cancel₀ _ (sub_ne_zero.mpr hl.ne')]
  ring

theorem y_end (he : e ∈ U S r k) (x : ℝ) :
    Y k e x = e.2.im + slope k e * (x-hi k e) := by
  have h := y_hi he
  unfold Y at *
  linarith

def atX (k : ℝ) (e : Edge) (x : ℝ) : ℂ :=
  ⟨x - k * Y k e x, Y k e x⟩

private theorem xy_sq (a b : ℂ) :
    dist a b ^ 2 = (a.re-b.re)^2 + (a.im-b.im)^2 := by
  rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]

/-- Interpolation and the variance identity, including both endpoints. -/
theorem variance (he : e ∈ U S r k) {x : ℝ} (ha : lo k e ≤ x) (hb : x ≤ hi k e) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ∀ v : ℂ, (1-t) * dist v e.1 ^ 2 + t * dist v e.2 ^ 2 =
      dist v (atX k e x) ^ 2 + t*(1-t)*dist e.1 e.2 ^ 2 := by
  have lt : lo k e < hi k e := (Finset.mem_filter.mp he).2
  have pos : 0 < hi k e-lo k e := by linarith
  let t := (x-lo k e)/(hi k e-lo k e)
  have tx : t * (hi k e-lo k e) = x-lo k e := div_mul_cancel₀ _ pos.ne'
  have ty : Y k e x = (1-t)*e.1.im + t*e.2.im := by
    dsimp [Y,slope,t]
    field_simp
    ring
  have tr : x - k * Y k e x = (1-t)*e.1.re + t*e.2.re := by
    rw [ty]
    unfold lo hi X at tx
    linarith
  refine ⟨t,div_nonneg (by linarith) pos.le,(div_le_iff₀ pos).mpr (by linarith),?_⟩
  intro v
  simp only [xy_sq,atX]
  rw [tr,ty]
  ring

theorem far (G : Drawing S r k) (he : e ∈ U S r k) {x : ℝ}
    (ha : lo k e ≤ x) (hb : x ≤ hi k e)
    {v : ℂ} (hv : v ∈ S) (h₁ : v ≠ e.1) (h₂ : v ≠ e.2) :
    26 ≤ dist v (atX k e x) ^ 2 := by
  obtain ⟨t,ht,hu,hm⟩ := variance he ha hb
  obtain ⟨a,b,_,s,_⟩ := mem_U.mp he
  have h := mul_le_mul_of_nonneg_left (G.pack _ hv _ a h₁) (sub_nonneg.mpr hu)
  have h' := mul_le_mul_of_nonneg_left (G.pack _ hv _ b h₂) ht
  have cut := mul_le_mul_of_nonneg_left (s.le.trans G.rad)
    (mul_nonneg ht (sub_nonneg.mpr hu))
  nlinarith only [h,h',hm v,cut,sq_nonneg (t-1/2)]

theorem order_ne (G : Drawing S r k) (hd : d ∈ U S r k) (he : e ∈ U S r k)
    (h₁ : d.1 ≠ e.1) (h₂ : d.1 ≠ e.2) (h₃ : d.2 ≠ e.1) (h₄ : d.2 ≠ e.2)
    {x : ℝ} (a : lo k d ≤ x) (b : x ≤ hi k d) (c : lo k e ≤ x) (f : x ≤ hi k e) :
    Y k d x ≠ Y k e x := by
  intro eq
  have same : atX k d x = atX k e x := by simp only [atX,eq]
  obtain ⟨p,q,_,s,_⟩ := mem_U.mp hd
  have h := far G he c f p h₁ h₂
  have h' := far G he c f q h₃ h₄
  obtain ⟨t,ht,hu,hm⟩ := variance hd a b
  have H := hm (atX k d x)
  rw [dist_self,same,dist_comm (atX k e x) d.1,dist_comm (atX k e x) d.2] at H
  have cut := mul_le_mul_of_nonneg_left (s.le.trans G.rad)
    (mul_nonneg ht (sub_nonneg.mpr hu))
  nlinarith only [H,cut,sq_nonneg (t-1/2),mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left h' ht]

theorem order_same (G : Drawing S r k) (hd : d ∈ U S r k) (he : e ∈ U S r k)
    (h₁ : d.1 ≠ e.1) (h₂ : d.1 ≠ e.2) (h₃ : d.2 ≠ e.1) (h₄ : d.2 ≠ e.2)
    {x y : ℝ} (ax : lo k d ≤ x) (bx : lo k e ≤ x) (ay : y ≤ hi k d)
    (by' : y ≤ hi k e) (hxy : x ≤ y) :
    Y k d x < Y k e x ↔ Y k d y < Y k e y := by
  let f := fun z => Y k d z - Y k e z
  have cont : ContinuousOn f (Set.Icc x y) := by unfold f Y; fun_prop
  have nz : (0:ℝ) ∉ f '' Set.Icc x y := by
    rintro ⟨z,⟨hz,hz'⟩,eq⟩
    exact order_ne G hd he h₁ h₂ h₃ h₄ (ax.trans hz) (hz'.trans ay)
      (bx.trans hz) (hz'.trans by') (sub_eq_zero.mp eq)
  constructor
  · intro h
    by_contra! g
    exact nz (intermediate_value_Icc hxy cont ⟨sub_nonpos.mpr h.le,sub_nonneg.mpr g⟩)
  · intro h
    by_contra! g
    exact nz (intermediate_value_Icc' hxy cont ⟨sub_nonpos.mpr h.le,sub_nonneg.mpr g⟩)


theorem no_vertex (G : Drawing S r k) (he : e ∈ U S r k) {v : ℂ}
    (hv : v ∈ S) (hl : lo k e < X k v) (hr : X k v < hi k e) :
    Y k e (X k v) ≠ v.im := by
  intro eq
  have h := far G he hl.le hr.le hv
      (fun h => hl.ne (congrArg (X k) h.symm)) (fun h => hr.ne (congrArg (X k) h))
  have hp : atX k e (X k v) = v := by
    apply Complex.ext
    · change X k v - k * Y k e (X k v) = v.re
      rw [eq,X]
      ring
    exact eq
  rw [hp,dist_self] at h
  norm_num at h

theorem equal_lines (G : Drawing S r k) (hd : d ∈ U S r k) (he : e ∈ U S r k)
    (h : ∀ x, Y k d x = Y k e x) (shared : d.1 = e.1 ∨ d.2 = e.2) : d = e := by
  obtain ⟨a,b,_,_,s⟩ := mem_U.mp hd
  obtain ⟨c,f,_,_,t⟩ := mem_U.mp he
  rcases shared with eq|eq
  · have eqx : lo k d = lo k e := congrArg (X k) eq
    rcases lt_trichotomy (hi k d) (hi k e) with lt|same|gt
    · exact (no_vertex G he b (eqx ▸ s : lo k e < hi k d) lt
        ((h _).symm.trans (y_hi hd))).elim
    · exact Prod.ext eq (G.inj b f same)
    · exact (no_vertex G hd f (eqx.symm ▸ t : lo k d < hi k e) gt
        ((h _).trans (y_hi he))).elim
  · have eqx : hi k d = hi k e := congrArg (X k) eq
    rcases lt_trichotomy (lo k d) (lo k e) with lt|same|gt
    · exact (no_vertex G hd c lt (eqx.symm ▸ t : lo k e < hi k d)
        ((h _).trans (y_lo _ _))).elim
    · exact Prod.ext (G.inj a c same) eq
    · exact (no_vertex G he a gt (eqx ▸ s : lo k d < hi k e)
        ((h _).symm.trans (y_lo _ _))).elim

theorem slope_inj₁ (G : Drawing S r k) (hd : d ∈ U S r k) (he : e ∈ U S r k)
    (ha : d.1 = e.1) (hs : slope k d = slope k e) : d = e := by
  refine equal_lines G hd he (fun x => ?_) (Or.inl ha)
  simp only [Y,lo,ha,hs]

theorem slope_inj₂ (G : Drawing S r k) (hd : d ∈ U S r k) (he : e ∈ U S r k)
    (ha : d.2 = e.2) (hs : slope k d = slope k e) : d = e := by
  refine equal_lines G hd he (fun x => ?_) (Or.inr ha)
  rw [y_end hd, y_end he, hs, hi, hi, ha]

end Honey.Sweep
end
