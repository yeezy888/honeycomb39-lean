import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The critical honeycomb spacing 2 / √39

A self-contained proof of non-coverability for §7, Question 1 of
Kittipassorn, Phetmak and Sriamorn, arXiv:2611.16894v1.

Main statement: Honey.not_coverable, at the end of this file.
Only mathlib is imported. All numerical computations use exact arithmetic.
The arguments between sections 1 and 9 use honeycomb edge length 1.
In section 10 the disks have radius 1, as in the original question.

Checked on Lean 4.31.0 and mathlib v4.31.0.
-/

/-! ## 1. Coordinates and elementary distance identities -/

/-! The triangular grid has basis 1, exp(2πi/3). All centres are arbitrary complex numbers. -/
noncomputable section
namespace Honey
open Real

abbrev ZPt := ℤ × ℤ

def emb (x y : ℝ) : ℂ := ⟨x - y/2, √3 * y / 2⟩
def pt (p : ZPt) := emb p.1 p.2
def half (p : ZPt) := emb (p.1/2 : ℝ) (p.2/2 : ℝ)
def vertex (p : ZPt) : Prop := (p.1 + p.2) % 3 ≠ 0
def quad (x y : ℝ) := x^2 - x*y + y^2
def iq (x y : ℤ) := x^2 - x*y + y^2
def holds (z : ℂ) (s : Finset ZPt) :=
  ∀ p ∈ s, vertex p ∧ dist (pt p) z ^ 2 ≤ 39/4
def packed (S : Finset ℂ) :=
  ∀ c ∈ S, ∀ d ∈ S, c ≠ d → 39 ≤ dist c d ^ 2

theorem sq3 : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
theorem sqrt3pos : 0 < √3 := by positivity

theorem emb_surj (z : ℂ) : ∃ x y, z = emb x y := by
  refine ⟨z.re + z.im / √3, 2 * z.im / √3, ?_⟩
  have h := sqrt3pos.ne'
  apply Complex.ext
  · simp [emb]; ring
  · simp [emb]; field_simp

theorem emb_dist (x y a b : ℝ) :
    dist (emb x y) (emb a b) ^ 2 = quad (x-a) (y-b) := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp only [emb, Complex.sub_re, Complex.sub_im, quad]
  linear_combination ((y-b)^2/4) * sq3

theorem quad_bounds {x y : ℝ} (h : quad x y ≤ 39/4) :
    (-4 < x ∧ x < 4) ∧ (-4 < y ∧ y < 4) ∧ (-4 < x-y ∧ x-y < 4) := by
  unfold quad at h
  have a : x^2 ≤ 13 := by nlinarith [sq_nonneg (x-2*y)]
  have b : y^2 ≤ 13 := by nlinarith [sq_nonneg (y-2*x)]
  have c : (x-y)^2 ≤ 13 := by nlinarith [sq_nonneg (x+y)]
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> nlinarith

theorem half_dist (p q : ZPt) :
    4 * dist (half p) (half q) ^ 2 = (iq (p.1-q.1) (p.2-q.2) : ℝ) := by
  rw [half, half, emb_dist, quad, iq]
  push_cast
  ring

theorem pt_dist (p q : ZPt) :
    4 * dist (pt p) (half q) ^ 2 = (iq (2*p.1-q.1) (2*p.2-q.2) : ℝ) := by
  rw [pt, half, emb_dist, quad, iq]
  push_cast
  ring

end Honey
end

/-! ## 2. Six matching certificates -/

section
/-! Six finite certificates for the two possible triangular halves of a unit
coordinate box and the three residues of its lower corner. -/
namespace Honey
namespace Tables
abbrev Edge := ZPt × ZPt

def small : List ℤ := [-3,-2,-1,0,1,2,3,4]
def low (k : Bool) : ℤ := if k then -3 else -4
def box (r : ℤ) (k : Bool) : List ZPt :=
  (small.flatMap fun i => small.map fun j => (i,j)).filter fun p =>
    decide ((p.1+p.2+r)%3 ≠ 0 ∧ low k ≤ p.1-p.2 ∧ p.1-p.2 ≤ low k + 7)

def edges (r : ℤ) (k : Bool) : List Edge :=
  if r = 0 ∧ k = true then
    [((-3,-2),(4,3)),((-3,-1),(4,1)),((-2,-3),(3,4)),((-2,1),(3,-1)),((-1,-3),(4,4)),((-1,2),(4,0)),((1,-3),(1,4))] else
  if r = 0 ∧ k = false then
    [((-3,-2),(4,3)),((-3,-1),(4,4)),((-3,1),(2,-1)),((-2,-3),(3,4)),((-1,-3),(1,4)),((-1,3),(4,1)),((0,4),(1,-2))] else
  if r = 1 ∧ k = true then
    [((-3,-3),(4,2)),((-3,-2),(4,3)),((-3,0),(2,-2)),((-2,-3),(3,4)),((-1,2),(4,0)),((0,-3),(2,4)),((0,3),(1,-3))] else
  if r = 1 ∧ k = false then
    [((-3,-3),(2,4)),((-3,-2),(4,3)),((-3,0),(4,2)),((-3,1),(2,-1)),((-2,-3),(3,4)),((-2,2),(3,0)),((0,-3),(0,4))] else
  if r = 2 ∧ k = true then
    [((-3,-3),(2,4)),((-3,-1),(4,1)),((-3,0),(4,2)),((-2,1),(3,-1)),((-1,-3),(4,4)),((0,-3),(1,4)),((0,3),(2,-2))] else
  [((-3,-3),(2,4)),((-3,-1),(4,1)),((-3,0),(4,2)),((-2,2),(3,0)),((-1,-3),(4,4)),((-1,3),(1,-2)),((0,-3),(1,4))]

def hit (r : ℤ) (k : Bool) (u v : ℤ) : List ZPt :=
  (box r k).filter fun p => decide (iq (2*p.1-u) (2*p.2-v) ≤ 39)

abbrev apart (e f : Edge) :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

abbrev condition (r : ℤ) (k : Bool) (e : Edge) :=
  e.1 ∈ box r k ∧ e.2 ∈ box r k ∧
  39 ≤ iq (e.1.1-e.2.1) (e.1.2-e.2.2) ∧
  (let u := e.1.1+e.2.1
   let v := e.1.2+e.2.2
   let n := (hit r k u v).length
   n ≤ 26 ∧ (26 ≤ n → (u%2 ≠ 0 ∨ v%2 ≠ 0) ∧ (2*r+u+v)%3 ≠ 0))

abbrev cert (r : ℤ) (k : Bool) :=
  (box r k).length = 32 ∧ (edges r k).length = 7 ∧
  (edges r k).Pairwise apart ∧
  (edges r k).all (fun e => decide (condition r k e)) = true

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
theorem checked (r : ℤ) (hr : 0 ≤ r ∧ r ≤ 2) (k : Bool) : cert r k := by
  obtain ⟨hl,hu⟩ := hr
  interval_cases r <;> cases k <;> decide +kernel

theorem box_mem {r i j : ℤ} {k : Bool}
    (hi : -3 ≤ i ∧ i ≤ 4) (hj : -3 ≤ j ∧ j ≤ 4)
    (hij : low k ≤ i-j ∧ i-j ≤ low k + 7) (hv : (i+j+r)%3 ≠ 0) :
    (i,j) ∈ box r k := by
  have sm (x : ℤ) (h : -3 ≤ x ∧ x ≤ 4) : x ∈ small := by
    simp only [small, List.mem_cons, List.not_mem_nil]
    omega
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨i,sm i hi,List.mem_map.mpr ⟨j,sm j hj,rfl⟩⟩,decide_eq_true ⟨hv,hij⟩⟩

theorem force_pair {r : ℤ} {k : Bool} (hr : 0 ≤ r ∧ r ≤ 2)
    {s : Finset ZPt} (hs : s ⊆ (box r k).toFinset) (hn : 26 ≤ s.card) :
    ∃ e ∈ edges r k, e.1 ∈ s ∧ e.2 ∈ s := by
  obtain ⟨hb,he,hp,ha⟩ := checked r hr k
  have good (e) (h : e ∈ edges r k) : condition r k e :=
    of_decide_eq_true (List.all_eq_true.mp ha e h)
  by_contra! no
  let pick (e : Edge) := if e.1 ∈ s then e.2 else e.1
  have nd : ((edges r k).map pick).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply hp.imp
    intro e f h
    dsimp [pick]
    split <;> split <;> exact (by tauto)
  let t := ((edges r k).map pick).toFinset
  have tc : t.card = 7 := by rw [List.toFinset_card_of_nodup nd, List.length_map, he]
  have aux : ∀ p ∈ t, p ∈ (box r k).toFinset ∧ p ∉ s := by
    intro p h
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have g := good e hm
    dsimp [pick]
    split
    · exact ⟨List.mem_toFinset.mpr g.2.1, no e hm (by assumption)⟩
    · exact ⟨List.mem_toFinset.mpr g.1,by assumption⟩
  have hst : Disjoint t s := Finset.disjoint_left.mpr (fun _ h => (aux _ h).2)
  have sub : t ∪ s ⊆ (box r k).toFinset :=
    Finset.union_subset (fun _ h => (aux _ h).1) hs
  have ct := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [Finset.card_union_of_disjoint hst, tc, hb] at ct
  omega

end Tables
end Honey
end

/-! ## 3. Reduction for arbitrary real centres and the 26-point bound -/

noncomputable section
namespace Honey
open Tables

private theorem ibound {i : ℤ} {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1)
    (h : -4 < i-x ∧ i-x < 4) : -3 ≤ i ∧ i ≤ 4 := by
  have a : (-4:ℝ) < i := by linarith [h.1,hx.1]
  have b : (i:ℝ) < 5 := by linarith [h.2,hx.2]
  have c : (-4:ℤ) < i := by exact_mod_cast a
  have d : i < 5 := by exact_mod_cast b
  omega

private theorem in_box {x y : ℝ} {s : Finset ZPt} {r : ℤ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (h : ∀ p ∈ s, (p.1+p.2+r)%3 ≠ 0 ∧ quad (p.1-x) (p.2-y) ≤ 39/4) :
    s ⊆ (box r (decide (y ≤ x))).toFinset := by
  rintro ⟨i,j⟩ hm
  obtain ⟨hv,hq⟩ := h _ hm
  obtain ⟨hi,hj,hij⟩ := quad_bounds hq
  dsimp at hi hj hij hv
  apply List.mem_toFinset.mpr
  apply box_mem (ibound hx hi) (ibound hy hj) _ hv
  by_cases hb : y ≤ x
  · simp only [hb,decide_true,low,if_true]
    have m := ibound (i := i-j) (x := x-y) ⟨by linarith [hx.2,hy.1],by linarith [hx.2,hy.1]⟩
      (by push_cast; constructor <;> linarith [hij.1,hij.2])
    omega
  · simp only [hb,decide_false,low,Bool.false_eq_true,if_false]
    have m := ibound (i := j-i) (x := y-x) ⟨by linarith,by linarith [hy.2,hx.1]⟩
      (by push_cast; constructor <;> linarith [hij.1,hij.2])
    omega

private theorem diameter_midpoint {a b c d x y : ℝ} (h : quad (a-x) (b-y) ≤ 39/4)
    (g : quad (c-x) (d-y) ≤ 39/4) (e : 39 ≤ quad (a-c) (b-d)) :
    x = (a+c)/2 ∧ y = (b+d)/2 := by
  have hq : quad (a+c-2*x) (b+d-2*y) ≤ 0 := by
    unfold quad at *
    linarith
  unfold quad at hq
  have k : (a+c-2*x)^2 ≤ 0 := by nlinarith [sq_nonneg (a+c-2*x-2*(b+d-2*y))]
  have l : (b+d-2*y)^2 ≤ 0 := by nlinarith [sq_nonneg (b+d-2*y-2*(a+c-2*x))]
  constructor <;> nlinarith

private theorem local_full {x y : ℝ} {s : Finset ZPt} {r : ℤ}
    (hr : 0 ≤ r ∧ r ≤ 2) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (h : ∀ p ∈ s, (p.1+p.2+r)%3 ≠ 0 ∧ quad (p.1-x) (p.2-y) ≤ 39/4)
    (hn : 26 ≤ s.card) :
    s.card = 26 ∧ ∃ u v : ℤ, x = u/2 ∧ y = v/2 ∧
      (u%2 ≠ 0 ∨ v%2 ≠ 0) ∧ (2*r+u+v)%3 ≠ 0 := by
  let k := decide (y ≤ x)
  have hs := in_box hx hy h
  obtain ⟨e,he,h₁,h₂⟩ := force_pair hr hs hn
  have good : condition r k e :=
    of_decide_eq_true (List.all_eq_true.mp (checked r hr k).2.2.2 e he)
  let u := e.1.1 + e.2.1
  let v := e.1.2 + e.2.2
  have hdist := good.2.2.1
  unfold iq at hdist
  have eq : x = (u:ℝ)/2 ∧ y = (v:ℝ)/2 := by
    dsimp [u,v]
    push_cast
    apply diameter_midpoint (h _ h₁).2 (h _ h₂).2
    unfold quad
    exact_mod_cast hdist
  have sub : s ⊆ (hit r k u v).toFinset := by
    intro p hp
    apply List.mem_toFinset.mpr
    refine List.mem_filter.mpr ⟨List.mem_toFinset.mp (hs hp),decide_eq_true ?_⟩
    have m := (h p hp).2
    rw [eq.1,eq.2] at m
    have e₁ : 4 * quad (p.1-(u:ℝ)/2) (p.2-(v:ℝ)/2) =
        (iq (2*p.1-u) (2*p.2-v) : ℝ) := by
      unfold iq quad
      push_cast
      ring
    have m' : (iq (2*p.1-u) (2*p.2-v) : ℝ) ≤ 39 := by linarith
    exact_mod_cast m'
  have cnt := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  exact ⟨le_antisymm (cnt.trans good.2.2.2.1) hn,u,v,eq.1,eq.2,good.2.2.2.2 (hn.trans cnt)⟩

/-- A disk assigned 26 or more points has exactly 26. Its doubled centre
is an integer vector, not even in both entries and not a deleted vertex. -/
theorem full {z : ℂ} {s : Finset ZPt} (h : holds z s) (hn : 26 ≤ s.card) :
    s.card = 26 ∧ ∃ p : ZPt, z = half p ∧ (p.1%2 ≠ 0 ∨ p.2%2 ≠ 0) ∧ vertex p := by
  obtain ⟨x,y,rfl⟩ := emb_surj z
  let a := ⌊x⌋
  let b := ⌊y⌋
  let r := (a+b)%3
  let f := fun p : ZPt => (p.1-a,p.2-b)
  have inj : Function.Injective f := by
    intro p q e
    simpa [f,Prod.ext_iff] using e
  have ct : (s.image f).card = s.card := Finset.card_image_of_injective _ inj
  have hx : 0 ≤ x-a ∧ x-a ≤ 1 := ⟨sub_nonneg.mpr (Int.floor_le _),by
    exact (Int.fract_lt_one x).le⟩
  have hy : 0 ≤ y-b ∧ y-b ≤ 1 := ⟨sub_nonneg.mpr (Int.floor_le _),by
    exact (Int.fract_lt_one y).le⟩
  have aux : ∀ p ∈ s.image f, (p.1+p.2+r)%3 ≠ 0 ∧
      quad (p.1-(x-a)) (p.2-(y-b)) ≤ 39/4 := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hv,hd⟩ := h q hq
    dsimp [f,r]
    constructor
    · unfold vertex at hv
      omega
    · rw [pt,emb_dist] at hd
      push_cast
      simpa only [sub_sub_sub_cancel_right] using hd
  obtain ⟨hc,u,v,hu,hv,he,hr⟩ := local_full (r:=r) (by dsimp [r]; omega) hx hy aux (ct ▸ hn : 26 ≤ (s.image f).card)
  rw [ct] at hc
  refine ⟨hc, (2*a+u,2*b+v),?_,?_,?_⟩
  · simp only [half]
    push_cast
    congr 1 <;> linarith
  · dsimp; omega
  · unfold vertex; dsimp [r] at *; omega

theorem capacity {z : ℂ} {s : Finset ZPt} (h : holds z s) : s.card ≤ 26 := by
  rcases le_total s.card 26 with m | m
  · exact m
  exact (full h m).1.le

theorem saturated {z : ℂ} {s : Finset ZPt} (h : holds z s) (hn : 26 ≤ s.card)
    {p : ZPt} (hv : vertex p) (hd : dist (pt p) z ^ 2 ≤ 39/4) : p ∈ s := by
  by_contra he
  have h' : holds z (insert p s) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h₀
    · exact ⟨hv,hd⟩
    exact h _ h₀
  have m := capacity h'
  rw [Finset.card_insert_of_notMem he] at m
  omega

end Honey
end

/-! ## 4. Parity obstruction to six tangent neighbours -/

noncomputable section
namespace Honey

/-- The assigned point sets, including possibly empty sets, are pairwise disjoint. -/
structure Assignment (S : Finset ℂ) (F : ℂ → Finset ZPt) : Prop where
  sep : packed S
  inside : ∀ c ∈ S, holds c (F c)
  disj : ∀ c ∈ S, ∀ d ∈ S, c ≠ d → Disjoint (F c) (F d)

private def dirs : List ZPt :=
  [(-7,-5),(-7,-2),(-5,-7),(-5,2),(-2,-7),(-2,5),
    (2,-5),(2,7),(5,-2),(5,7),(7,2),(7,5)]

private def cls (p : ZPt) : ℕ :=
  if p.1%2 = 0 then 0 else if p.2%2 = 0 then 1 else 2
private def side (p : ZPt) : Bool := if p.1%2 = 0 then decide (0 < p.2) else decide (0 < p.1)
private def code (p : ZPt) := (cls p,side p)

private def line : List ℤ := (List.range 29).map (fun (n : ℕ) => (n:ℤ)-14)
private def candidates :=
  (line.flatMap fun i => line.map fun j => (i,j)).filter fun p => decide (iq p.1 p.2 = 156)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem all_dirs :
    candidates = dirs.map (fun v => (2*v.1,2*v.2)) := by decide +kernel

private theorem classified :
    dirs.all (fun v => decide (iq v.1 v.2 = 39 ∧ (v.1+v.2)%3 = 0 ∧
      (v.1%2 ≠ 0 ∨ v.2%2 ≠ 0)) &&
      dirs.all (fun w => decide (code v = code w → iq (v.1-w.1) (v.2-w.2) < 39))) = true := by
  decide +kernel

private theorem direction {x y : ℤ} (h : iq x y = 156) :
    ∃ v ∈ dirs, 2*v.1 = x ∧ 2*v.2 = y := by
  have b (i : ℤ) (hi : 3*i^2 ≤ 624) : i ∈ line := by
    have hl : -14 ≤ i := by by_contra! e; nlinarith
    have hu : i ≤ 14 := by by_contra! e; nlinarith
    unfold line
    rw [List.mem_map]
    exact ⟨(i+14).toNat,List.mem_range.mpr (show (i+14).toNat < 29 by omega),by omega⟩
  have a := h
  unfold iq at a
  have hx := b x (by nlinarith [sq_nonneg (x-2*y)])
  have hy := b y (by nlinarith [sq_nonneg (y-2*x)])
  have m : (x,y) ∈ candidates := List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩,decide_eq_true h⟩
  rw [all_dirs] at m
  obtain ⟨v,hm,he⟩ := List.mem_map.mp m
  exact ⟨v,hm,Prod.mk.inj he⟩

private theorem forbidden {p q v : ZPt} (hv : v ∈ dirs)
    (he : p.1%2 ≠ 0 ∨ p.2%2 ≠ 0) (hp : vertex p)
    (hx : 2*v.1 = q.1-p.1) (hy : 2*v.2 = q.2-p.2)
    {s t : Finset ZPt} (hs : holds (half p) s) (ht : holds (half q) t)
    (ns : 26 ≤ s.card) (nt : 26 ≤ t.card) (hdis : Disjoint s t) :
    cls v ≠ cls p := by
  intro e
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp classified v hv)).1
  have parity : (p.1+v.1)%2 = 0 ∧ (p.2+v.2)%2 = 0 := by
    unfold cls at e
    split_ifs at e <;> omega
  let m : ZPt := ((p.1+v.1)/2,(p.2+v.2)/2)
  have ax : 2*m.1 = p.1+v.1 := by dsimp [m]; omega
  have ay : 2*m.2 = p.2+v.2 := by dsimp [m]; omega
  have hm : vertex m := by unfold vertex at *; omega
  have h₄ := pt_dist m p
  have h₅ := pt_dist m q
  rw [show 2*m.1-p.1 = v.1 by omega,show 2*m.2-p.2 = v.2 by omega,h₁] at h₄
  rw [show 2*m.1-q.1 = -v.1 by omega,show 2*m.2-q.2 = -v.2 by omega,
     show iq (-v.1) (-v.2) = iq v.1 v.2 by unfold iq; ring,h₁] at h₅
  norm_num at h₄ h₅
  exact Finset.disjoint_left.mp hdis (saturated hs ns hm (by linarith))
    (saturated ht nt hm (by linarith))

/-- Only the point sets of the centre and each individual neighbour
must be disjoint. No disjointness between neighbours is assumed. -/
theorem touch_le_four {S : Finset ℂ} {F : ℂ → Finset ZPt}
    (sep : packed S) (inside : ∀ d ∈ S, holds d (F d))
    {c : ℂ} (hc : c ∈ S) (nc : 26 ≤ (F c).card)
    {T : Finset ℂ} (hT : ∀ d ∈ T, d ∈ S ∧ c ≠ d ∧ 26 ≤ (F d).card ∧ dist c d ^ 2 = 39)
    (disjoint_from_center : ∀ d ∈ T, Disjoint (F c) (F d)) :
    T.card ≤ 4 := by
  classical
  obtain ⟨p,ep,hp,hv⟩ := (full (inside c hc) nc).2
  have aux (d) (hd : d ∈ T) :
      ∃ v ∈ dirs, cls v ≠ cls p ∧ d = half (p.1+2*v.1,p.2+2*v.2) := by
    obtain ⟨hdS,hn,nd,dt⟩ := hT d hd
    obtain ⟨q,eq,_⟩ := (full (inside d hdS) nd).2
    have qe := half_dist q p
    rw [← ep,← eq,dist_comm,dt] at qe
    have z : (iq (q.1-p.1) (q.2-p.2) : ℝ) = 156 := by linarith
    obtain ⟨v,hm,hx,hy⟩ := direction (x:=q.1-p.1) (y:=q.2-p.2) (by exact_mod_cast z)
    refine ⟨v,hm,forbidden hm hp hv hx hy (ep ▸ inside c hc : holds (half p) (F c))
      (eq ▸ inside d hdS : holds (half q) (F d)) nc nd (disjoint_from_center d hd),?_⟩
    rw [eq]
    congr 1
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  choose! v hm hcls he using aux
  let U := ((Finset.range 3).erase (cls p)) ×ˢ (Finset.univ : Finset Bool)
  have small (a : ZPt) : cls a ∈ Finset.range 3 := by
    rw [Finset.mem_range]
    unfold cls
    split_ifs <;> decide
  have ct : U.card = 4 := by
    simp [U,Finset.card_erase_of_mem (small p)]
  have maps : Set.MapsTo (fun d => code (v d)) T U := by
    intro d hd
    exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hcls d hd,small _⟩,Finset.mem_univ _⟩
  have inj : Set.InjOn (fun d => code (v d)) T := by
    intro d hd e he' heq
    by_contra hne
    have hg := sep d (hT _ hd).1 e (hT _ he').1 hne
    have m := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp classified (v d) (hm d hd))).2
    have near := of_decide_eq_true (List.all_eq_true.mp m (v e) (hm e he')) heq
    have qq := half_dist (p.1+2*(v d).1,p.2+2*(v d).2) (p.1+2*(v e).1,p.2+2*(v e).2)
    rw [← he d hd,← he e he'] at qq
    have near' : (iq ((v d).1-(v e).1) ((v d).2-(v e).2) : ℝ) < 39 := by exact_mod_cast near
    dsimp only at qq
    unfold iq at near' qq
    push_cast at near' qq
    linarith
  exact (Finset.card_le_card_of_injOn _ maps inj).trans ct.le

theorem gap {c d : ℂ} {s t : Finset ZPt} (hs : holds c s) (ht : holds d t)
    (ns : 26 ≤ s.card) (nt : 26 ≤ t.card) (h : 39 ≤ dist c d ^ 2) :
    dist c d ^ 2 = 39 ∨ 157 ≤ 4 * dist c d ^ 2 := by
  obtain ⟨p,rfl,_⟩ := (full hs ns).2
  obtain ⟨q,rfl,_⟩ := (full ht nt).2
  have eq := half_dist p q
  by_cases he : dist (half p) (half q)^2 = 39
  · exact .inl he
  right
  have a : (156:ℝ) < (iq (p.1-q.1) (p.2-q.2) : ℝ) := by linarith [lt_of_le_of_ne h (Ne.symm he)]
  have b : 156 < iq (p.1-q.1) (p.2-q.2) := by exact_mod_cast a
  rw [eq]
  exact_mod_cast (show 157 ≤ iq (p.1-q.1) (p.2-q.2) by omega)

end Honey
end

/-! ## 4a. Short displacements between disks with full assignments -/

noncomputable section
namespace Honey
namespace Short

/-- Representatives of doubled full centres modulo twice the translation lattice. -/
def reps : List ZPt := [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]

abbrev same (p r : ZPt) :=
  p.1 % 2 = r.1 % 2 ∧ p.2 % 2 = r.2 % 2 ∧ (p.1+p.2) % 3 = (r.1+r.2) % 3

theorem representative (p : ZPt) (hp : p.1%2 ≠ 0 ∨ p.2%2 ≠ 0) (hv : vertex p) :
    ∃ r ∈ reps, same p r := by
  unfold vertex at hv
  simp only [reps, List.mem_cons, List.not_mem_nil, or_false, or_and_right,
    exists_or, exists_eq_left, same]
  omega

def axis : List ℤ := (List.range 29).map (fun (n : ℕ) => (n:ℤ)-14)

def steps : List ZPt :=
  [(-14,-10),(-14,-4),(-13,-12),(-13,-1),(-12,-13),(-12,1),
   (-10,-14),(-10,4),(-4,-14),(-4,10),(-1,-13),(-1,12),
   (1,-12),(1,13),(4,-10),(4,14),(10,-4),(10,14),
   (12,-1),(12,13),(13,1),(13,12),(14,4),(14,10)]

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem step_table :
    ((axis.flatMap fun i => axis.map fun j => (i,j)).filter fun p =>
      decide (156 ≤ iq p.1 p.2 ∧ iq p.1 p.2 < 163)) = steps := by
  decide +kernel

theorem mem_steps {w : ZPt} (h : 156 ≤ iq w.1 w.2 ∧ iq w.1 w.2 < 163) : w ∈ steps := by
  have b (i : ℤ) (hi : 3*i^2 ≤ 648) : i ∈ axis := by
    have hl : -14 ≤ i := by by_contra! e; nlinarith
    have hu : i ≤ 14 := by by_contra! e; nlinarith
    unfold axis
    rw [List.mem_map]
    exact ⟨(i+14).toNat,List.mem_range.mpr (show (i+14).toNat < 29 by omega),by omega⟩
  have hu : iq w.1 w.2 ≤ 162 := by omega
  unfold iq at hu
  have hx := b w.1 (by nlinarith [sq_nonneg (w.1-2*w.2)])
  have hy := b w.2 (by nlinarith [sq_nonneg (w.2-2*w.1)])
  rw [← step_table]
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨w.1,hx,List.mem_map.mpr ⟨w.2,hy,rfl⟩⟩,decide_eq_true h⟩

/-- The centres (p+w)/2, (p+u)/2 have to be separated. If tangent, the
point of contact (2p+w+u)/4 cannot be a honeycomb vertex. Here r represents p. -/
abbrev compatible (r w u : ZPt) :=
  156 ≤ iq (w.1-u.1) (w.2-u.2) ∧
  (iq (w.1-u.1) (w.2-u.2) = 156 →
    (2*r.1+w.1+u.1)%4 = 0 → (2*r.2+w.2+u.2)%4 = 0 →
    (2*(r.1+r.2)+w.1+w.2+u.1+u.2)%3 = 0)

abbrev eligible (r w : ZPt) :=
  ((r.1+w.1)%2 ≠ 0 ∨ (r.2+w.2)%2 ≠ 0) ∧
  (r.1+r.2+w.1+w.2)%3 ≠ 0 ∧ compatible r w (0,0)

/-- Multiplying by the conjugate of r rotates the table back to the row r=(1,0). -/
def colour (r w : ZPt) : Fin 4 :=
  let z := ((r.1-r.2)*w.1 + r.2*w.2, r.1*w.2 - r.2*w.1)
  if z ∈ [(-14,-10),(-13,-1),(-12,1)] then 0
  else if z ∈ [(-10,-14),(-4,-14),(-1,-13),(4,-10)] then 1
  else if z ∈ [(-4,10),(4,14),(10,14)] then 2
  else 3

/-- Each colour class contributes at most one neighbour. -/
theorem checked :
    ∀ r ∈ reps, ∀ w ∈ steps, eligible r w →
      ∀ u ∈ steps, eligible r u → colour r w = colour r u → ¬ compatible r w u := by
  have h : reps.all (fun r => steps.all (fun w =>
      !(decide (eligible r w)) || steps.all (fun u =>
        decide (eligible r u → colour r w = colour r u → ¬ compatible r w u)))) = true := by
    decide +kernel
  intro r hr w hw he u hu
  have g := List.all_eq_true.mp (List.all_eq_true.mp h r hr) w hw
  rw [decide_eq_true he] at g
  exact of_decide_eq_true (List.all_eq_true.mp g u hu)

theorem pair {p r w u : ZPt} (hr : same p r)
    {s t : Finset ZPt} (hs : holds (half (p+w)) s) (ht : holds (half (p+u)) t)
    (ns : 26 ≤ s.card) (nt : 26 ≤ t.card) (hdis : Disjoint s t)
    (sep : 39 ≤ dist (half (p+w)) (half (p+u)) ^ 2) : compatible r w u := by
  have hd := half_dist (p+w) (p+u)
  simp only [Prod.fst_add,Prod.snd_add,add_sub_add_left_eq_sub] at hd
  refine ⟨?_,?_⟩
  · have he : (156:ℝ) ≤ (iq (w.1-u.1) (w.2-u.2):ℝ) := by linarith
    exact_mod_cast he
  intro hq hx hy
  by_contra hsum
  obtain ⟨h₁,h₂,h₃⟩ := hr
  let m : ZPt := ((2*p.1+w.1+u.1)/4,(2*p.2+w.2+u.2)/4)
  have ax : 4*m.1 = 2*p.1+w.1+u.1 := by dsimp [m]; omega
  have ay : 4*m.2 = 2*p.2+w.2+u.2 := by dsimp [m]; omega
  have hm : vertex m := by unfold vertex; omega
  have h₄ := pt_dist m (p+w)
  have h₅ := pt_dist m (p+u)
  have eval (x y : ℤ) (hx : 2*x = w.1-u.1) (hy : 2*y = w.2-u.2) : iq x y = 39 := by
    rw [← hx,← hy] at hq
    unfold iq at *
    linarith
  have e₁ := eval (-(2*m.1-(p+w).1)) (-(2*m.2-(p+w).2))
      (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)
  have e₂ := eval (2*m.1-(p+u).1) (2*m.2-(p+u).2)
      (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)
  rw [show ∀ a b, iq (-a) (-b) = iq a b from fun a b => by unfold iq; ring] at e₁
  rw [e₁] at h₄
  rw [e₂] at h₅
  norm_num at h₄ h₅
  exact Finset.disjoint_left.mp hdis (saturated hs ns hm (by linarith))
    (saturated ht nt hm (by linarith))

end Short

open Short in
theorem close_le_four {S : Finset ℂ} {F : ℂ → Finset ZPt} (H : Assignment S F)
    {c : ℂ} (hc : c ∈ S) (nc : 26 ≤ (F c).card)
    {T : Finset ℂ} (hT : ∀ d ∈ T,
      d ∈ S ∧ c ≠ d ∧ 26 ≤ (F d).card ∧ 4 * dist c d ^ 2 < 163) :
    T.card ≤ 4 := by
  classical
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
  choose! w hm hw he using aux
  have inj : Set.InjOn (fun d => colour r (w d)) T := by
    intro d hd e he' heq
    by_contra hne
    have h := hT d hd
    have g := hT e he'
    apply checked r hr _ (hm d hd) (hw d hd) _ (hm e he') (hw e he') heq
    exact pair hs (he d hd ▸ H.inside d h.1 : holds (half (p+w d)) (F d))
      (he e he' ▸ H.inside e g.1 : holds (half (p+w e)) (F e))
      h.2.2.1 g.2.2.1 (H.disj d h.1 e g.1 hne)
      (by rw [← he d hd, ← he e he']; exact H.sep d h.1 e g.1 hne)
  have maps : Set.MapsTo (fun d => colour r (w d)) T (Finset.univ : Finset (Fin 4)) :=
    fun _ _ => Finset.mem_univ _
  exact (Finset.card_le_card_of_injOn _ maps inj).trans (by decide)

end Honey
end

/-! ## 5. At most six neighbours within 7.12 -/

noncomputable section
namespace Honey
open Real

/- A deliberately loose angular estimate. 7 * 0.9 > 2π. -/
private theorem cos_small {a : ℝ} (ha : |a| ≤ 0.9) : 0.6155 ≤ Real.cos a := by
  have b := abs_le.mp ha
  have h := Real.one_sub_sq_div_two_le_cos (x := a/2)
  have h' : 0.89875 ≤ Real.cos (a/2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr b.2) (sub_nonneg.mpr b.1)]
  rw [show a = 2*(a/2) by ring, Real.cos_two_mul]
  nlinarith

private theorem dot_angle {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 -
       2 * ‖z‖ * ‖w‖ * Real.cos (z.arg - w.arg) := by
  rw [Real.cos_sub, Complex.cos_arg hz, Complex.cos_arg hw,
      Complex.sin_arg, Complex.sin_arg, Complex.sq_norm (z-w), Complex.normSq_sub,
      ← Complex.sq_norm, ← Complex.sq_norm]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have hz' := norm_ne_zero_iff.mpr hz
  have hw' := norm_ne_zero_iff.mpr hw
  field_simp
  ring

private theorem radial {x y : ℝ} (hx : 6 ≤ x) (hy : 6 ≤ y)
    (ux : x ≤ 7.12) (uy : y ≤ 7.12) :
    x^2 + y^2 - 2*x*y*0.6155 < 39 := by
  have h : x^2 + y^2 - 2*x*y*0.6155 ≤ 7.12^2 + y^2 - 2*7.12*y*0.6155 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ux)
      (show 0 ≤ 7.12 + x - 2*y*0.6155 by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr uy)
    (show 0 ≤ 7.12 + y - 2*7.12*0.6155 by linarith)]

theorem angle_gap {z w : ℂ} (hz : 6 ≤ ‖z‖) (hw : 6 ≤ ‖w‖)
    (uz : ‖z‖ ≤ 7.12) (uw : ‖w‖ ≤ 7.12) (hd : 39 ≤ ‖z-w‖^2)
    (ho : w.arg ≤ z.arg) :
    0.9 < z.arg - w.arg ∧ z.arg - w.arg < 5.4 := by
  have nz : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have nw : w ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [dot_angle nz nw] at hd
  have hh : Real.cos (z.arg-w.arg) < 0.6155 := by
    by_contra! h
    have m := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*‖z‖*‖w‖ by positivity)
    linarith [radial hz hw uz uw]
  constructor
  · by_contra! h
    exact hh.not_ge (cos_small (abs_le.mpr ⟨by linarith, h⟩))
  · by_contra! h
    have b : |z.arg-w.arg-2*π| ≤ 0.9 := by
      apply abs_le.mpr
      constructor <;> linarith [Real.pi_lt_d2, Complex.arg_le_pi z, Complex.neg_pi_lt_arg w]
    have k := cos_small b
    rw [Real.cos_sub_two_pi] at k
    exact hh.not_ge k

open scoped Classical in
def near (S : Finset ℂ) (c : ℂ) := S.filter (fun d => c ≠ d ∧ dist c d < 7.12)

theorem mem_near {S : Finset ℂ} {c d : ℂ} :
    d ∈ near S c ↔ d ∈ S ∧ c ≠ d ∧ dist c d < 7.12 := Finset.mem_filter

theorem near_le_six {S : Finset ℂ} (hp : packed S) {c : ℂ} (hc : c ∈ S) :
    (near S c).card ≤ 6 := by
  classical
  let a := fun z : ℂ => (z-c).arg
  have bounds (z) (h : z ∈ near S c) : 6 ≤ ‖z-c‖ ∧ ‖z-c‖ ≤ 7.12 := by
    obtain ⟨hz,hcz,hu⟩ := mem_near.mp h
    have hl := hp c hc z hz hcz
    rw [dist_comm, dist_eq_norm] at hl hu
    exact ⟨by nlinarith [norm_nonneg (z-c)], hu.le⟩
  have gap (z w) (hz : z ∈ near S c) (hw : w ∈ near S c) (hn : z ≠ w) (h : a w ≤ a z) :
      0.9 < a z - a w ∧ a z - a w < 5.4 := by
    have dr := hp z (mem_near.mp hz).1 w (mem_near.mp hw).1 hn
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right z w c] at dr
    exact angle_gap (bounds z hz).1 (bounds w hw).1 (bounds z hz).2 (bounds w hw).2 dr h
  rcases (near S c).eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image _ a ne
  let f := fun z => ⌊(a z - a m) / 0.9⌋
  have flo (z) : 0.9 * (f z:ℝ) ≤ a z - a m ∧ a z - a m < 0.9*((f z:ℝ)+1) := by
    dsimp [f]
    constructor
    · exact (le_div_iff₀' (by norm_num : (0:ℝ) < 0.9)).mp (Int.floor_le _)
    · exact (div_lt_iff₀' (by norm_num : (0:ℝ) < 0.9)).mp (Int.lt_floor_add_one _)
  have hmps : Set.MapsTo f (near S c) (Finset.Icc (0:ℤ) 5) := by
    intro z hz
    have hu : a z - a m < 5.4 := by
      by_cases he : z = m
      · rw [he]; norm_num
      exact (gap z m hz hm he (hmin z hz)).2
    have h₀ : (-1:ℝ) < f z := by linarith [(flo z).2, hmin z hz]
    have h₁ : (f z:ℝ) < 6 := by linarith [(flo z).1]
    have l : (-1:ℤ) < f z := by exact_mod_cast h₀
    have u : f z < 6 := by exact_mod_cast h₁
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hi : Set.InjOn f (near S c) := by
    intro z hz w hw he
    by_contra hn
    have h := flo z
    rw [he] at h
    rcases le_total (a w) (a z) with e|e
    · linarith [(gap z w hz hw hn e).1, (flo w).1]
    · linarith [(gap w z hw hz (Ne.symm hn) e).1, (flo w).2]
  exact (Finset.card_le_card_of_injOn f hmps hi).trans (by decide)

end Honey
end

/-! ## 6. Area lost to one neighbour -/

noncomputable section
namespace Honey
open MeasureTheory Set Real
open scoped ENNReal ComplexConjugate

def cap (c d : ℂ) := Metric.ball c 3.56 ∩ {z | dist z d ≤ dist z c}

private def spin (u : ℂ) (h : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := z*u
  invFun z := z/u
  left_inv z := mul_div_cancel_right₀ z (norm_ne_zero_iff.mp (by rw [h]; norm_num))
  right_inv z := div_mul_cancel₀ z (norm_ne_zero_iff.mp (by rw [h]; norm_num))
  map_add' x y := add_mul x y u
  map_smul' r z := by simp [Complex.real_smul, mul_assoc]
  norm_map' z := by simp [h]

def roof (x : ℝ) := 3.56 - (1 / (2*3.56))*x^2 - (1 / (8*3.56^3))*x^4

private theorem below_roof {x y : ℝ} (h : x^2 + y^2 < 3.56^2) : y < roof x := by
  have h₁ : x^2 < (2*3.56)*(3.56-y) := by nlinarith [sq_nonneg (3.56-y)]
  have h₂ := mul_nonneg (sub_nonneg.mpr h₁.le)
    (show 0 ≤ 2*3.56*(3.56-y) + x^2 by nlinarith)
  unfold roof
  linarith only [h, show x^4 ≤ (2*3.56)^2*(3.56-y)^2 by nlinarith only [h₂]]

private theorem roof_bounds {b x : ℝ} (_hb : 0 ≤ b) (hx : x ∈ Ioc (-b) b) :
    roof b ≤ roof x := by
  have h : x^2 ≤ b^2 := by nlinarith [hx.1,hx.2]
  have h' : x^4 ≤ b^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ b^2+x^2 by positivity)]
  unfold roof
  linarith

private theorem roof_integral {a b : ℝ} (hb : 0 ≤ b) :
    (∫ x in Ioc (-b) b, (roof - (fun _ : ℝ => a) : ℝ → ℝ) x) =
      2*(b*(3.56-a) - b^3/(6*3.56) - b^5/(40*3.56^3)) := by
  rw [← intervalIntegral.integral_of_le (show -b ≤ b by linarith)]
  simp only [Pi.sub_apply, roof]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub,
      intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow,
      intervalIntegral.integral_const, intervalIntegral.integral_const]
  · simp only [smul_eq_mul]; norm_num; ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem cap_coords {c d : ℂ} (hne : c ≠ d) :
    ∃ f : ℂ → ℝ × ℝ, MeasurePreserving f volume (volume.prod volume) ∧
      ∀ z ∈ cap c d, (f z).1^2 + (f z).2^2 < 3.56^2 ∧ dist c d ≤ 2*(f z).2 := by
  let u := d-c
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  let v : ℂ := conj u * Complex.I / (‖u‖ : ℂ)
  have hv : ‖v‖ = 1 := by
    simp [v, div_self hn.ne']
  let f := Complex.measurableEquivRealProd ∘ (spin v hv) ∘ (fun z => z + (-c))
  refine ⟨f, Complex.volume_preserving_equiv_real_prod.comp
    ((spin v hv).measurePreserving.comp (measurePreserving_add_right volume (-c))), ?_⟩
  intro z hz
  change dist z c < 3.56 ∧ dist z d ≤ dist z c at hz
  change ((z + -c)*v).re^2 + ((z + -c)*v).im^2 < 3.56^2 ∧
    dist c d ≤ 2*((z + -c)*v).im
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
    have im : ((z-c)*v).im = ((z-c) * conj u).re / ‖u‖ := by
      rw [show (z-c)*v = ((z-c)*conj u)*Complex.I / (‖u‖:ℂ) by
           dsimp [v]; ring]
      simp
    rw [im, ← mul_div_assoc, le_div_iff₀ hn]
    nlinarith

private theorem cap_bound {c d : ℂ} (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hf : a ≤ roof b) (hsize : 3.56^2 ≤ a^2+b^2)
    (hd : 2*a < dist c d) :
    volume.real (cap c d) ≤ 2*(b*(3.56-a) - b^3/(6*3.56) - b^5/(40*3.56^3)) := by
  have hne : c ≠ d := dist_pos.mp (by linarith)
  obtain ⟨f,hfvol,hcoord⟩ := cap_coords hne
  let B := regionBetween (fun _ => a) roof (Ioc (-b) b)
  have cont : Continuous roof := by unfold roof; fun_prop
  have meas : MeasurableSet B :=
    measurableSet_regionBetween measurable_const cont.measurable measurableSet_Ioc
  have sub : cap c d ⊆ f ⁻¹' B := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := hcoord z hz
    have hy : a < (f z).2 := by linarith
    have hx : (f z).1 ^ 2 < b^2 := by nlinarith
    exact ⟨⟨by nlinarith, by nlinarith⟩,hy,below_roof h₁⟩
  have e : volume (f ⁻¹' B) = ENNReal.ofReal (2*(b*(3.56-a) - b^3/(6*3.56) - b^5/(40*3.56^3))) := by
    rw [hfvol.measure_preimage meas.nullMeasurableSet]
    unfold B
    rw [volume_regionBetween_eq_integral
      ((continuous_const (y := a)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
      (fun x hx => hf.trans (roof_bounds hb.le hx)),roof_integral hb.le]
  have nn : 0 ≤ 2*(b*(3.56-a) - b^3/(6*3.56) - b^5/(40*3.56^3)) := by
    rw [← roof_integral hb.le]
    exact setIntegral_nonneg measurableSet_Ioc fun x hx =>
      sub_nonneg.mpr (hf.trans (roof_bounds hb.le hx))
  have m := measureReal_mono (μ := volume) sub (by rw [e]; finiteness)
  unfold Measure.real at m
  rwa [e, ENNReal.toReal_ofReal nn] at m

theorem cap_near {c d : ℂ} (hd : 39 ≤ dist c d ^ 2) :
    volume.real (cap c d) ≤ 1.013 := by
  apply (cap_bound (c:=c) (d:=d) 3.1224 1.711 (by norm_num) (by norm_num)
    (by norm_num [roof]) (by norm_num) (by nlinarith [dist_nonneg (x:=c) (y:=d)])).trans
  norm_num

theorem cap_far {c d : ℂ} (hd : 163 ≤ 4 * dist c d ^ 2) :
    volume.real (cap c d) ≤ 0.789 := by
  apply (cap_bound (c:=c) (d:=d) 3.19 1.581 (by norm_num) (by norm_num)
    (by norm_num [roof]) (by norm_num) (by nlinarith [dist_nonneg (x:=c) (y:=d)])).trans
  norm_num

end Honey
end

/-! ## 7. Disjoint truncated cells -/

noncomputable section
namespace Honey
open MeasureTheory Real Set
open scoped ENNReal

def cell (S : Finset ℂ) (c : ℂ) :=
  Metric.ball c 3.56 \ ⋃ d ∈ near S c, cap c d

theorem cell_sub (S : Finset ℂ) (c : ℂ) : cell S c ⊆ Metric.ball c 3.56 :=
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
  have hn : d ∈ near S c := mem_near.mpr ⟨hd,hne,by
    linarith [dist_triangle_left c d z,dist_comm c z,dist_comm d z]⟩
  exact hz.2 (mem_iUnion₂.mpr ⟨d,hn,hz.1,h⟩)

theorem cell_disjoint (S : Finset ℂ) : (S : Set ℂ).PairwiseDisjoint (cell S) := by
  intro c hc d hd hne
  exact Set.disjoint_left.mpr fun z hz hw =>
    (closer hz hd hne).not_ge (closer hw hc (Ne.symm hne)).le

theorem ball_lower (c : ℂ) : 39.814 ≤ volume.real (Metric.ball c 3.56) := by
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3.56), ENNReal.coe_toReal]
  change 39.814 ≤ (3.56:ℝ)^2 * π
  linarith [Real.pi_gt_d4]

theorem cell_account (S : Finset ℂ) (c : ℂ) :
    39.814 ≤ volume.real (cell S c) + ∑ d ∈ near S c, volume.real (cap c d) := by
  let U := ⋃ d ∈ near S c, cap c d
  have e : cell S c ∪ U = Metric.ball c 3.56 := by
    have sub : U ⊆ Metric.ball c 3.56 := by
      intro z hz
      obtain ⟨d,_,m⟩ := mem_iUnion₂.mp hz
      exact m.1
    change (Metric.ball c 3.56 \ U) ∪ U = _
    exact sdiff_union_of_subset sub
  calc
    _ ≤ volume.real (Metric.ball c 3.56) := ball_lower c
    _ = volume.real (cell S c ∪ U) := by rw [e]
    _ ≤ volume.real (cell S c) + volume.real U := measureReal_union_le _ _
    _ ≤ _ := add_le_add le_rfl (measureReal_biUnion_finset_le _ _)

theorem cell_min {S : Finset ℂ} (h : packed S) {c : ℂ} (hc : c ∈ S) :
    33.736 ≤ volume.real (cell S c) := by
  have u : ∑ d ∈ near S c, volume.real (cap c d) ≤ (near S c).card * (1.013:ℝ) := by
    simpa using Finset.sum_le_card_nsmul (near S c) (fun d => volume.real (cap c d))
      1.013 (fun d hd => cap_near (h c hc d (mem_near.mp hd).1 (mem_near.mp hd).2.1))
  have v : ((near S c).card:ℝ) ≤ 6 := by exact_mod_cast near_le_six h hc
  linarith [cell_account S c]

end Honey
end

/-! ## 8. Charging the deficient disks -/

/-! A finite packing bound, with no assumptions on the boundary, on periodicity
or on existence of a limiting density. -/
noncomputable section
namespace Honey
open MeasureTheory Set

variable {S : Finset ℂ} {F : ℂ → Finset ZPt}

/-- A deficient disk pays this amount to each neighbour. -/
def gift (F : ℂ → Finset ZPt) (c : ℂ) : ℝ :=
  if (F c).card < 26 then 0.163 else 0

private theorem gift_nn (F : ℂ → Finset ZPt) (c : ℂ) : 0 ≤ gift F c := by
  unfold gift
  split <;> norm_num

/-- After incoming transfers a full disk has area at least 34.062.
Only the four close full neighbours can have net cap cost above 0.850. -/
theorem cell_gain (h : Assignment S F) {c : ℂ} (hc : c ∈ S)
    (nc : 26 ≤ (F c).card) :
    34.062 ≤ volume.real (cell S c) + ∑ d ∈ near S c, gift F d := by
  classical
  let P := fun d : ℂ => 26 ≤ (F d).card ∧ 4 * dist c d ^ 2 < 163
  have ct : ((near S c).filter P).card ≤ 4 := by
    apply close_le_four h hc nc
    intro d hd
    obtain ⟨hn,ht⟩ := Finset.mem_filter.mp hd
    exact ⟨(mem_near.mp hn).1,(mem_near.mp hn).2.1,ht⟩
  have u : ∑ d ∈ near S c, volume.real (cap c d) ≤
      ∑ d ∈ near S c, (gift F d + ((0.850:ℝ) + (if P d then 1 else 0) * 0.163)) := by
    apply Finset.sum_le_sum
    intro d hd
    obtain ⟨hdS,ne,_⟩ := mem_near.mp hd
    have hp := cap_near (h.sep c hc d hdS ne)
    by_cases e : P d
    · rw [if_pos e]
      linarith [gift_nn F d]
    rw [if_neg e]
    by_cases low : (F d).card < 26
    · rw [show gift F d = 0.163 by exact if_pos low]
      linarith
    have far : 163 ≤ 4 * dist c d ^ 2 :=
      le_of_not_gt fun he => e ⟨le_of_not_gt low,he⟩
    linarith [cap_far far,gift_nn F d]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole,
      Finset.sum_const,nsmul_eq_mul] at u
  have v : ((near S c).card:ℝ) ≤ 6 := by exact_mod_cast near_le_six h.sep hc
  have w : (((near S c).filter P).card : ℝ) ≤ 4 := by exact_mod_cast ct
  linarith [cell_account S c]

private theorem local_payment (h : Assignment S F) {c : ℂ} (hc : c ∈ S) :
    1.31 * (F c).card + 6 * gift F c ≤ volume.real (cell S c) + ∑ d ∈ near S c, gift F d := by
  by_cases hc' : (F c).card < 26
  · have b : ((F c).card:ℝ) ≤ 25 := by exact_mod_cast (show (F c).card ≤ 25 by omega)
    have nn : 0 ≤ ∑ d ∈ near S c, gift F d := Finset.sum_nonneg fun d _ => gift_nn F d
    rw [show gift F c = 0.163 by exact if_pos hc']
    linarith [cell_min h.sep hc]
  have nc := le_of_not_gt hc'
  rw [show gift F c = 0 by exact if_neg hc', (full (h.inside c hc) nc).1]
  push_cast
  linarith [cell_gain h hc nc]

private theorem total_payment (h : Assignment S F) :
    ∑ c ∈ S, ∑ d ∈ near S c, gift F d ≤ ∑ d ∈ S, 6 * gift F d := by
  classical
  unfold near
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum ?_
  intro d hd
  calc
    _ = ∑ c ∈ near S d, gift F d := by
      unfold near
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro c _
      simp only [ne_comm (a:=c) (b:=d),dist_comm c d]
    _ ≤ 6 * gift F d := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast near_le_six h.sep hd) (gift_nn F d)

/-- A disjoint assignment of N honeycomb vertices requires area at least
131N/100 in the union of the truncated cells. -/
theorem packing_bound (h : Assignment S F) :
    1.31 * (∑ c ∈ S, ((F c).card:ℝ)) ≤ volume.real (⋃ c ∈ S, cell S c) := by
  have m := Finset.sum_le_sum (fun c hc => local_payment h hc)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at m
  rw [measureReal_biUnion_finset (cell_disjoint S) (fun c _ => cell_meas S c)
    (fun c _ => cell_finite S c)]
  linarith [total_payment h]

end Honey
end

/-! ## 9. A finite window and boundary control -/

noncomputable section
namespace Honey
open MeasureTheory Real Set
open scoped ENNReal

/- We use 50,000 rows and 50,000 columns of vertices, indexed without
evaluating any large list. Each 3 by √3 rectangle supplies four vertices. -/
def rowPoint (p : ZPt) : ZPt :=
  (3*(p.1/2) + p.2/2 + 1 + (if p.2%2 = 0 then p.1%2 else 2*(p.1%2)), p.2)

-- Keep the kernel from unfolding the large range during unification.
private opaque sideN : {n : ℤ // n = 50000} := ⟨50000,rfl⟩

def indices := (Finset.Ico (0:ℤ) sideN.val) ×ˢ (Finset.Ico (0:ℤ) sideN.val)
def window := indices.image rowPoint

theorem window_size : window.card = 2500000000 := by
  have inj : Function.Injective rowPoint := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    simp only [rowPoint,Prod.mk.injEq] at he
    obtain ⟨h,rfl⟩ := he
    split_ifs at h <;> congr 1 <;> omega
  rw [window,Finset.card_image_of_injective _ inj,indices,Finset.card_product,
      Int.card_Ico,sideN.property]
  decide +kernel

theorem window_coords {p : ZPt} (hp : p ∈ window) :
    vertex p ∧ (0 ≤ (pt p).re ∧ (pt p).re ≤ 75000) ∧
      (0 ≤ (pt p).im ∧ (pt p).im ≤ 25000 * √3) := by
  obtain ⟨⟨i,j⟩,hm,rfl⟩ := Finset.mem_image.mp hp
  simp only [indices,Finset.mem_product,Finset.mem_Ico,sideN.property] at hm
  have b : 0 ≤ 2*(rowPoint (i,j)).1-j ∧ 2*(rowPoint (i,j)).1-j ≤ 150000 := by
    dsimp [rowPoint]
    split_ifs <;> omega
  have b' : 0 ≤ 2*((rowPoint (i,j)).1:ℝ)-j ∧ 2*((rowPoint (i,j)).1:ℝ)-j ≤ 150000 := by
    exact_mod_cast b
  have jl : (0:ℝ) ≤ j := by exact_mod_cast hm.2.1
  have ju : (j:ℝ) < 50000 := by exact_mod_cast hm.2.2
  refine ⟨?_,?_,?_⟩
  · unfold vertex
    dsimp [rowPoint]
    split_ifs <;> omega
  · change 0 ≤ ((rowPoint (i,j)).1:ℝ)-j/2 ∧ ((rowPoint (i,j)).1:ℝ)-j/2 ≤ 75000
    constructor <;> linarith [b'.1,b'.2]
  · change 0 ≤ √3*(j:ℝ)/2 ∧ √3*(j:ℝ)/2 ≤ 25000 * √3
    constructor
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_left ju.le sqrt3pos.le]

def outerRect : Set (ℝ × ℝ) := Icc (-7) 75007 ×ˢ Icc (-7) (25000 * √3 + 7)

private theorem rect_size :
    volume (Complex.measurableEquivRealProd ⁻¹' outerRect) =
      ENNReal.ofReal (75014 * (25000 * √3 + 14)) := by
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
        (show MeasurableSet outerRect from measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  change (volume.prod volume) outerRect = _
  rw [outerRect,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

private theorem rect_inside {z c : ℂ} {p : ZPt} (hp : p ∈ window)
    (hc : dist (pt p) c ^ 2 ≤ 39/4) (hz : dist z c < 3.56) :
    z ∈ Complex.measurableEquivRealProd ⁻¹' outerRect := by
  obtain ⟨_,⟨a,b⟩,⟨f,g⟩⟩ := window_coords hp
  have hu : dist (pt p) c < 3.2 := by nlinarith
  have h : ‖z - pt p‖ < 7 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right z (pt p) c]
  have h₁ := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h)
  have h₂ := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt h)
  rw [Complex.sub_re] at h₁
  rw [Complex.sub_im] at h₂
  change (-7 ≤ z.re ∧ z.re ≤ 75007) ∧ (-7 ≤ z.im ∧ z.im ≤ 25000 * √3 + 7)
  constructor <;> constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

/-- Even the finite rectangle cannot be covered. The chosen centres are
indexed by vertices, and several vertices may choose the same centre. -/
theorem window_capacity {W : Finset ZPt} (hw : W ⊆ window) (f : ZPt → ℂ)
    (inside : ∀ p ∈ W, dist (pt p) (f p) ^ 2 ≤ 39/4)
    (sep : packed (W.image f)) : W.card ≤ 2480344792 := by
  classical
  let S := W.image f
  let F := fun c => W.filter (fun p => f p = c)
  have h : Assignment S F := by
    refine ⟨sep,?_,?_⟩
    · intro c _ p hp
      obtain ⟨hm,e⟩ := Finset.mem_filter.mp hp
      rw [← e]
      exact ⟨(window_coords (hw hm)).1, inside p hm⟩
    · intro c _ d _ hne
      exact Finset.disjoint_left.mpr fun _ hp hq =>
        hne ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
  have cnt : ∑ c ∈ S, (F c).card = W.card := by
    rw [show F = fun c => W.filter (fun p => f p = c) from rfl,
      Finset.sum_card_fiberwise_eq_card_filter]
    exact congrArg Finset.card (Finset.filter_true_of_mem fun p hp => Finset.mem_image_of_mem f hp)
  have cnt' : ∑ c ∈ S, ((F c).card:ℝ) = W.card := by
    rw [← Nat.cast_sum,cnt]
  have sub : (⋃ c ∈ S, cell S c) ⊆ Complex.measurableEquivRealProd ⁻¹' outerRect := by
    intro z hz
    obtain ⟨c,hc,hm⟩ := mem_iUnion₂.mp hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
    exact rect_inside (hw hp) (inside _ hp) (Metric.mem_ball.mp hm.1)
  have m := (packing_bound h).trans (measureReal_mono sub (by rw [rect_size]; finiteness))
  rw [cnt',Measure.real,rect_size,ENNReal.toReal_ofReal (by positivity)] at m
  have b : √3 < 1.7320508076 := by nlinarith [sq3]
  have ht : (W.card:ℝ) < 2480344793 := by linarith
  have hu : W.card < 2480344793 := by exact_mod_cast ht
  omega

end Honey
end

/-! ## 10. Return to unit disks and the original honeycomb -/

/-! Endpoint of the honeycomb covering problem, arXiv:2611.16894v1,
§7 Question 1. No packing or rigidity theorem is assumed. -/
noncomputable section
namespace Honey
open Real Set

def root : ℂ := Complex.exp (((2*π/3 : ℝ) : ℂ) * Complex.I)
def honeycomb (d : ℝ) : Set ℂ :=
  {z | ∃ a b : ℤ, (a+b)%3 ≠ 0 ∧ z = (d:ℂ)*((a:ℂ)+(b:ℂ)*root)}

theorem pt_eq (a b : ℤ) : pt (a,b) = (a:ℂ) + (b:ℂ)*root := by
  have cos : Real.cos (2*π/3) = -(1/2) := by
    rw [show 2*π/3 = π-π/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have sin : Real.sin (2*π/3) = √3/2 := by
    rw [show 2*π/3 = π-π/3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  unfold root
  rw [Complex.exp_ofReal_mul_I,cos,sin]
  apply Complex.ext <;> simp [pt,emb] <;> ring

private theorem centres {c d : ℂ}
    (h : Disjoint (interior (Metric.closedBall c 1)) (interior (Metric.closedBall d 1))) :
    2 ≤ dist c d := by
  rw [interior_closedBall _ one_ne_zero, interior_closedBall _ one_ne_zero] at h
  by_contra! e
  have hl : midpoint ℝ c d ∈ Metric.ball c 1 := by
    rw [Metric.mem_ball, dist_midpoint_left]
    norm_num; linarith
  have hr : midpoint ℝ c d ∈ Metric.ball d 1 := by
    rw [Metric.mem_ball, dist_midpoint_right]
    norm_num; linarith
  exact Set.disjoint_left.mp h hl hr

def scale : ℝ := 2 / √39

private theorem scale_dist (z w : ℂ) :
    4 * dist (z / (scale:ℂ)) (w / (scale:ℂ)) ^ 2 = 39 * dist z w ^ 2 := by
  have hs : scale ^ 2 = 4 / 39 := by
    rw [scale, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hp : 0 < scale := by unfold scale; positivity
  rw [dist_eq_norm,dist_eq_norm,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,div_pow,hs]
  ring

/-- Uniform bound for any subset of the finite window covered by arbitrary disks. -/
theorem covered_bound (C : Set ℂ)
    (h : C.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1)))
    {W : Finset ZPt} (hw : W ⊆ window)
    (e : ∀ p ∈ W, (scale:ℂ)*pt p ∈ ⋃ c ∈ C, Metric.closedBall c 1) :
    W.card ≤ 2480344792 := by
  classical
  have cover (p) (hp : p ∈ W) :
      ∃ c ∈ C, dist ((scale:ℂ)*pt p) c ≤ 1 := by
    obtain ⟨c,hc,hz⟩ := mem_iUnion₂.mp (e p hp)
    exact ⟨c,hc,Metric.mem_closedBall.mp hz⟩
  choose! f hf hd using cover
  let g := fun p => f p / (scale:ℂ)
  apply window_capacity hw g
  · intro p hp
    have hn : (scale:ℂ) ≠ 0 := by
      exact_mod_cast (show scale ≠ 0 by unfold scale; positivity)
    have v := scale_dist ((scale:ℂ)*pt p) (f p)
    rw [mul_div_cancel_left₀ _ hn] at v
    unfold g
    nlinarith [hd p hp, dist_nonneg (x:=(scale:ℂ)*pt p) (y:=f p)]
  · intro c hc d hd' hne
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hd'
    have ne : f p ≠ f q := by
      intro eq
      apply hne
      simp only [g,eq]
    have sep := centres (h (hf p hp) (hf q hq) ne)
    unfold g
    nlinarith [scale_dist (f p) (f q)]

open scoped Classical in
def missed (C : Set ℂ) : Finset ZPt :=
  window.filter (fun p => (scale:ℂ)*pt p ∉ ⋃ c ∈ C, Metric.closedBall c 1)

/-- At least 19,655,208 of these 2,500,000,000 distinct vertices remain uncovered. -/
theorem deficit (C : Set ℂ)
    (h : C.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1))) :
    19655208 ≤ (missed C).card := by
  classical
  let pred := fun p => (scale:ℂ)*pt p ∈ ⋃ c ∈ C, Metric.closedBall c 1
  have hu : (window.filter pred).card ≤ 2480344792 :=
    covered_bound C h (Finset.filter_subset pred window) (fun _ hp => (Finset.mem_filter.mp hp).2)
  have e : (window.filter pred).card + (missed C).card = window.card :=
    Finset.card_filter_add_card_filter_not pred
  rw [window_size] at e
  omega

/-- Stronger finite version: every packing misses a vertex in this particular window. -/
theorem finite_witness (C : Set ℂ)
    (h : C.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1))) :
    ∃ p ∈ window, (scale:ℂ)*pt p ∉ ⋃ c ∈ C, Metric.closedBall c 1 := by
  classical
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 19655208) (deficit C h))
  exact ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩

/-- Negative answer to Question 1, with arbitrary centres, closed unit disks,
and only disjointness of interiors required. -/
theorem not_coverable :
    ¬ ∃ C : Set ℂ, C.PairwiseDisjoint (fun c => interior (Metric.closedBall c 1)) ∧
        honeycomb (2 / √39) ⊆ ⋃ c ∈ C, Metric.closedBall c 1 := by
  rintro ⟨C,h,hcov⟩
  obtain ⟨⟨a,b⟩,hm,hmiss⟩ := finite_witness C h
  exact hmiss (hcov ⟨a,b,(window_coords hm).1, by rw [pt_eq]; rfl⟩)

#print axioms Honey.packing_bound
#print axioms Honey.deficit
#print axioms Honey.finite_witness
#print axioms Honey.not_coverable

end Honey
end
