import SweepLabels

/-!
# An edge count by rank and nullity

Assign all real circulations simultaneously to the oriented edges.
Each side carries a linear functional on the circulation space. Differences
of the two functionals recover every coordinate, so the number of distinct
labels on sides with nonzero jump is at least E - V. This argument includes
disconnected graphs, isolated vertices and bridges without special cases.
-/
noncomputable section
namespace Honey.Sweep
open scoped Classical
open Module

variable {S : Finset ℂ} {r k : ℝ}

def active {A : Type} (D : Finset Edge) (L : Edge → A) :=
  D.filter fun d => L d ≠ L d.swap

def labels {A : Type} (D : Finset Edge) (L : Edge → A) :=
  (active D L).image L

def coord (u : Finset Edge) (d : Edge) : (↥u → ℝ) →ₗ[ℝ] ℝ :=
  if h : d ∈ u then LinearMap.proj (R:=ℝ) (φ:=fun _ : ↥u => ℝ) ⟨d,h⟩ else 0

def divMap (S : Finset ℂ) (u : Finset Edge) : (↥u → ℝ) →ₗ[ℝ] (↥S → ℝ) :=
  LinearMap.pi fun v : ↥S =>
    (∑ d ∈ outs u v.1, coord u d) - ∑ d ∈ ins u v.1, coord u d

abbrev Flows (S : Finset ℂ) (u : Finset Edge) := ↥(divMap S u).ker
abbrev Values (S : Finset ℂ) (u : Finset Edge) := Flows S u →ₗ[ℝ] ℝ

def allFlows (S : Finset ℂ) (u : Finset Edge) (d : Edge) : Values S u :=
  (coord u d).comp (divMap S u).ker.subtype

lemma allFlows_apply {u : Finset Edge} (d : ↥u) (f : Flows S u) :
    allFlows S u d.val f = f.val d := by
  simp [allFlows,coord,d.property]

lemma allFlows_balance (S : Finset ℂ) (u : Finset Edge) :
    Conserved S u (allFlows S u) := by
  intro v hv
  apply LinearMap.ext
  intro f
  have h := congrFun (LinearMap.mem_ker.mp f.property) (⟨v,hv⟩:↥S)
  simp only [divMap,LinearMap.pi_apply,LinearMap.sub_apply,LinearMap.sum_apply,
    Pi.zero_apply,sub_eq_zero] at h
  simpa only [allFlows,LinearMap.sum_apply,LinearMap.comp_apply,Submodule.subtype_apply] using h

def face (S : Finset ℂ) (r k : ℝ) :=
  label (U S r k) k (allFlows S (U S r k))

theorem face_diff (d : ↥(U S r k)) :
    face S r k d.val - face S r k d.val.swap = allFlows S (U S r k) d.val := by
  rw [face,label_up d.property,label_down d.property,add_sub_cancel_left]

theorem face_rank (S : Finset ℂ) (r k : ℝ) :
    (U S r k).card ≤ S.card + (labels (darts S r) (face S r k)).card := by
  let u := U S r k
  let L := face S r k
  let B := labels (darts S r) L
  let M : Flows S u →ₗ[ℝ] (↥B → ℝ) := LinearMap.pi (fun a : ↥B => a.val)
  have inj : Function.Injective M := by
    intro f g eq
    have same (p) (hp : p ∈ darts S r) (hn : L p ≠ L p.swap) : L p f = L p g := by
      have h : L p ∈ B := Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hn⟩,rfl⟩
      exact congrFun eq (⟨L p,h⟩ : ↥B)
    apply Subtype.ext
    funext d
    rw [← allFlows_apply d f,← allFlows_apply d g,← face_diff d]
    change L d.val f - L d.val.swap f = L d.val g - L d.val.swap g
    by_cases e : L d.val = L d.val.swap
    · rw [e,sub_self,sub_self]
    have hd : d.val ∈ darts S r := (Finset.mem_filter.mp d.property).1
    have h' : L d.val.swap ≠ L d.val.swap.swap := by rw [Prod.swap_swap]; exact Ne.symm e
    rw [same _ hd e, same _ (swap_dart hd) h']
  have a := LinearMap.finrank_le_finrank_of_injective inj
  have b := (divMap S u).range.finrank_le
  have c := (divMap S u).finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_coe] at a b c
  change u.card ≤ S.card + B.card
  exact c ▸ Nat.add_le_add b a

theorem darts_card (G : Drawing S r k) :
    (darts S r).card = 2 * (U S r k).card := by
  let t := (U S r k).image Prod.swap
  have part : darts S r = U S r k ∪ t := by
    ext d
    simp only [t,Finset.mem_union,Finset.mem_image]
    constructor
    · intro hd
      rcases oriented G hd with h|h
      · exact Or.inl h
      exact Or.inr ⟨_,h,Prod.swap_swap d⟩
    · rintro (h|⟨a,ha,rfl⟩)
      · exact (Finset.mem_filter.mp h).1
      exact swap_dart (Finset.mem_filter.mp ha).1
  have dis : Disjoint (U S r k) t := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd ht
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
    exact ((mem_U.mp hd).2.2.2.2).not_ge (mem_U.mp he).2.2.2.2.le
  have card : t.card = (U S r k).card :=
    Finset.card_image_of_injective _ (fun _ _ h => by simpa using congrArg Prod.swap h)
  rw [part, Finset.card_union_of_disjoint dis,card,two_mul]

end Honey.Sweep
end
