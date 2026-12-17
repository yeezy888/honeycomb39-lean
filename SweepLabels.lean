import SweepOrder

/-!
# Labelling the two sides of an edge by a conserved flow

The sum of flows underneath an edge is independent of which endpoint
we use. At any vertex the two lists of cumulative sums have the same
start and finish. Telescoping along these lists balances each label.
-/
noncomputable section
namespace Honey.Sweep
open scoped Classical

variable {S : Finset ℂ} {r k : ℝ} {d e : Edge}
variable {A : Type} [AddCommGroup A]

def outs (u : Finset Edge) (v : ℂ) := u.filter fun d => d.1 = v
def ins (u : Finset Edge) (v : ℂ) := u.filter fun d => d.2 = v

def Conserved (S : Finset ℂ) (u : Finset Edge) (W : Edge → A) :=
  ∀ v ∈ S, ∑ d ∈ outs u v, W d = ∑ d ∈ ins u v, W d

def base (u : Finset Edge) (k : ℝ) (W : Edge → A) (v : ℂ) :=
  ∑ d ∈ u with through k d v, W d

def before (u : Finset Edge) (key : Edge → ℝ) (W : Edge → A) (b : A) (e : Edge) :=
  b + ∑ d ∈ u with key d < key e, W d

def lower (u : Finset Edge) (k : ℝ) (W : Edge → A) (e : Edge) :=
  before (outs u e.1) (slope k) W (base u k W e.1) e

def lower' (u : Finset Edge) (k : ℝ) (W : Edge → A) (e : Edge) :=
  before (ins u e.2) (fun d => -slope k d) W (base u k W e.2) e

private theorem split_left (u : Finset Edge) (W : Edge → A) (k : ℝ) (e : Edge) :
    (∑ d ∈ u with atLeft k e d, W d) =
      lower u k W e + ∑ d ∈ u with inside k e d.1, W d := by
  simp only [lower,before,base,outs,Finset.filter_filter,Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases t : through k d e.1
  · have ne : d.1 ≠ e.1 := fun eq => t.1.ne (congrArg (X k) eq)
    have z : ¬ inside k e d.1 := fun x => t.1.not_ge x.1.le
    simp [atLeft,t,ne,z]
  by_cases h : d.1 = e.1
  · have z : ¬ inside k e d.1 := fun x => x.1.ne (congrArg (X k) h.symm)
    simp [atLeft,t,z]
  simp [atLeft,t,h]

private theorem split_right (u : Finset Edge) (W : Edge → A) (k : ℝ) (e : Edge) :
    (∑ d ∈ u with atRight k e d, W d) =
      lower' u k W e + ∑ d ∈ u with inside k e d.2, W d := by
  simp only [lower',before,base,ins,Finset.filter_filter,Finset.sum_filter,
    ← Finset.sum_add_distrib,neg_lt_neg_iff]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases t : through k d e.2
  · have ne : d.2 ≠ e.2 := fun eq => t.2.1.ne (congrArg (X k) eq.symm)
    have z : ¬ inside k e d.2 := fun x => t.2.1.not_ge x.2.1.le
    simp [atRight,t,ne,z]
  by_cases h : d.2 = e.2
  · have z : ¬ inside k e d.2 := fun x => x.2.1.ne (congrArg (X k) h)
    simp [atRight,t,z]
  simp [atRight,t,h]

lemma balance_subset {u : Finset Edge} {W : Edge → A}
    (H : Conserved S u W) (ha : ∀ d ∈ u, d.1 ∈ S ∧ d.2 ∈ S)
    (P : ℂ → Prop) [DecidablePred P] :
    ∑ d ∈ u with P d.1, W d = ∑ d ∈ u with P d.2, W d := by
  have l := Finset.sum_fiberwise_of_maps_to (s:=u) (t:=S) (g:=Prod.fst)
    (fun d hd => (ha d hd).1) (fun d => if P d.1 then W d else 0)
  have m := Finset.sum_fiberwise_of_maps_to (s:=u) (t:=S) (g:=Prod.snd)
    (fun d hd => (ha d hd).2) (fun d => if P d.2 then W d else 0)
  rw [Finset.sum_filter,Finset.sum_filter,← l,← m]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases h : P v
  · refine Eq.trans (b:= ∑ d ∈ outs u v, W d) ?_ ((H v hv).trans ?_)
    · exact Finset.sum_congr rfl fun d hd => if_pos ((Finset.mem_filter.mp hd).2.symm ▸ h)
    · exact Finset.sum_congr rfl fun d hd => (if_pos ((Finset.mem_filter.mp hd).2.symm ▸ h)).symm
  · rw [Finset.sum_eq_zero,Finset.sum_eq_zero]
    all_goals intro d hd; apply if_neg; rwa [(Finset.mem_filter.mp hd).2]

theorem lower_eq (G : Drawing S r k) {W : Edge → A}
    (H : Conserved S (U S r k) W) (he : e ∈ U S r k) :
    lower (U S r k) k W e = lower' (U S r k) k W e := by
  have eq : (U S r k).filter (atLeft k e) = (U S r k).filter (atRight k e) :=
    Finset.filter_congr fun _ hd => transport G hd he
  have b := balance_subset H
    (fun d hd => ⟨(mem_U.mp hd).1,(mem_U.mp hd).2.1⟩) (inside k e)
  apply add_right_cancel (b:=(∑ d ∈ U S r k with inside k e d.2, W d))
  rw [← split_right,← eq,split_left,b]

/-- Consecutive differences of a function along a finite ordered list. -/
theorem telescope (D : Finset Edge) (key : Edge → ℝ)
    (inj : Set.InjOn key D) (W : Edge → A) (b : A) (P : A → ℤ) :
    ∑ d ∈ D, (P (before D key W b d + W d) - P (before D key W b d)) =
      P (b + ∑ d ∈ D, W d) - P b := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with emp|ne
    · simp [emp]
    obtain ⟨e,he,hmax⟩ := Finset.exists_max_image D key ne
    have endEq : D.filter (fun d => key d < key e) = D.erase e := by
      ext d
      rw [Finset.mem_filter,Finset.mem_erase]
      constructor
      · exact fun h => ⟨fun eq => h.2.ne (congrArg key eq),h.1⟩
      · exact fun h => ⟨h.2,lt_of_le_of_ne (hmax d h.2) fun eq => h.1 (inj h.2 he eq)⟩
    have ev (d) (hd : d ∈ D.erase e) : before D key W b d = before (D.erase e) key W b d := by
      have filt : D.filter (fun i => key i < key d) =
          (D.erase e).filter (fun i => key i < key d) := by
        ext i
        rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_erase]
        constructor
        · exact fun z => ⟨⟨fun eq => (z.2.trans_le (hmax d (Finset.mem_of_mem_erase hd))).ne
              (congrArg key eq),z.1⟩,z.2⟩
        exact fun z => ⟨z.1.2,z.2⟩
      rw [before,before,filt]
    have prev := ih _ (Finset.erase_ssubset he)
      (inj.mono (show ↑(D.erase e) ⊆ (D:Set Edge) from fun _ hx => Finset.mem_of_mem_erase hx))
    have prev' : ∑ d ∈ D.erase e,
        (P (before D key W b d + W d) - P (before D key W b d)) =
        P (b + ∑ d ∈ D.erase e, W d) - P b :=
      (Finset.sum_congr rfl fun d hd => by rw [ev d hd]).trans prev
    rw [← Finset.sum_erase_add _ _ he, prev', before, endEq, add_assoc b,
      Finset.sum_erase_add _ W he]
    ring

def label (u : Finset Edge) (k : ℝ) (W : Edge → A) (e : Edge) :=
  if lo k e < hi k e then lower u k W e + W e else lower u k W e.swap

lemma label_up {u : Finset Edge} {W : Edge → A} (he : e ∈ U S r k) :
    label u k W e = lower u k W e + W e := if_pos (Finset.mem_filter.mp he).2

lemma label_down {u : Finset Edge} {W : Edge → A} (he : e ∈ U S r k) :
    label u k W e.swap = lower u k W e := by
  have h : ¬lo k e.swap < hi k e.swap := not_lt_of_ge ((mem_U.mp he).2.2.2.2.le)
  rw [label,if_neg h,Prod.swap_swap]


theorem oriented (G : Drawing S r k) (he : e ∈ darts S r) :
    e ∈ U S r k ∨ e.swap ∈ U S r k := by
  obtain ⟨a,b,n,_⟩ := mem_darts.mp he
  have ne : lo k e ≠ hi k e := fun h => n (G.inj a b h)
  rcases lt_or_gt_of_ne ne with h|h
  · exact Or.inl (Finset.mem_filter.mpr ⟨he,h⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨swap_dart he,h⟩)

theorem label_balance (G : Drawing S r k) {W : Edge → A}
    (H : Conserved S (U S r k) W) (P : A → ℤ) {v : ℂ} (hv : v ∈ S) :
    let L := label (U S r k) k W
    ∑ d ∈ outs (U S r k) v, (P (L d) - P (L d.swap)) =
    ∑ d ∈ ins (U S r k) v, (P (L d) - P (L d.swap)) := by
  let u := U S r k
  let b := base u k W v
  have hl : Set.InjOn (slope k) ↑(outs u v) := by
    intro d hd e he
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hd
    obtain ⟨n,t⟩ := Finset.mem_filter.mp he
    exact slope_inj₁ G m n (h.trans t.symm)
  have hr : Set.InjOn (fun d => -slope k d) ↑(ins u v) := by
    intro d hd e he h
    obtain ⟨m,l⟩ := Finset.mem_filter.mp hd
    obtain ⟨n,t⟩ := Finset.mem_filter.mp he
    exact slope_inj₂ G m n (l.trans t.symm) (neg_injective h)
  have out := telescope _ _ hl W b P
  have inn := telescope _ _ hr W b P
  rw [show ∑ d ∈ outs u v, W d = ∑ d ∈ ins u v, W d from H v hv] at out
  dsimp only
  refine Eq.trans ?_ (out.trans (inn.symm.trans ?_))
  · apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨m,l⟩ := Finset.mem_filter.mp hd
    rw [label_up m,label_down m, lower,l]
  · apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨m,l⟩ := Finset.mem_filter.mp hd
    rw [label_up m,label_down m,lower_eq G H m,lower',l]

/-- Every edge side with a nonzero jump continues through its terminal vertex. -/
theorem next_dart (G : Drawing S r k) {W : Edge → A}
    (H : Conserved S (U S r k) W) (he : e ∈ darts S r)
    (hn : label (U S r k) k W e ≠ label (U S r k) k W e.swap) :
    let L := label (U S r k) k W
    ∃ d ∈ darts S r, d.1 = e.2 ∧ L d = L e ∧ L d ≠ L d.swap := by
  let u := U S r k
  let L := label u k W
  let P := fun x : A => if x = L e then (1:ℤ) else 0
  let Δ := fun d : Edge => P (L d) - P (L d.swap)
  have b : ∑ d ∈ outs u e.2, Δ d = ∑ d ∈ ins u e.2, Δ d :=
    label_balance G H P (mem_darts.mp he).2.1
  dsimp only
  by_contra contra
  have nop (d : Edge) (hd : d ∈ darts S r) (hv : d.1 = e.2) :
      P (L d) ≤ P (L d.swap) := by
    by_cases eq : L d = L e
    · have same : L d = L d.swap := by
        by_contra n
        exact contra ⟨d,hd,hv,eq,n⟩
      exact le_of_eq (congrArg P same)
    dsimp only [P]
    rw [if_neg eq]
    split <;> norm_num
  have ol (d) (hd : d ∈ outs u e.2) : Δ d ≤ 0 := by
    obtain ⟨a,t⟩ := Finset.mem_filter.mp hd
    exact sub_nonpos.mpr (nop d (Finset.mem_filter.mp a).1 t)
  have il (d) (hd : d ∈ ins u e.2) : 0 ≤ Δ d := by
    obtain ⟨a,t⟩ := Finset.mem_filter.mp hd
    have p := nop d.swap (swap_dart (Finset.mem_filter.mp a).1) t
    rw [Prod.swap_swap] at p
    exact sub_nonneg.mpr p
  have eq : Δ e = 1 := by
    change L e ≠ L e.swap at hn
    simp [Δ,P,hn.symm]
  rcases oriented G he with a|a
  · have m : e ∈ ins u e.2 := Finset.mem_filter.mpr ⟨a,rfl⟩
    have pos := Finset.sum_pos' il ⟨e,m,by omega⟩
    exact pos.not_ge (b ▸ Finset.sum_nonpos ol)
  · have m : e.swap ∈ outs u e.2 := Finset.mem_filter.mpr ⟨a,rfl⟩
    have neg : Δ e.swap = -1 := by
      unfold Δ at *
      rw [Prod.swap_swap]
      linarith
    have lt : ∑ d ∈ outs u e.2, Δ d < ∑ _d ∈ outs u e.2, (0:ℤ) :=
      Finset.sum_lt_sum ol ⟨_,m,by omega⟩
    rw [Finset.sum_const_zero,b] at lt
    exact lt.not_ge (Finset.sum_nonneg il)

end Honey.Sweep
end
