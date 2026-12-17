import Honeycomb39
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The exact cost of one half-lens

The integrand is the length of a vertical chord in a radius-√13 disk.
The right-hand endpoint of integration is allowed to be singular for
the derivative of arcsin. Only interior derivatives are needed.
-/
noncomputable section
namespace Honey.Refined
open MeasureTheory Real Set

def t : ℝ := √13
def R : ℝ := √39 / 2
def B : ℝ := √163 / 4
def A : ℝ := 39 * √3 / 2
def gain : ℝ := A / 77
def L₀ : ℝ := 13 * π / 3 - 13 * √3 / 2
def price : ℝ := 117 * √3 / 154

lemma t_pos : 0 < t := by unfold t; positivity
lemma R_pos : 0 < R := by unfold R; positivity
lemma B_pos : 0 < B := by unfold B; positivity
lemma t_sq : t^2 = 13 := Real.sq_sqrt (by norm_num)
lemma R_sq : R^2 = 39/4 := by
  unfold R
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num
lemma B_sq : B^2 = 163/16 := by
  unfold B
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num
lemma R_B : R < B := by nlinarith [R_sq,B_sq,R_pos,B_pos]
lemma B_t : B < t := by nlinarith [B_sq,t_sq,B_pos,t_pos]
lemma R_t : R < t := R_B.trans B_t
lemma R_add_t : R + t < 7 := by
  have a : R < 25/8 := by nlinarith [R_sq]
  have b : t < 29/8 := by nlinarith [t_sq]
  linarith
lemma A_pos : 0 < A := by unfold A; positivity
lemma gain_pos : 0 < gain := by unfold gain A; positivity
lemma price_pos : 0 < price := by unfold price; positivity

def top (x : ℝ) := √(13 - x^2)
def chord (x : ℝ) := 2*top x
def halfLens (a : ℝ) := ∫ x in a..t, chord x
def primitive (x : ℝ) := x*top x + 13 * arcsin (x/t)

lemma chord_cont : Continuous chord := by unfold chord top; fun_prop
lemma halfLens_nn {a : ℝ} (ha : a ≤ t) : 0 ≤ halfLens a :=
  intervalIntegral.integral_nonneg ha (fun _ _ => by unfold chord top; positivity)

lemma primitive_deriv {x : ℝ} (hx : x ∈ Ioo R t) :
    HasDerivAt primitive (chord x) x := by
  have x0 := R_pos.trans hx.1
  have less : x / t < 1 := (div_lt_one t_pos).mpr hx.2
  have pos : 0 < x / t := div_pos x0 t_pos
  have no : 0 < 13 - x^2 := by nlinarith only [t_sq,x0,hx.2]
  have ht := t_pos
  have rt := Real.sqrt_pos.mpr no
  have a : HasDerivAt top ((-(2*x))/(2*top x)) x := by
    unfold top
    simpa using (((hasDerivAt_id' x).pow 2).const_sub (13:ℝ)).sqrt no.ne'
  have rat := (hasDerivAt_id' x).div_const t
  have b := (Real.hasDerivAt_arcsin (x:=x/t) (by linarith) less.ne).comp x rat
  have z : √(1 - (x/t)^2) = √(13 - x^2)/t := by
    have eq : 1 - (x/t)^2 = (13-x^2)/t^2 := by
      rw [div_pow,t_sq]
      ring
    rw [eq,Real.sqrt_div no.le,Real.sqrt_sq ht.le]
  rw [z] at b
  have d := ((hasDerivAt_id' x).mul a).add (b.const_mul 13)
  convert d using 1 <;> try rfl
  unfold chord top
  field_simp
  nlinarith only [Real.sq_sqrt no.le]

lemma R_ratio : R / t = √3/2 := by
  have h : R = √3*t/2 := by
    unfold R t
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  rw [h]
  field_simp [t_pos.ne']

/-- The lens at tangency is twice this integral. -/
theorem halfLens_at_R : halfLens R = L₀/2 := by
  have arc : arcsin (√3/2) = π/3 := by
    rw [← Real.sin_pi_div_three]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have u : top R = t/2 := by
    have e : 13 - R^2 = (t/2)^2 := by nlinarith only [t_sq,R_sq]
    rw [top,e,Real.sqrt_sq (by linarith [t_pos])]
  have v : top t = 0 := by simp [top,t_sq]
  have ct : Continuous primitive := by
    unfold primitive top
    fun_prop
  rw [halfLens,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le R_t.le
    ct.continuousOn (fun _ hx => primitive_deriv hx) (chord_cont.intervalIntegrable _ _)]
  rw [primitive,primitive,u,v,R_ratio,arc,div_self t_pos.ne',Real.arcsin_one]
  have h : R = √3/2*t := (div_eq_iff t_pos.ne').mp R_ratio
  rw [h,L₀]
  linear_combination -(√3/4) * t_sq


lemma width : 7/104 < B - R := by
  have a : B < 13/4 := by nlinarith [B_sq]
  have b : R < 13/4 := by nlinarith [R_sq]
  by_contra! h
  nlinarith only [B_sq,R_sq,a,b,
    mul_le_mul_of_nonneg_right h (add_pos B_pos R_pos).le]

lemma strict_gain : gain < (7/104)*(√45/2)*2 := by
  have h : (√45)^2 = 45 := Real.sq_sqrt (by norm_num)
  unfold gain A
  nlinarith [h, sq3, Real.sqrt_nonneg 45, sqrt3pos]

/-- A rectangle of width B-R and height √45/2 fits in the removed slice. -/
theorem halfLens_gap : gain/2 ≤ halfLens R - halfLens B := by
  have m : (∫ _x in R..B, √45/2) ≤ ∫ x in R..B, chord x := by
    apply intervalIntegral.integral_mono_on R_B.le
      (continuous_const.intervalIntegrable _ _) (chord_cont.intervalIntegrable _ _)
    intro x hx
    have a : 45/16 ≤ 13 - x^2 := by nlinarith [hx.1,hx.2,R_pos,B_sq]
    have b := Real.sqrt_le_sqrt a
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 45),
      show √16 = 4 by rw [show (16:ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num)]] at b
    unfold chord top
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at m
  have q := intervalIntegral.integral_add_adjacent_intervals
    (chord_cont.intervalIntegrable R B (μ:=volume))
    (chord_cont.intervalIntegrable B t (μ:=volume))
  have low := mul_le_mul_of_nonneg_right width.le
    (show 0 ≤ √45/2 by positivity)
  unfold halfLens
  linarith only [strict_gain,m,q,low]

theorem gain_le : gain ≤ L₀ := by
  have h := halfLens_gap
  rw [halfLens_at_R] at h
  linarith [halfLens_nn B_t.le]

end Honey.Refined
end
