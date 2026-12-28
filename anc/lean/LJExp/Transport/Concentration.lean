import LJExp.Transport.Cube
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential tails from the midpoint inequality

The estimate uses the midpoint deficit only in the observed direction.
It does not depend on the dimension. Truncating the integrals before
the change of variables avoids an integrability assumption on the tilts.
-/

open MeasureTheory Filter Set
open scoped ENNReal
namespace LJ.Exp.Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem midpoint_haar {f g h F G : E → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hp : ∀ x, 0 < f x) (hq : ∀ x, 0 < g x) (hr : ∀ x, 0 < h x)
    (fi : Integrable F μ) (gi : Integrable G μ) (hi : Integrable h μ)
    (hF : F ≤ f) (hG : G ≤ g) (h0 : ∀ x, 0 ≤ F x)
    (hmid : ∀ x y, f x * g y ≤ h ((2 : ℝ)⁻¹ • (x + y)) ^ 2) :
    (∫ x, F x ∂μ) * (∫ x, G x ∂μ) ≤ (∫ x, h x ∂μ) ^ 2 := by
  let n := Module.finrank ℝ E
  let e : Vec n ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [Vec, n])
  let ν : Measure E := (volume : Measure (Vec n)).map e
  have : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map _
  let c : ℝ≥0∞ := Measure.addHaarScalarFactor μ ν
  have hc : c ≠ 0 := ENNReal.coe_ne_zero.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  have hct : c ≠ ⊤ := ENNReal.coe_ne_top
  have he : μ = c • ν := Measure.isAddLeftInvariant_eq_smul _ _
  have hI (u : E → ℝ) (hu : Integrable u μ) :
      Integrable (u ∘ e) ∧ ∫ x, u x ∂μ = c.toReal * ∫ x, (u ∘ e) x := by
    rw [he] at hu ⊢
    have hν : Integrable u ν := (integrable_smul_measure hc hct).mp hu
    refine ⟨hν.comp_measurable e.continuous.measurable, ?_⟩
    rw [integral_smul_measure, smul_eq_mul]
    exact congrArg (c.toReal * ·)
      (integral_map e.continuous.measurable.aemeasurable hν.aestronglyMeasurable)
  obtain ⟨if', ef⟩ := hI _ fi
  obtain ⟨ig', eg⟩ := hI _ gi
  obtain ⟨ih', eh⟩ := hI _ hi
  have h' := midpoint_integral (hf.comp e.continuous) (hg.comp e.continuous)
    (hh.comp e.continuous) (fun _ => hp _) (fun _ => hq _) (fun _ => hr _) if' ig' ih'
    (fun _ => hF _) (fun _ => hG _) (fun _ => h0 _) fun x y => by
      simp only [Function.comp_apply, avg, map_smul, map_add]
      exact hmid _ _
  rw [ef, eg, eh, mul_pow, mul_mul_mul_comm, ← pow_two]
  exact mul_le_mul_of_nonneg_left h' (sq_nonneg _)

/-- An integrable minorant for the opposite tilt suffices. -/
theorem tail_of_tilt {K u : E → ℝ} {c r : ℝ} (hK : Continuous K) (hu : Continuous u)
    (hZ : Integrable (fun x => Real.exp (-K x)) μ)
    (htilt : ∀ t : ℝ, ∃ G : E → ℝ, Integrable G μ ∧
      (∀ x, G x ≤ Real.exp (-t * u x - K x)) ∧
      (∫ x, Real.exp (-K x) ∂μ) ≤ ∫ x, G x ∂μ)
    (hc : 0 < c) (hr : 0 ≤ r)
    (hmid : ∀ x y, c * (u x - u y) ^ 2 ≤ K x + K y - 2 * K ((2 : ℝ)⁻¹ • (x + y))) :
    ∫ x in {x | r ≤ u x}, Real.exp (-K x) ∂μ ≤
      Real.exp (-c * r ^ 2) * ∫ x, Real.exp (-K x) ∂μ := by
  let p := fun x => Real.exp (-K x)
  let Z := ∫ x, p x ∂μ
  let A := {x | r ≤ u x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hu.measurable
  have hp (x) : 0 < p x := Real.exp_pos _
  have hz : 0 ≤ Z := integral_nonneg fun x => (hp x).le
  rcases hz.eq_or_lt with hz0 | hz0
  · have h := setIntegral_le_integral hZ (ae_of_all _ fun x => (hp x).le) (s := A)
    change _ ≤ Real.exp _ * Z
    rw [← hz0, mul_zero]
    exact h.trans hz0.ge
  let t := 2 * c * r
  let q := c * r ^ 2 / 2
  let f := fun x => Real.exp (t * u x - K x)
  let g := fun x => Real.exp (-t * u x - K x)
  let h := fun x => Real.exp q * p x
  let F := A.indicator (fun x => Real.exp (t * r) * p x)
  obtain ⟨G, hg', hG, h2⟩ := htilt t
  have hf : Continuous f := Real.continuous_exp.comp ((continuous_const.mul hu).sub hK)
  have hg : Continuous g := Real.continuous_exp.comp ((continuous_const.mul hu).sub hK)
  have hh : Continuous h := continuous_const.mul (Real.continuous_exp.comp hK.neg)
  have hF : F ≤ f := by
    intro x
    by_cases hx : x ∈ A
    · rw [show F x = _ from indicator_of_mem hx _, show p x = _ from rfl, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have htx := mul_le_mul_of_nonneg_left (show r ≤ u x from hx) (show 0 ≤ t by unfold t; positivity)
      linarith
    · rw [show F x = 0 from indicator_of_notMem hx _]; exact (Real.exp_pos _).le
  have h0 (x) : 0 ≤ F x := indicator_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le (hp _).le) _
  have hm (x y) : f x * g y ≤ h ((2 : ℝ)⁻¹ • (x + y)) ^ 2 := by
    unfold f g h p
    rw [← Real.exp_add, ← Real.exp_add, pow_two, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold q t
    linarith only [hmid x y, mul_nonneg hc.le (sq_nonneg (u x - u y - r))]
  have hf' : Integrable F μ := (hZ.const_mul _).indicator hA
  have h1 := midpoint_haar hf hg hh (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    (fun _ => mul_pos (Real.exp_pos _) (hp _)) hf' hg' (hZ.const_mul _) hF hG h0 hm
  have h3 : ∫ x, F x ∂μ = Real.exp (t*r) * ∫ x in A, p x ∂μ := by
    unfold F
    rw [integral_indicator hA, integral_const_mul]
  have h4 : ∫ x, h x ∂μ = Real.exp q * Z := integral_const_mul _ _
  have h' : (∫ x, F x ∂μ) * Z ≤ (∫ x, h x ∂μ) ^ 2 :=
    (mul_le_mul_of_nonneg_left h2 (integral_nonneg h0)).trans h1
  rw [h3, h4, mul_pow, pow_two Z, ← mul_assoc] at h'
  have h5 := le_of_mul_le_mul_right h' hz0
  apply le_of_mul_le_mul_left _ (Real.exp_pos (t*r))
  refine h5.trans (le_of_eq ?_)
  rw [← mul_assoc, pow_two, ← Real.exp_add, ← Real.exp_add,
    show q + q = t*r + -c*r^2 by unfold q t; ring]

/-- The one-sided tail of a centred observable. `K` includes the linear
tilt and any mass term. The normalizing integral occurs on the right. -/
theorem upper_tail {K u : E → ℝ} {c r : ℝ} (hK : Continuous K) (hu : Continuous u)
    (hZ : Integrable (fun x => Real.exp (-K x)) μ)
    (hi : Integrable (fun x => u x * Real.exp (-K x)) μ)
    (hmean : ∫ x, u x * Real.exp (-K x) ∂μ = 0)
    (hc : 0 < c) (hr : 0 ≤ r)
    (hmid : ∀ x y, c * (u x - u y) ^ 2 ≤ K x + K y - 2 * K ((2 : ℝ)⁻¹ • (x + y))) :
    ∫ x in {x | r ≤ u x}, Real.exp (-K x) ∂μ ≤
      Real.exp (-c * r ^ 2) * ∫ x, Real.exp (-K x) ∂μ := by
  refine tail_of_tilt hK hu hZ (fun t => ?_) hc hr hmid
  refine ⟨_, hZ.sub' (hi.const_mul t), fun x => ?_, ?_⟩
  · have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t * u x)) (Real.exp_pos (-K x)).le
    rw [sub_eq_add_neg (-t * u x), Real.exp_add]
    linarith
  · rw [integral_sub hZ (hi.const_mul _), integral_const_mul, hmean, mul_zero, sub_zero]

end LJ.Exp.Transport
