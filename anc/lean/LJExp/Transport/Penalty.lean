import LJExp.Transport.Concentration
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exponential moment of the distance from a set

For a penalty `d` vanishing on `A`, the normalized integral of
`exp (c d²/2)` is bounded by the reciprocal of the probability of `A`.
The hypothesis on the midpoint deficit is in the metric used for `d`.
-/

open MeasureTheory Set Filter Topology
namespace LJ.Exp.Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem penalty_moment {K d : E → ℝ} {c : ℝ} {A : Set E}
    (hK : Continuous K) (hd : Continuous d) (hc : 0 < c)
    (hZ : Integrable (fun x => Real.exp (-K x)) μ)
    (hA : MeasurableSet A) (h0 : ∀ x ∈ A, d x = 0)
    (hp : 0 < ∫ x in A, Real.exp (-K x) ∂μ)
    (hgap : ∀ x y, c * (d x - d y) ^ 2 ≤ K x + K y - 2 * K ((2 : ℝ)⁻¹ • (x + y))) :
    Integrable (fun x => Real.exp (c / 2 * d x ^ 2 - K x)) μ ∧
    (∫ x, Real.exp (c / 2 * d x ^ 2 - K x) ∂μ) * (∫ x in A, Real.exp (-K x) ∂μ) ≤
      (∫ x, Real.exp (-K x) ∂μ) ^ 2 := by
  let f := fun x => Real.exp (c / 2 * d x ^ 2 - K x)
  let g := fun x => Real.exp (-c * d x ^ 2 - K x)
  let p := fun x => Real.exp (-K x)
  have hf : Continuous f := Real.continuous_exp.comp ((continuous_const.mul (hd.pow 2)).sub hK)
  have hg : Continuous g := Real.continuous_exp.comp ((continuous_const.mul (hd.pow 2)).sub hK)
  have hmid (x y : E) : f x * g y ≤ p ((2 : ℝ)⁻¹ • (x + y)) ^ 2 := by
    unfold f g p
    rw [← Real.exp_add, pow_two (Real.exp _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hgap x y, mul_nonneg hc.le (sq_nonneg (d x - 2 * d y))]
  have hG : A.indicator p ≤ g := by
    intro x
    by_cases hx : x ∈ A
    · simp [indicator_of_mem hx, p, g, h0 x hx]
    · rw [indicator_of_notMem hx]; exact (Real.exp_pos _).le
  have hbound {F : E → ℝ} (hi : Integrable F μ) (hle : F ≤ f) (hn : ∀ x, 0 ≤ F x) :
      (∫ x, F x ∂μ) * (∫ x in A, p x ∂μ) ≤ (∫ x, p x ∂μ) ^ 2 := by
    rw [← integral_indicator hA]
    exact midpoint_haar hf hg (Real.continuous_exp.comp hK.neg)
      (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
      hi (hZ.indicator hA) hZ hle hG hn hmid
  have hi : Integrable f μ := by
    have he := aecover_closedBall (μ := μ) (x := (0 : E)) tendsto_natCast_atTop_atTop
    have hfi (r : ℝ) : IntegrableOn f (Metric.closedBall 0 r) μ :=
      hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    refine he.integrable_of_integral_bounded_of_nonneg_ae
      ((∫ x, p x ∂μ) ^ 2 / (∫ x in A, p x ∂μ)) (fun j => hfi j)
      (ae_of_all _ fun x => (Real.exp_pos _).le) (Eventually.of_forall fun r => ?_)
    rw [le_div_iff₀ hp, ← integral_indicator measurableSet_closedBall]
    exact hbound ((integrable_indicator_iff measurableSet_closedBall).mpr (hfi r))
      (indicator_le_self' fun _ _ => (Real.exp_pos _).le)
      (indicator_nonneg fun _ _ => (Real.exp_pos _).le)
  exact ⟨hi, hbound hi le_rfl (fun _ => (Real.exp_pos _).le)⟩

end LJ.Exp.Transport
