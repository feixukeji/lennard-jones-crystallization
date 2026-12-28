import LJExp.Finite.Canonical

/-!
# A sufficient comparison using partition functions alone

The upper bound here is on the partition function with an exponential
reward. Jensen gives the canonical comparison used in `Reduction`. The
normalization is the unordered one on both sides.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp.Finite

open LowStatement (partition confs)

variable {N : ℕ} {β θ F C E : ℝ} {Λ : Set Plane} {U H : (Fin N → Plane) → ℝ}

noncomputable def rewarded (β θ : ℝ) (Λ : Set Plane) {N : ℕ}
    (U H : (Fin N → Plane) → ℝ) : ℝ≥0∞ :=
  (N.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x in confs Λ N,
    ENNReal.ofReal (Real.exp (-β * U x + θ * β * H x))

theorem reward_jensen (hβ : 0 ≤ β) (hθ : 0 ≤ θ) (hH : Measurable H)
    (hh : ∀ x, 0 ≤ H x ∧ H x ≤ N) (hz : 0 < partition β Λ U) :
    ENNReal.ofReal (Real.exp (Real.log (partition β Λ U) + θ * β * canonMean β Λ U H)) ≤
      rewarded β θ Λ U H := by
  let μ := (volume : Measure (Fin N → Plane)).restrict (confs Λ N)
  let W := fun x => Real.exp (-β * U x)
  let Y := fun x => Real.exp (-β * U x + θ * β * H x)
  let t := θ * β
  let M := canonMean β Λ U H
  have hp : 0 < ∫ x, W x ∂μ := pos_of_mul_pos_right hz (by positivity)
  have hi : Integrable W μ := by
    by_contra hn
    exact hp.ne' (integral_undef hn)
  have ht : 0 ≤ t := mul_nonneg hθ hβ
  have hY : Integrable Y μ := by
    have he : Y = fun x => W x * Real.exp (t * H x) := by
      funext x; exact Real.exp_add _ _
    rw [he]
    refine (hi.mul_const (Real.exp (t * N))).mono'
      (hi.aestronglyMeasurable.mul (hH.const_mul t).exp.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hh x).2 ht))
      (Real.exp_pos _).le
  have hHW : Integrable (fun x => H x * W x) μ := by
    refine (hi.const_mul (N : ℝ)).mono' (hH.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hh x).1 (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (hh x).2 (Real.exp_pos _).le
  have hM : (∫ x, H x * W x ∂μ) = M * ∫ x, W x ∂μ :=
    (div_mul_cancel₀ _ hp.ne').symm
  have h1 : Real.exp (t * M) * (∫ x, W x ∂μ) ≤ ∫ x, Y x ∂μ := by
    have hi₁ := hHW.const_mul t
    have hi₂ := hi.const_mul (1 - t * M)
    refine le_trans (le_of_eq ?_) (integral_mono
      ((hi₁.add hi₂).const_mul (Real.exp (t * M))) hY (fun x => ?_))
    · simp only [Pi.add_apply]
      rw [integral_const_mul, integral_add hi₁ hi₂, integral_const_mul, integral_const_mul, hM]
      ring
    · have he : Y x = Real.exp (t * M) * (Real.exp (t * (H x - M)) * W x) := by
        unfold Y W t; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [he]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
        (show 0 ≤ W x from (Real.exp_pos _).le))
      simp only [Pi.add_apply]
      ring
  rw [Real.exp_add, Real.exp_log hz, rewarded,
    ← ofReal_integral_eq_lintegral_ofReal hY (Eventually.of_forall fun _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1
    (show 0 ≤ (N.factorial : ℝ)⁻¹ by positivity)))
  change ((N.factorial : ℝ)⁻¹ * (∫ x, W x ∂μ)) * Real.exp (t * M) = _
  ring

theorem Comparison.of_reward (hβ : 0 ≤ β) (hθ : 0 ≤ θ) (hH : Measurable H)
    (hh : ∀ x, 0 ≤ H x ∧ H x ≤ N)
    (hl : Real.exp (F - C * β * N * E) ≤ partition β Λ U)
    (hu : rewarded β θ Λ U H ≤ ENNReal.ofReal (Real.exp (F + C * β * N * E))) :
    Comparison β θ C E Λ U H := by
  have h := (reward_jensen hβ hθ hH hh ((Real.exp_pos _).trans_le hl)).trans hu
  exact ⟨F, hl, Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h)⟩

end LJ.Exp.Finite
