import LJExp.Pinned.Test

/-! # Upper comparison with a signed first variation

Use the midpoint inequality with the perturbed weight on one side and
the opposite correction to the reference weight on the other. Testing
the second factor by an affine minorant avoids any smallness assumption
on the *total* perturbation. Only its cost under the reference law enters.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration

variable {I : Type} [Fintype I] {T S Y : (I → Plane) → ℝ} {B D : ℝ}

/-- An integrated form of a one-sided midpoint comparison. `Y` can have
either sign. In applications it is minus the first variation plus a
quadratic error, evaluated on the unperturbed ensemble. -/
theorem midpoint_upper (h : Moments T B) (hs : Continuous S) (hy : Continuous Y)
    (hc : Mean (density T) Y (D * part T))
    (hmid : ∀ x y, 2 * T ((2:ℝ)⁻¹ • (x+y)) ≤ S x + T y + Y y) :
    (∫⁻ x, ee (-S x)) ≤ ee (Real.log (part T) + D) := by
  let p := fun x => Real.exp (-T x)
  let f := fun x => Real.exp (-S x)
  let g := fun x => Real.exp (-T x - Y x)
  let a := fun x => Real.exp (-D) * ((D+1) * p x - p x * Y x)
  have hp : Continuous p := h.cont.neg.rexp
  have hf : Continuous f := hs.neg.rexp
  have hg : Continuous g := by have := h.cont; unfold g; fun_prop
  have hm : Measurable fun x => ENNReal.ofReal (p x) := hp.measurable.ennreal_ofReal
  have hn : ∀ᵐ x ∂volume, ENNReal.ofReal (p x) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  obtain ⟨hi,hle⟩ := hc
  change Integrable Y (volume.withDensity (fun x => ENNReal.ofReal (p x))) at hi
  change (∫ x, Y x ∂volume.withDensity (fun x => ENNReal.ofReal (p x))) ≤ _ at hle
  rw [integrable_withDensity_iff_integrable_smul' hm hn] at hi
  rw [integral_withDensity_eq_integral_toReal_smul hm hn] at hle
  have hp' (x) : 0 ≤ p x := (Real.exp_pos _).le
  simp only [ENNReal.toReal_ofReal (hp' _),smul_eq_mul] at hi hle
  have ha : Integrable a := ((h.int.const_mul _).sub' hi).const_mul _
  have ha' : Real.exp (-D) * part T ≤ ∫ x, a x := by
    unfold a
    rw [integral_const_mul, integral_sub (h.int.const_mul _) hi, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    change part T ≤ (D+1)*part T - ∫ x, p x * Y x
    linarith only [hle]
  have hag : a ≤ g := by
    intro x
    have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (D-Y x))
      (Real.exp_pos (-D + -T x)).le
    rw [← Real.exp_add,show D-Y x+(-D + -T x) = -T x-Y x by ring,
      Real.exp_add (-D) (-T x)] at h₁
    unfold a p g
    linarith only [h₁]
  have hfg (x y) : f x * g y ≤ p ((2:ℝ)⁻¹ • (x+y)) ^ 2 := by
    unfold f g p
    rw [← Real.exp_add,pow_two,← Real.exp_add,Real.exp_le_exp]
    linarith only [hmid x y]
  have bound {F : (I → Plane) → ℝ} (hi' : Integrable F) (hf' : F ≤ f) (h₀ : ∀ x, 0 ≤ F x) :
      ∫ x, F x ≤ Real.exp (Real.log (part T) + D) := by
    have h₁ := Transport.midpoint_haar hf hg hp (fun _ => Real.exp_pos _)
      (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _) hi' ha h.int hf' hag h₀ hfg
    apply le_of_mul_le_mul_right _ (mul_pos (Real.exp_pos (-D)) h.pos)
    refine ((mul_le_mul_of_nonneg_left ha' (integral_nonneg h₀)).trans h₁).trans_eq ?_
    change part T ^ 2 = _
    rw [Real.exp_add,Real.exp_log h.pos,Real.exp_neg]
    field_simp
  have hi' : Integrable f := by
    have he := aecover_closedBall (μ := volume) (x := (0 : I → Plane)) tendsto_natCast_atTop_atTop
    have hi₁ (r : ℝ) : IntegrableOn f (Metric.closedBall 0 r) :=
      hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    refine he.integrable_of_integral_bounded_of_nonneg_ae (Real.exp (Real.log (part T) + D))
      (fun j => hi₁ j) (ae_of_all _ fun _ => (Real.exp_pos _).le) (Eventually.of_forall fun r => ?_)
    rw [← integral_indicator measurableSet_closedBall]
    exact bound ((integrable_indicator_iff measurableSet_closedBall).mpr (hi₁ r))
      (indicator_le_self' fun _ _ => (Real.exp_pos _).le)
      (indicator_nonneg fun _ _ => (Real.exp_pos _).le)
  have h₂ := ENNReal.ofReal_le_ofReal (bound hi' le_rfl (fun _ => (Real.exp_pos _).le))
  rw [ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun _ => (Real.exp_pos _).le)] at h₂
  exact h₂

end LJ.Exp.Pinned
