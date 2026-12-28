import LJExp.Pinned.Tilt
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Removing the tilt in the entropy comparison

Minimise along the segment joining an approximate minimiser to zero.
The derivative towards zero gives exactly the sign needed when testing
against the untilted torus law.
-/

open MeasureTheory Filter Set Topology
noncomputable section
namespace LJ.Exp.Pinned
open LJ

variable {I : Type} [Fintype I] {K : (I → Plane) → ℝ} {b : ℝ}

private lemma ray_deriv (hK : Continuous K) (hb : 0 < b)
    (h : ∀ x, b * (∑ i, ‖x i‖ ^ 2) ≤ K x) (B : (I → Plane) →L[ℝ] ℝ) (s : ℝ) :
    Integrable (fun x => tilt K ((1-s) • B) x * B x) ∧
    HasDerivAt (fun t : ℝ => ∫ x, tilt K ((1-t) • B) x)
      (∫ x, tilt K ((1-s) • B) x * B x) s := by
  let f := fun t : ℝ => tilt K ((1-t) • B)
  let g := fun t : ℝ => fun x => f t x * B x
  have hi (t : ℝ) : Integrable (f t) := tilt_int hK hb h _
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (Ioo_mem_nhds (by linarith : s-1 < s) (by linarith : s < s+1))
    (Eventually.of_forall fun t => (hi t).aestronglyMeasurable) (hi s)
    (((tilt_cont hK _).mul B.continuous).aestronglyMeasurable)
    (ae_of_all _ fun x t ht => ?_) ((hi (s+2)).fun_add (hi (s-2)))
    (ae_of_all _ fun x t _ => ?_)
  · change ‖f t x * B x‖ ≤ f (s+2) x + f (s-2) x
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ f t x from (Real.exp_pos _).le), Real.norm_eq_abs]
    have h₁ : |B x| ≤ Real.exp |B x| := by linarith [Real.add_one_le_exp |B x|]
    refine (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ f t x from (Real.exp_pos _).le)).trans ?_
    simp only [f,tilt,smul_apply,smul_eq_mul]
    rw [← Real.exp_add]
    rcases le_total 0 (B x) with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by nlinarith [ht.2])) (Real.exp_pos _).le
    · rw [abs_of_nonpos hx]
      exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith [ht.1]))
  · simp only [g,f,tilt,smul_apply,smul_eq_mul]
    have he := ((((hasDerivAt_id' t).const_sub 1).mul_const (B x)).const_add (K x)).neg.exp
    simpa using he

lemma ray_min (hK : Continuous K) (hb : 0 < b)
    (h : ∀ x, b * (∑ i, ‖x i‖ ^ 2) ≤ K x) :
    ∃ B : (I → Plane) →L[ℝ] ℝ,
      (∀ D : (I → Plane) →L[ℝ] ℝ, (∫ x, tilt K B x) ≤ 2 * ∫ x, tilt K D x) ∧
      Integrable (fun x => tilt K B x * B x) ∧ 0 ≤ ∫ x, tilt K B x * B x := by
  obtain ⟨D,hD⟩ := near_min hK hb h
  let Z := fun t : ℝ => ∫ x, tilt K ((1-t) • D) x
  have hc : Continuous Z := continuous_iff_continuousAt.mpr fun t =>
    (ray_deriv hK hb h D t).2.continuousAt
  obtain ⟨s,hs,hs'⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hc.continuousOn
  let B := (1-s) • D
  have h₁ : (∫ x, tilt K B x) ≤ ∫ x, tilt K D x := by
    have he : Z s ≤ Z 0 := hs' (left_mem_Icc.mpr (by norm_num))
    simpa [Z,B] using he
  obtain ⟨hi,hd⟩ := ray_deriv hK hb h B 0
  rw [sub_zero, one_smul] at hi hd
  refine ⟨B,fun E => h₁.trans (hD E),hi,?_⟩
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
    (nhdsGT_le_nhdsNE (a := (0:ℝ)))
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht ht'
  have ht₀ : 0 < t := ht
  have ht₁ : t < 1 := ht'
  rw [zero_add, sub_zero, one_smul, smul_eq_mul]
  refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
  have e : (1-t) • B = (1-(s+t*(1-s))) • D := by
    unfold B; rw [smul_smul]; congr 1; ring
  rw [e]
  exact hs' (show s+t*(1-s) ∈ Icc (0:ℝ) 1 by
    constructor <;> nlinarith [hs.1,hs.2])

end LJ.Exp.Pinned
