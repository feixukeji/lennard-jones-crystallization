import LJExp.Comparison.Center

/-! # Normalisation of a positive weight on a bounded measurable set

The same law gives both the centred first moment used by `class_bound`
and the Bochner mean needed to apply the label theorem.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Dictionary
open LJ

variable {I : Type} [Fintype I] {D : Set (I → Plane)} {g : (I → Plane) → ℝ}

def normal (D : Set (I → Plane)) (g : (I → Plane) → ℝ) : Measure (I → Plane) :=
  (ENNReal.ofReal (∫ z in D, g z))⁻¹ •
    (volume.restrict D).withDensity (fun z => ENNReal.ofReal (g z))

structure Law (D : Set (I → Plane)) (g : (I → Plane) → ℝ) : Prop where
  measurable : MeasurableSet D
  bounded : Bornology.IsBounded D
  density : Measurable g
  positive : ∀ z, 0 < g z
  finite : IntegrableOn g D
  pos : 0 < ∫ z in D, g z

namespace Law

theorem of_bound (hd : MeasurableSet D) (hb : Bornology.IsBounded D)
    (hv : volume D ≠ 0) (hg : Measurable g) (hg' : ∀ z, 0 < g z)
    (C : ℝ) (hc : ∀ z, g z ≤ C) : Law D g := by
  have hi : IntegrableOn g D := by
    have ht : IntegrableOn (fun _ : I → Plane => C) D := integrableOn_const hb.measure_lt_top.ne
    exact ht.mono' hg.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (hg' z).le]; exact hc z)
  refine ⟨hd,hb,hg,hg',hi,(integral_pos_iff_support_of_nonneg (fun z => (hg' z).le) hi).mpr ?_⟩
  have hs : Function.support g = univ := eq_univ_of_forall fun z => (hg' z).ne'
  rw [hs,Measure.restrict_apply_univ]
  exact pos_iff_ne_zero.mpr hv

variable (h : Law D g)
include h

lemma partition : ENNReal.ofReal (∫ z in D, g z) = ∫⁻ z in D, ENNReal.ofReal (g z) :=
  ofReal_integral_eq_lintegral_ofReal h.finite (ae_of_all _ fun z => (h.positive z).le)

lemma probability : IsProbabilityMeasure (normal D g) := by
  constructor
  rw [normal,Measure.smul_apply,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,← h.partition,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h.pos).ne' ENNReal.ofReal_ne_top

lemma supported : ∀ᵐ z ∂normal D g, z ∈ D := by
  have hac : normal D g ≪ volume.restrict D :=
    Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  exact hac.ae_le (ae_restrict_mem h.measurable)

lemma moment : Integrable id (normal D g) := by
  have := h.probability
  obtain ⟨C,hC⟩ := h.bounded.exists_norm_le
  exact Integrable.of_bound measurable_id.aestronglyMeasurable C (h.supported.mono hC)

lemma mean_eq : (∫ z, z ∂normal D g) =
    (∫ z in D, g z)⁻¹ • ∫ z in D, g z • z := by
  rw [normal,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal h.pos.le,
    integral_withDensity_eq_integral_toReal_smul h.density.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.positive _).le]

lemma centered :
    let y := ∫ z, z ∂normal D g
    IntegrableOn (fun z => g z • (z-y)) D ∧ (∫ z in D, g z • (z-y)) = 0 := by
  intro y
  have hi : IntegrableOn (fun z => g z • z) D := by
    obtain ⟨C,hC⟩ := h.bounded.exists_norm_le
    refine (h.finite.norm.mul_const C).mono'
      (h.finite.aestronglyMeasurable.smul aestronglyMeasurable_id) ?_
    filter_upwards [ae_restrict_mem h.measurable] with z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _)
  simp only [smul_sub]
  refine ⟨hi.sub (h.finite.smul_const y),?_⟩
  rw [integral_sub hi (h.finite.smul_const _),integral_smul_const]
  unfold y
  rw [h.mean_eq,smul_inv_smul₀ h.pos.ne',sub_self]

end Law
end LJ.Exp.Dictionary
