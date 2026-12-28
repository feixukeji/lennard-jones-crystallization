import LJExp.Vibration.Main

/-!
# Centring a class of labelled configurations

The exponential inequality at zero removes any linear tilt at the
barycentre. The comparison integral need only be measurable. This
argument keeps the factor `β⁻¹` for each free site and does not use a
differential entropy or a minimum over tilts.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Comparison
open LJ

variable {I : Type} [Fintype I] {β U : ℝ}

private lemma positive_part {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hi : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have hp : Integrable (fun x => max (f x) 0) μ := hi.pos_part
  refine (ENNReal.ofReal_le_ofReal (integral_mono hi hp (fun x => le_max_left _ _))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun x => le_max_right _ _)]
  simp

lemma centered_on {A D : Set (I → Plane)} {y : I → Plane} {g J : (I → Plane) → ℝ}
    (hb : 0 < β) (hA : MeasurableSet A) (hg : IntegrableOn g A)
    (hg₀ : ∀ x ∈ A, 0 ≤ g x) (hJ : Measurable J)
    (hD : MeasurableSet D) (hd : ∀ x ∈ A, √β • (x-y) ∈ D)
    (hi : IntegrableOn (fun x => g x • (x-y)) A)
    (hz : ∫ x in A, g x • (x-y) = 0)
    (B : (I → Plane) →L[ℝ] ℝ)
    (h : ∀ x ∈ A, g x ≤ Real.exp (U + B (x-y) - J (√β • (x-y)))) :
    ∫⁻ x in A, ENNReal.ofReal (g x) ≤
      ENNReal.ofReal (Real.exp (U - Fintype.card I * Real.log β)) *
        ∫⁻ v in D, ENNReal.ofReal (Real.exp (-J v)) := by
  let f := fun x => g x - B (g x • (x-y))
  have hB := B.integrable_comp hi
  have he : ∫ x in A, f x = ∫ x in A, g x := by
    unfold f
    rw [integral_sub hg hB, B.integral_comp_comm hi, hz, map_zero, sub_zero]
  let W := D.indicator fun v => ENNReal.ofReal (Real.exp (-J v))
  have hW : Measurable W := (Real.measurable_exp.comp hJ.neg).ennreal_ofReal.indicator hD
  have hcmp (x) (hx : x ∈ A) :
      ENNReal.ofReal (f x) ≤ ENNReal.ofReal (Real.exp U) * W (√β • (x-y)) := by
    unfold W f
    rw [indicator_of_mem (hd x hx), map_smul, smul_eq_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-B (x-y))) (hg₀ x hx)
    have h₂ := mul_le_mul_of_nonneg_left (h x hx) (Real.exp_pos (-B (x-y))).le
    rw [← Real.exp_add, show -B (x-y) + (U + B (x-y) - J (√β • (x-y))) =
      U + -J (√β • (x-y)) by ring] at h₂
    linarith only [h₁, h₂]
  have hp : ∀ᵐ x ∂volume.restrict A, 0 ≤ g x :=
    (ae_restrict_iff' hA).mpr (ae_of_all _ hg₀)
  rw [← ofReal_integral_eq_lintegral_ofReal hg hp, ← he]
  refine ((positive_part (show IntegrableOn f A from hg.sub hB)).trans
    (setLIntegral_mono' hA hcmp)).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_sub_right_eq_self (fun x => W (√β • x)) y, Low.lint_smul volume hW (Real.sqrt_pos.mpr hb),
    Low.finrank_conf, pow_mul, Real.sq_sqrt hb.le, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_sub,
    Real.exp_nat_mul, Real.exp_log hb, div_eq_mul_inv, ← lintegral_indicator hD]

lemma centered_integral {A : Set (I → Plane)} {y : I → Plane} {g J : (I → Plane) → ℝ}
    (hb : 0 < β) (hA : MeasurableSet A) (hg : IntegrableOn g A)
    (hg₀ : ∀ x ∈ A, 0 ≤ g x) (hJ : Measurable J)
    (hi : IntegrableOn (fun x => g x • (x-y)) A)
    (hz : ∫ x in A, g x • (x-y) = 0)
    (B : (I → Plane) →L[ℝ] ℝ)
    (h : ∀ x ∈ A, g x ≤ Real.exp (U + B (x-y) - J (√β • (x-y)))) :
    ∫⁻ x in A, ENNReal.ofReal (g x) ≤
      ENNReal.ofReal (Real.exp (U - Fintype.card I * Real.log β)) *
        ∫⁻ v, ENNReal.ofReal (Real.exp (-J v)) := by
  simpa only [Measure.restrict_univ] using centered_on hb hA hg hg₀ hJ MeasurableSet.univ
    (fun _ _ => mem_univ _) hi hz B h

variable {N : ℕ} {m n κ : ℝ} {χ : ℝ → ℝ}

def linearTerm (m n : ℝ) (Y : Fin N → Plane) : (Fin N → Plane) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, ∑ j ∈ Finset.Ioi i, Low.LV m n (Y i - Y j) (v i - v j)
  map_add' u v := by
    simp only [← Finset.sum_add_distrib, Pi.add_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Low.LV, Low.pL, inner_sub_right, inner_add_right]; ring
  map_smul' a v := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum, Pi.smul_apply, ← smul_sub, Low.LV_smul]

def vibrationEnergy (m n : ℝ) (χ : ℝ → ℝ) (κ β : ℝ) (Y v : Fin N → Plane) :=
  ∑ i, ∑ j ∈ Finset.Ioi i, Wz m n χ κ β (Y i - Y j) (v i - v j)

theorem exact_change (hχ : IsCutoff χ) (hk : 0 < κ) (hb : 0 < β)
    {Y v : Fin N → Plane} (hi : Function.Injective Y)
    (hrel : ∀ i j, ‖v i - v j‖ ≤ κ * ‖Y i - Y j‖) (m n : ℝ) :
    vibrationEnergy m n χ κ β Y (√β • v) =
      β * (Gen.energy m n (Y + v) - Gen.energy m n Y - linearTerm m n Y v) := by
  have hp := Real.sqrt_pos.mpr hb
  unfold vibrationEnergy linearTerm Gen.energy
  simp only [LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Pi.smul_apply, Pi.add_apply, ← smul_sub, dist_eq_norm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hne := sub_ne_zero.mpr (hi.ne (Finset.mem_Ioi.mp hj).ne)
  have h₀ : 0 < ‖Y i - Y j‖ := norm_pos_iff.mpr hne
  have hc : ‖√β • (v i - v j)‖ / (κ * √β * ‖Y i - Y j‖) ≤ 1 := by
    rw [div_le_one (by positivity), norm_smul, Real.norm_of_nonneg hp.le]
    exact (mul_le_mul_of_nonneg_left (hrel i j) hp.le).trans_eq (by ring)
  rw [Wz, hχ.one _ (by positivity) hc, Vibration.deriv_V m n hne, Low.LV_smul,
    inv_smul_smul₀ hp.ne', show Y i + v i - (Y j + v j) = Y i - Y j + (v i - v j) by abel,
    ← mul_assoc √β, Real.mul_self_sqrt hb.le]
  ring

lemma vibration_measurable (m n κ β : ℝ) (hχ : IsCutoff χ) (Y : Fin N → Plane)
    (T : (I → Plane) →L[ℝ] (Fin N → Plane)) :
    Measurable (fun v => vibrationEnergy m n χ κ β Y (T v)) := by
  have h (i j : Fin N) : Measurable fun v =>
      Wz m n χ κ β (Y i - Y j) (T v i - T v j) := by
    have he : Measurable fun v => (Y i - Y j, T v i - T v j) :=
      measurable_const.prodMk (((measurable_pi_apply i).comp T.continuous.measurable).sub
        ((measurable_pi_apply j).comp T.continuous.measurable))
    simpa only [Function.comp_def, Function.uncurry] using
      (Vibration.measurable_Wz m n κ β hχ).comp he
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => h i j

theorem class_bound_on {A D : Set (I → Plane)} {y : I → Plane} {g : (I → Plane) → ℝ}
    {Y : Fin N → Plane} (T : (I → Plane) →L[ℝ] (Fin N → Plane))
    (hχ : IsCutoff χ) (hk : 0 < κ) (hb : 0 < β)
    (hA : MeasurableSet A) (hg : IntegrableOn g A) (hg₀ : ∀ x ∈ A, 0 ≤ g x)
    (hD : MeasurableSet D) (hd : ∀ x ∈ A, √β • (x-y) ∈ D)
    (hi : IntegrableOn (fun x => g x • (x-y)) A) (hz : ∫ x in A, g x • (x-y) = 0)
    (hinj : Function.Injective Y)
    (hrel : ∀ x ∈ A, ∀ i j, ‖T (x-y) i - T (x-y) j‖ ≤ κ * ‖Y i - Y j‖)
    (hw : ∀ x ∈ A, g x ≤ Real.exp (U - β * Gen.energy m n (Y + T (x-y))))
    (B : (I → Plane) →L[ℝ] ℝ) :
    ∫⁻ x in A, ENNReal.ofReal (g x) ≤
      ENNReal.ofReal (Real.exp (U - β * Gen.energy m n Y - Fintype.card I * Real.log β)) *
      ∫⁻ v in D, ENNReal.ofReal (Real.exp (-(vibrationEnergy m n χ κ β Y (T v) + B v))) := by
  let C := (linearTerm m n Y).toContinuousLinearMap.comp T
  have hJ := (vibration_measurable m n κ β hχ Y T).add B.continuous.measurable
  refine centered_on hb hA hg hg₀ hJ hD hd hi hz (√β • B - β • C) fun x hx =>
    (hw x hx).trans (Real.exp_le_exp.mpr (le_of_eq ?_))
  simp only [map_smul, exact_change hχ hk hb hinj (hrel x hx), _root_.sub_apply,
    _root_.smul_apply, smul_eq_mul]
  change _ = _ + (√β * B (x-y) - β * linearTerm m n Y (T (x-y))) - _
  ring

theorem class_bound {A : Set (I → Plane)} {y : I → Plane} {g : (I → Plane) → ℝ}
    {Y : Fin N → Plane} (T : (I → Plane) →L[ℝ] (Fin N → Plane))
    (hχ : IsCutoff χ) (hk : 0 < κ) (hb : 0 < β)
    (hA : MeasurableSet A) (hg : IntegrableOn g A) (hg₀ : ∀ x ∈ A, 0 ≤ g x)
    (hi : IntegrableOn (fun x => g x • (x-y)) A) (hz : ∫ x in A, g x • (x-y) = 0)
    (hinj : Function.Injective Y)
    (hrel : ∀ x ∈ A, ∀ i j, ‖T (x-y) i - T (x-y) j‖ ≤ κ * ‖Y i - Y j‖)
    (hw : ∀ x ∈ A, g x ≤ Real.exp (U - β * Gen.energy m n (Y + T (x-y))))
    (B : (I → Plane) →L[ℝ] ℝ) :
    ∫⁻ x in A, ENNReal.ofReal (g x) ≤
      ENNReal.ofReal (Real.exp (U - β * Gen.energy m n Y - Fintype.card I * Real.log β)) *
      ∫⁻ v, ENNReal.ofReal (Real.exp (-(vibrationEnergy m n χ κ β Y (T v) + B v))) := by
  simpa only [Measure.restrict_univ] using class_bound_on T hχ hk hb hA hg hg₀
    MeasurableSet.univ (fun _ _ => mem_univ _) hi hz hinj hrel hw B

end LJ.Exp.Comparison
