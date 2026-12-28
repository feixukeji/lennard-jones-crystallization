import LJExp.Vibration.Integral

/-! # Measurability of the cutoff energy, including the zero bond -/

open MeasureTheory

namespace LJ.Exp.Vibration
open LJ LJ.Low

variable {χ : ℝ → ℝ} {κ β ℓ : ℝ}

lemma Wz_zero (m n κ β : ℝ) (hχ : IsCutoff χ) (d : Plane) :
    Wz m n χ κ β 0 d = β * (Gen.V m n ‖(√β)⁻¹ • d‖ - Gen.V m n 0) := by
  let g := fun s : ℝ => Gen.V m n ‖(0 : Plane) + s • d‖
  have e : (fun s => g (-s)) = g := by ext; simp [g]
  have he := deriv_comp_neg g 0
  rw [e, neg_zero] at he
  have hz : deriv g 0 = 0 := by linarith
  unfold g at hz
  rw [Wz, hz, norm_zero, mul_zero, div_zero, hχ.one _ le_rfl zero_le_one, zero_add]
  ring

/-- Joint measurability, with no restriction on the displacement or on the mass scale. -/
theorem measurable_Wz (m n κ β : ℝ) (hχ : IsCutoff χ) :
    Measurable (Function.uncurry (Wz m n χ κ β)) := by
  classical
  let l := fun p : Plane × Plane => bf (HV m n p.1) p.2 p.2 / 2
  have hl : Measurable l := by
    unfold l
    simp only [bf_HV, bf_pH, inner_two]
    fun_prop
  have hv : Measurable fun p : Plane × Plane => LV m n p.1 p.2 := by
    simp only [LV, pL, inner_two]
    fun_prop
  have hV : Measurable (Gen.V m n) := by unfold Gen.V; fun_prop
  have hc := hχ.smooth.continuous.measurable
  have e : Function.uncurry (Wz m n χ κ β) = fun p : Plane × Plane =>
      if p.1 = 0 then β * (Gen.V m n ‖(√β)⁻¹ • p.2‖ - Gen.V m n 0)
      else l p + χ (‖p.2‖ / (κ * √β * ‖p.1‖)) *
        (β * (Gen.V m n ‖p.1 + (√β)⁻¹ • p.2‖ - Gen.V m n ‖p.1‖) -
          √β * LV m n p.1 p.2 - l p) := by
    funext p
    change Wz _ _ _ _ _ _ _ = _
    split_ifs with hp
    · rw [hp, Wz_zero m n κ β hχ]
    · rw [Wz, Lz_eq _ _ hp, deriv_V _ _ hp]
  rw [e]
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (by fun_prop) (by fun_prop)

theorem measurable_Kper (m n κ β ℓ : ℝ) (hχ : IsCutoff χ) (M : ℕ) [NeZero M] :
    Measurable (Kper m n χ κ β ℓ M) := by
  have hw (v : NZ) (i : Tor M) : Measurable fun u : Tor M → Plane =>
      Wz m n χ κ β (triPoint ℓ v.1) (diff u v.1 i) := by
    have h : Measurable fun u : Tor M → Plane => (triPoint ℓ v.1, diff u v.1 i) :=
      measurable_const.prodMk ((measurable_pi_apply (i + offset M v.1)).sub (measurable_pi_apply i))
    simpa only [Function.comp_def, Function.uncurry] using (measurable_Wz m n κ β hχ).comp h
  have hs := (Finset.measurable_fun_sum (cut M) fun v _ =>
    Finset.measurable_fun_sum Finset.univ fun i _ => hw v i).const_mul (1 / 2 : ℝ)
  rw [funext (Kper_eq m n χ κ β ℓ M)]
  exact hs

lemma continuous_Wz (m n : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1 / 8)
    (hb : 0 < β) {z : Plane} (hz : z ≠ 0) : Continuous (Wz m n χ κ β z) :=
  continuous_iff_continuousAt.mpr fun _ => cont_Wz m n hχ hk hk' hb continuousAt_const continuousAt_id hz

lemma continuous_Kper (m n : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1 / 8)
    (hb : 0 < β) (hl : 0 < ℓ) (M : ℕ) [NeZero M] : Continuous (Kper m n χ κ β ℓ M) :=
  continuous_iff_continuousAt.mpr fun _ => cont_Kper m n hχ hk hk' hb continuousAt_const continuousAt_id hl

end LJ.Exp.Vibration
