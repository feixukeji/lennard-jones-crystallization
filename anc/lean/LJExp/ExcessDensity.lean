import LJExp.Rescale.Window
import LJExp.Uniform

/-!
# Static control of the defect intensity

Pass to the infinite-volume limit at fixed spacing using the expected
pair energy. The last result uses two temperatures in the pressure
expansion, with the same chemical potential at both temperatures.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace LJ.Exp
open LJ LJ.Low LJ.Local LJ.LowStatement

variable {m n β μ t ℓ R ε D L d C η : ℝ} {P : Measure Config}

private lemma mean_window (hn : 2 < n) (hm : n < m) (ht : 1 ≤ t) (hR : 0 < R)
    (hb : 0 < β) (hP : IsGibbs m n β μ P) (hL : 2 * d ≤ L) (hd : 0 < d)
    (hA : ∫⁻ S, GB.attr D n L S ∂P ≠ ⊤)
    (h : ∀ S : Config, GB.attr D n L S ≠ ⊤ →
      (defectCount m n (ell m n t) R ε (innerSq 0 L d) S).toReal ≤
        C * (rootedEnergy m n L S - muT m n t * (S.meas (Local.square 0 L)).toReal +
          (pT m n t + η) * L ^ 2 + (GB.attr D n L S).toReal / 2)) :
    (defectDensity m n (ell m n t) R ε P).toReal * (L - 2 * d) ^ 2 ≤
      C * ((energyDensity m n P - muT m n t * (density P).toReal + pT m n t + η) * L ^ 2 +
        (∫⁻ S, GB.attr D n L S ∂P).toReal / 2) := by
  have := hP.prob
  have hs := gibbsStationary m n β μ hn hm hb P hP
  have ha := Gen.spacing_pos hn hm
  have hℓ := ell_pos hn hm (show 0 < t by linarith)
  have hρ := GB.density_ne_top hn hm (toLowGibbs hn hm hb hP) hs hb
  have hL' : 0 ≤ L := by linarith
  have hN := intensity_eq hs hρ (measurableSet_square 0 L)
  rw [volume_square _ hL'] at hN
  have hNt : ∫⁻ S, S.meas (Local.square 0 L) ∂P ≠ ⊤ := by rw [hN]; finiteness
  let f := defectCount m n (ell m n t) R ε (innerSq 0 L d)
  have hf : Measurable f := measurable_defectCount ha hℓ hR (measurableSet_innerSq _ _ _)
  have hf' : ∫⁻ S, f S ∂P = defectDensity m n (ell m n t) R ε P *
      ENNReal.ofReal ((L - 2 * d) ^ 2) := by
    unfold f
    rw [defectCount_mean ha hℓ hR hs hρ (measurableSet_innerSq _ _ _),
      innerSq, volume_square _ (by linarith : 0 ≤ L - 2 * d)]
  have hft : ∫⁻ S, f S ∂P ≠ ⊤ := by
    rw [hf']
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top hρ (defect_le_density _ _ _ _ _ _))
      ENNReal.ofReal_ne_top
  have hma := GB.measurable_attr D n L
  have hmn := GB.measurable_cnt 0 L
  have hlt := ae_lt_top hma hA
  have iA := integrable_toReal_of_lintegral_ne_top hma.aemeasurable hA
  have iN := integrable_toReal_of_lintegral_ne_top hmn.aemeasurable hNt
  have iF := integrable_toReal_of_lintegral_ne_top hf.aemeasurable hft
  obtain ⟨iU, hU⟩ := rootedEnergy_mean hn hm hb hP hs hL'
  have i1 := iU.sub' (iN.const_mul (muT m n t))
  have i2 := i1.fun_add (integrable_const ((pT m n t + η) * L ^ 2))
  have h1 := integral_mono_ae iF ((i2.fun_add (iA.div_const 2)).const_mul C)
    (hlt.mono fun S hS => h S hS.ne)
  rw [integral_toReal hf.aemeasurable (ae_lt_top hf hft), hf', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), integral_const_mul, integral_add i2 (iA.div_const 2),
    integral_add i1 (integrable_const _), integral_sub iU (iN.const_mul _),
    integral_const_mul, hU, integral_toReal hmn.aemeasurable (ae_lt_top hmn hNt), hN,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), integral_const, integral_div,
    integral_toReal hma.aemeasurable hlt] at h1
  simp only [probReal_univ, one_smul] at h1
  exact h1.trans (le_of_eq (by ring))

lemma window_limit (hn : 2 < n) (hm : n < m) (ht : 1 ≤ t)
    (hR : 0 < R) (hD : 0 < D) (hd : 0 < d) (hC : 0 < C)
    (hw : ∀ η : ℝ, 0 < η → ∀ᶠ L : ℝ in atTop,
      ∀ S : Config, GB.attr D n L S ≠ ⊤ →
      (defectCount m n (ell m n t) R ε (innerSq 0 L d) S).toReal ≤
        C * (rootedEnergy m n L S - muT m n t * (S.meas (Local.square 0 L)).toReal +
          (pT m n t + η) * L ^ 2 + (GB.attr D n L S).toReal / 2)) :
    ∀ {β μ : ℝ} {P : Measure Config}, 0 < β → IsGibbs m n β μ P →
    (defectDensity m n (ell m n t) R ε P).toReal ≤
      C * (energyDensity m n P - muT m n t * (density P).toReal + pT m n t) := by
  intro β μ P hb hP
  have hs := gibbsStationary m n β μ hn hm hb P hP
  obtain ⟨K, hK, hA⟩ := GB.attr_small hn hm (toLowGibbs hn hm hb hP) hs hb hD
  let b := energyDensity m n P - muT m n t * (density P).toReal + pT m n t
  let a := (defectDensity m n (ell m n t) R ε P).toReal
  have hbound (η : ℝ) (hη : 0 < η) : a ≤ C * (b + η) := by
    have hr : Tendsto (fun L : ℝ => (L - 2 * d) / L) atTop (𝓝 1) := by
      have h : Tendsto (fun L : ℝ => 1 - (2 * d) * L⁻¹) atTop (𝓝 (1 - (2 * d) * 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul _)
      rw [mul_zero, sub_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      field_simp
    have h1 := (hr.pow 2).const_mul a
    have h2 := (((GB.attr_rate hn).const_mul (K / 2)).const_add (b + η)).const_mul C
    rw [one_pow, mul_one] at h1
    rw [mul_zero, add_zero] at h2
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [hw η hη, eventually_ge_atTop (2 * d)] with L h hL
    have hL' : 0 < L := by linarith
    have h3 := hA L hL'.le
    have h4 := mean_window hn hm ht hR hb hP hL hd
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3) h
    have := GB.wL_pos n L
    have h5 := ENNReal.toReal_le_of_le_ofReal (by positivity) h3
    have h6 : a * (L - 2 * d) ^ 2 ≤
        C * ((b + η) * L ^ 2 + K * (GB.wL n L * L ^ 2 + 4 * (L * √L)) / 2) :=
      h4.trans (mul_le_mul_of_nonneg_left (add_le_add_right (by linarith) _) hC.le)
    convert div_le_div_of_nonneg_right h6 (sq_nonneg L) using 1 <;> field_simp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := hbound (ε / C) (by positivity)
  rw [mul_add, mul_div_cancel₀ _ hC.ne'] at h
  exact h

/-- Uniform in the test spacing, with no relation between `μ` and `t`. -/
theorem defect_le_excess (hn : 2 < n) (hm : n < m) (hR : 0 < R) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ {β μ : ℝ} {P : Measure Config},
      0 < β → IsGibbs m n β μ P →
      (defectDensity m n (ell m n t) R ε P).toReal ≤
        C * (energyDensity m n P - muT m n t * (density P).toReal + pT m n t) := by
  obtain ⟨D, hD, hV⟩ := GB.V_ge hn hm
  obtain ⟨d, A, hd, hA, h₁⟩ := Static.window hn hm (t := 1) le_rfl hR hε hD hV
  obtain ⟨K, hK, h⟩ := Rescale.window_uniform hn hm hR hD hV
  let B := K * (min ε (Gen.spacing m n / 4) ^ 2)⁻¹
  have ha := Gen.spacing_pos hn hm
  have hB : 0 < B := by unfold B; positivity
  have h₂ := h ε hε
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  intro t ht β μ P hb hP
  rcases ht.eq_or_lt with rfl | h
  · have k := window_limit hn hm le_rfl hR hD hd hA h₁ hb hP
    exact k.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (nonneg_of_mul_nonneg_right (ENNReal.toReal_nonneg.trans k) hA))
  · have k := window_limit hn hm ht hR hD (by positivity) hB (h₂ t h) hb hP
    exact k.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (nonneg_of_mul_nonneg_right (ENNReal.toReal_nonneg.trans k) hB))

variable {u v : ℝ}

lemma expansion_scaled (hn : 2 < n) (hm : n < m) (hu : 1 < u) (hv : 1 < v) :
    ∃ b : ℝ, 0 < b ∧ ∀ β : ℝ, b ≤ β → ∀ t ∈ Icc u v,
      |β * pressure m n β (muT m n t) -
        (β * pT m n t - rT m n t * (Real.log β + thL m n (ell m n t)))| ≤ 1 := by
  obtain ⟨b, hb, h⟩ := Rescale.compact_expansion hn hm hu hv one_pos
  refine ⟨b, hb, fun β hβ t ht => ?_⟩
  have hb' := hb.trans_le hβ
  have h1 := mul_le_mul_of_nonneg_left (h β hβ t ht) hb'.le
  unfold Rescale.error at h1
  rw [one_mul, mul_one_div_cancel hb'.ne', ← abs_of_pos hb', ← abs_mul, abs_of_pos hb'] at h1
  convert h1 using 2
  field_simp

/-- The excess per area at `μ_t` is `O(T)` on compact spacing intervals. -/
theorem grand_excess_le (hn : 2 < n) (hm : n < m) (hu : 1 < u) (hv : 1 < v) :
    ∃ b : ℝ, 0 < b ∧ ∀ β : ℝ, b ≤ β → ∀ t ∈ Icc u v,
    ∀ P : Measure Config, IsGibbs m n β (muT m n t) P →
      energyDensity m n P - muT m n t * (density P).toReal + pT m n t ≤
        2 * (2 + rT m n t * Real.log 2) / β := by
  obtain ⟨b, hb, h⟩ := expansion_scaled hn hm hu hv
  refine ⟨2 * b, by positivity, fun β hβ t ht P hP => ?_⟩
  have hβ' : 0 < β := by linarith
  have h1 := (abs_le.mp (h β (by linarith) t ht)).1
  have h2 := (abs_le.mp (h (β / 2) (by linarith) t ht)).2
  rw [Real.log_div hβ'.ne' (by norm_num)] at h2
  have h3 := subgrad hn hm hβ' hP (half_pos hβ') (muT m n t)
  rw [le_div_iff₀ hβ']
  linarith only [h1, h2, h3]

/-- The defect intensity and Palm probability are bounded by `C / β` at
`ℓ_{t₀}` uniformly on every compact interval above `e` and over all states. -/
theorem defect_linear (hn : 2 < n) (hm : n < m) {μ₁ μ₂ : ℝ}
    (hμ : Gen.e m n < μ₁) (hμ' : μ₁ ≤ μ₂) (hR : 0 < R) (hε : 0 < ε) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ β : ℝ, b ≤ β →
    ∀ t : ℝ, 1 < t → muT m n t ∈ Icc μ₁ μ₂ → ∀ P : Measure Config,
      IsGibbs m n β (muT m n t) P →
      defectDensity m n (ell m n t) R ε P ≤ ENNReal.ofReal (C / β) ∧
      defectDensity m n (ell m n t) R ε P ≤ ENNReal.ofReal (C / β) * density P := by
  obtain ⟨u, ⟨hu, hu'⟩, -⟩ := exists_unique_t hn hm hμ
  obtain ⟨v, ⟨hv, hv'⟩, -⟩ := exists_unique_t hn hm (hμ.trans_le hμ')
  obtain ⟨B, hB, hd⟩ := density_lower hn hm hμ
  obtain ⟨b, hb, hex⟩ := grand_excess_le hn hm hu hv
  obtain ⟨A, hA, hf⟩ := defect_le_excess hn hm hR hε
  let r := rhoGround m n / 2
  have hr : 0 < r := by
    have ha := Gen.spacing_pos hn hm
    unfold r rhoGround
    positivity
  let C := A * (2 * (2 + rT m n v * Real.log 2))
  have hC : 0 < C := by
    have h1 := rT_pos hn hm (show 0 < v by linarith)
    have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    unfold C
    positivity
  refine ⟨max C (C / r), max B b, by positivity, by positivity, fun β hβ t ht hi P hP => ?_⟩
  have ht' : t ∈ Icc u v := ⟨Rescale.mu_strict hn hm hu ht (hu'.le.trans hi.1),
    Rescale.mu_strict hn hm ht hv (hi.2.trans hv'.ge)⟩
  have hβb := (le_max_right _ _).trans hβ
  have hp := hb.trans_le hβb
  have hs := gibbsStationary _ _ _ _ hn hm hp P hP
  have hρ := GB.density_ne_top hn hm (toLowGibbs hn hm hp hP) hs hp
  have h1 : defectDensity m n (ell m n t) R ε P ≤ ENNReal.ofReal (C / β) := by
    have hm' : rT m n t ≤ rT m n v := by
      rw [rT_eq (zero_lt_one.trans ht), rT_eq (zero_lt_one.trans hv)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) ht'.2 (by positivity))
        (rT_pos hn hm one_pos).le
    have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    have h3 := (hex β hβb t ht' P hP).trans
      (show _ ≤ 2 * (2 + rT m n v * Real.log 2) / β by gcongr)
    have h2 := (hf t ht.le hp hP).trans (mul_le_mul_of_nonneg_left h3 hA.le)
    rw [← mul_div_assoc] at h2
    exact (le_of_eq (ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top hρ (defect_le_density _ _ _ _ _ _))).symm).trans
        (ENNReal.ofReal_le_ofReal h2)
  refine ⟨h1.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (le_max_left _ _) hp.le)), h1.trans ?_⟩
  refine le_trans ?_ (mul_le_mul_right (hd β ((le_max_left _ _).trans hβ) _ hi.1 P hP) _)
  change _ ≤ _ * ENNReal.ofReal r
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc C / β = C / r / β * r := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) hp.le) hr.le

end LJ.Exp
