import LJExp.ExcessDensity

/-! # Dependence on the tolerance in the uniform defect estimate -/

open MeasureTheory Set
open scoped ENNReal
namespace LJ.Exp
open LJ LJ.Local LJ.Low

theorem defect_power {m n μ₁ μ₂ R : ℝ} (hn : 2 < n) (hm : n < m)
    (hμ : Gen.e m n < μ₁) (h12 : μ₁ ≤ μ₂) (hR : 0 < R) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ β : ℝ, b ≤ β → ∀ t : ℝ, 1 < t →
      muT m n t ∈ Icc μ₁ μ₂ → ∀ P : Measure Config, IsGibbs m n β (muT m n t) P →
      ∀ ε : ℝ, 0 < ε → ε ≤ Gen.spacing m n / 4 →
      defectDensity m n (ell m n t) R ε P ≤ ENNReal.ofReal (C / (β * ε ^ 2)) := by
  obtain ⟨u, ⟨hu, hu'⟩, -⟩ := exists_unique_t hn hm hμ
  obtain ⟨v, ⟨hv, hv'⟩, -⟩ := exists_unique_t hn hm (hμ.trans_le h12)
  obtain ⟨b, hb, hex⟩ := grand_excess_le hn hm hu hv
  obtain ⟨D, hD, hV⟩ := GB.V_ge hn hm
  obtain ⟨K, hK, h⟩ := Rescale.window_uniform hn hm hR hD hV
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hrv := rT_pos hn hm (zero_lt_one.trans hv)
  refine ⟨K * (2 * (2 + rT m n v * Real.log 2)), b, by positivity, hb, ?_⟩
  intro β hβ t ht hi P hP ε he hea
  have hp := hb.trans_le hβ
  have ht' : t ∈ Icc u v := ⟨Rescale.mu_strict hn hm hu ht (hu'.le.trans hi.1),
    Rescale.mu_strict hn hm ht hv (hi.2.trans hv'.ge)⟩
  have hm' : rT m n t ≤ rT m n v := by
    rw [rT_eq (zero_lt_one.trans ht), rT_eq (zero_lt_one.trans hv)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) ht'.2 (by positivity))
      (rT_pos hn hm one_pos).le
  have h1 := h ε he t ht
  rw [min_eq_left hea] at h1
  have h2 := window_limit hn hm ht.le hR hD (by positivity) (by positivity) h1 hp hP
  have h3 := (hex β hβ t ht' P hP).trans
    (show _ ≤ 2 * (2 + rT m n v * Real.log 2) / β by gcongr)
  have hs := gibbsStationary _ _ _ _ hn hm hp P hP
  have hρ := GB.density_ne_top hn hm (toLowGibbs hn hm hp hP) hs hp
  have hf := ne_top_of_le_ne_top hρ (defect_le_density m n (ell m n t) R ε P)
  refine (ENNReal.ofReal_toReal hf).symm.le.trans (ENNReal.ofReal_le_ofReal ?_)
  refine h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_))
  field_simp

end LJ.Exp
