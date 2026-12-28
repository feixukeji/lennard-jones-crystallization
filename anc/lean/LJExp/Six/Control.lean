import LJExp.Six.Strain

/-! # Uniform linear-in-temperature control of the local tolerance -/

open MeasureTheory Set Filter
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local

theorem linear_control {m n μ₁ μ₂ : ℝ} (hn : 2 < n) (hm : n < m)
    (hμ : Gen.e m n < μ₁) (h12 : μ₁ ≤ μ₂) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ β : ℝ in atTop,
      ∀ t : ℝ, 1 < t → muT m n t ∈ Icc μ₁ μ₂ →
      ∀ P : Measure Config, IsGibbs m n β (muT m n t) P →
      ∀ q : ℝ, 0 ≤ q → q ≤ 1/50 →
        Control P (ell m n t) q (K/β) (shell (ell m n t) q) := by
  obtain ⟨u, ⟨hu, hu'⟩, -⟩ := exists_unique_t hn hm hμ
  obtain ⟨v, ⟨hv, hv'⟩, -⟩ := exists_unique_t hn hm (hμ.trans_le h12)
  obtain ⟨b,hb,h⟩ := grand_excess_le hn hm hu hv
  obtain ⟨c,hc,hc'⟩ := shell_excess hn hm
  have ha := Gen.spacing_pos hn hm
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hrv := rT_pos hn hm (zero_lt_one.trans hv)
  let A := 4 * (6 * Gen.spacing m n)^2
  let B := 2 * (2 + rT m n v * Real.log 2)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨A*B/c, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop b] with β hβ t ht hi P hP q hq hq'
  have := hP.prob
  have hp := hb.trans_le hβ
  have hl := ell_pos hn hm (zero_lt_one.trans ht)
  have hs := gibbsStationary _ _ _ _ hn hm hp P hP
  have ht' : t ∈ Icc u v := ⟨Rescale.mu_strict hn hm hu ht (hu'.le.trans hi.1),
    Rescale.mu_strict hn hm ht hv (hi.2.trans hv'.ge)⟩
  have hr : rT m n t ≤ rT m n v := by
    rw [rT_eq (zero_lt_one.trans ht), rT_eq (zero_lt_one.trans hv)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) ht'.2 (by positivity))
      (rT_pos hn hm one_pos).le
  refine ⟨shell_nn _ _, shell_le hq _, fun _ _ => shell_clean hl,
    fun _ => shell_int hq _ _ _, fun z => ?_⟩
  rw [shell_mean hs]
  apply le_of_mul_le_mul_left _ hc
  refine (hc' t ht hp hP q hq hq').trans ?_
  have h1 := (h β hβ t ht' P hP).trans
    (show _ ≤ B/β by unfold B; gcongr)
  refine (mul_le_mul_of_nonneg_left h1 hA.le).trans (le_of_eq ?_)
  field_simp

end LJ.Exp.Six
