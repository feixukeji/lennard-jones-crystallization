import LJExp.Six.Polynomial

/-! # Corollary 1.9 and unconditional polynomial scales

* `Six.bad_tail`: apply `defect_power` to the probability of a failed probe.
* `Six.linear_control`: charge the maximum squared error at separated probes
  to distinct bonds and apply `grand_excess_le` for an `O(1/β)` estimate.
* `Six.corr_bound`: develop local strips of two rows of probes. Their
  signed edge areas agree on overlaps, and cancel in stationary averages.
* `sixfold_polynomial` is unconditional. For the exponential scales of
  `SixFold`, use `DefectUpper` at one fixed tolerance in `Six.bad_exp`.
-/

open MeasureTheory Set Filter Topology
namespace LJ.Exp
open LJ LJ.Local Six

/-- Under the exponential defect bound the local term in Corollary 1.9 can
also be taken linear in the temperature. -/
theorem sixfold_linear_of_defectUpper (hd : DefectUpper) {m n μ₁ μ₂ q : ℝ}
    (hn : 2 < n) (hm : n < m) (hμ : Gen.e m n < μ₁) (h12 : μ₁ ≤ μ₂)
    (hq : 0 < q) (hq' : q ≤ 1/100000) :
    ∃ c C b : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ b ∧ ∀ β : ℝ, b ≤ β →
      ∀ t : ℝ, 1 < t → muT m n t ∈ Icc μ₁ μ₂ →
      ∀ P : Measure Config, IsGibbs m n β (muT m n t) P → ∀ y : Plane,
        corrLoss P (ell m n t) q y ≤ C * (1/β + (1+‖y‖)^2 * Real.exp (-c*β)) := by
  have hq1 : q ≤ 1/100 := by linarith
  obtain ⟨c, A, b, hc, hA, _, hbad⟩ := bad_exp hd hn hm hμ h12 hq hq1
  obtain ⟨K, hK, hctl⟩ := linear_control hn hm hμ h12
  let C := 112000000000 * K + 49152019200 * A
  obtain ⟨b', h⟩ := eventually_atTop.mp (hctl.and (eventually_ge_atTop b))
  refine ⟨c, C, max b' 1, hc, by unfold C; positivity, le_max_right _ _,
    fun β hβ t ht ht' P hP y => ?_⟩
  have hl := ell_pos hn hm (show 0 < t by linarith)
  obtain ⟨h1,h2⟩ := h β ((le_max_left _ _).trans hβ)
  have hb := (le_max_right _ _).trans hβ
  have hb0 : 0 < β := by linarith
  have hs := gibbsStationary _ _ _ _ hn hm hb0 P hP
  have hv (z) : P.real (bad (ell m n t) q z) ≤ A * Real.exp (-c*β) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hbad β h2 t ht ht' P hP z)
  have h4 := corr_bound hs hl hq' hv (h1 t ht ht' P hP q hq.le (by linarith)) y
  have h5 : 0 ≤ 49152019200 * A * (1 / β) := by positivity
  have h6 : 0 ≤ 112000000000 * K * ((1+‖y‖)^2 * Real.exp (-c*β)) := by positivity
  unfold C
  rw [show K / β = K * (1 / β) by ring] at h4
  linarith only [h4,h5,h6]

/-- Corollary 1.9, conditional only on the defect upper bound of Theorem 1.8. -/
theorem sixfold_of_defectUpper (hd : DefectUpper) : SixFold := by
  intro m n hn hm μ₁ μ₂ hμ h12
  refine ⟨1/100000, by norm_num, fun q hq hq' => ?_⟩
  obtain ⟨c,C,b,hc,hC,hb,h⟩ := sixfold_linear_of_defectUpper hd hn hm hμ h12 hq hq'
  refine ⟨c,C,b,hc,hC,zero_lt_one.trans_le hb,fun β hβ t ht ht' P hP y => ?_⟩
  have := hP.prob
  refine ⟨product_integrable _ _ _ _ _, ?_⟩
  change 1 - C * _ ≤ (∫ S, product (ell m n t) q (ell m n t • y) 0 S ∂P).re
  have he := h β hβ t ht ht' P hP y
  unfold corrLoss at he
  have hb0 := zero_lt_one.trans_le (hb.trans hβ)
  have hu : 1/β ≤ √(1/β) := by
    have hu' := (div_le_one hb0).mpr (hb.trans hβ)
    have hp : 0 ≤ 1/β := by positivity
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt hp]; nlinarith) (by positivity)
  linarith [mul_le_mul_of_nonneg_left hu hC.le]

lemma Six.correlation_dist {P : Measure Config} [IsProbabilityMeasure P] {ℓ q E : ℝ} {y : Plane}
    (hr : 1 - E ≤ (∫ S, product ℓ q (ℓ • y) 0 S ∂P).re) :
    ‖(∫ S, product ℓ q (ℓ • y) 0 S ∂P) - 1‖^2 ≤ 2*E := by
  let w := ∫ S, product ℓ q (ℓ • y) 0 S ∂P
  have hw : ‖w‖ ≤ 1 := by
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (μ := P) (f := product ℓ q (ℓ • y) 0) (Eventually.of_forall (product_norm _ _ _ _))
  change 1 - E ≤ w.re at hr
  change ‖w-1‖^2 ≤ _
  rw [norm_sq_diff, norm_one, map_one, mul_one]
  linarith [pow_le_pow_left₀ (norm_nonneg _) hw 2]

/-- Uniform convergence for `|y| ≤ β^α` and even for tolerances decreasing
as far as `β^(-α)`, for any fixed `0 < α < 1/2`. -/
theorem sixfold_polynomial_uniform {m n μ₁ μ₂ α : ℝ} (hn : 2 < n) (hm : n < m)
    (hμ : Gen.e m n < μ₁) (h12 : μ₁ ≤ μ₂) (hα : 0 < α) (hα' : α < 1/2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop,
      ∀ t : ℝ, 1 < t → muT m n t ∈ Icc μ₁ μ₂ →
      ∀ P : Measure Config, IsGibbs m n β (muT m n t) P →
      ∀ q ∈ Icc (β^(-α)) (1/100000), ∀ y : Plane, ‖y‖ ≤ β^α →
        ‖(∫ S, product (ell m n t) q (ell m n t • y) 0 S ∂P) - 1‖ < ε := by
  intro ε hε
  obtain ⟨C,b,hC,hb,h⟩ := sixfold_polynomial hn hm hμ h12
  have hlim := (tendsto_rpow_neg_atTop (show 0 < 1 - α*2 by linarith)).const_mul (10*C)
  rw [mul_zero] at hlim
  filter_upwards [eventually_ge_atTop b, hlim.eventually (gt_mem_nhds (sq_pos_of_pos hε))]
    with β hβ hsmall t ht ht' P hP q hq y hy
  have := hP.prob
  have hβ1 := hb.trans hβ
  have hβ0 := zero_lt_one.trans_le hβ1
  have hq0 := (Real.rpow_pos_of_pos hβ0 _).trans_le hq.1
  have h1 := correlation_dist (h β hβ t ht ht' P hP q hq0 hq.2 y).2
  have h2 := Real.one_le_rpow hβ1 hα.le
  have h3 : q⁻¹ ≤ β^α := by
    have he := hq.1
    rw [Real.rpow_neg hβ0.le] at he
    exact (inv_le_inv₀ hq0 (by positivity)).mpr he |>.trans_eq (inv_inv _)
  have h4 : (1+‖y‖)^2 + (q^2)⁻¹ ≤ 5 * (β^α)^2 := by
    rw [← inv_pow]
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖y‖)
      (by linarith : 1+‖y‖ ≤ 2 * β^α) 2, pow_le_pow_left₀ (by positivity) h3 2]
  have h5 : β^(-(1-α*2)) = (β^α)^2 / β := by
    rw [neg_sub, Real.rpow_sub_one hβ0.ne', ← Real.rpow_mul_natCast hβ0.le]
    norm_num
  rw [h5] at hsmall
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  apply h1.trans_lt
  apply lt_of_le_of_lt _ hsmall
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hβ0]
  linarith [mul_le_mul_of_nonneg_left h4 hC.le]

/-- The last sentence of Corollary 1.9: uniform convergence of the complex
correlations on exponentially growing discs, including uniformity in the
chemical potential and the choice of Gibbs state. -/
theorem SixFold.uniform (h : SixFold) (m n : ℝ) (hn : 2 < n) (hm : n < m)
    (μ₁ μ₂ : ℝ) (hμ : Gen.e m n < μ₁) (h12 : μ₁ ≤ μ₂) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ → ∃ d : ℝ, 0 < d ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop,
      ∀ t : ℝ, 1 < t → muT m n t ∈ Icc μ₁ μ₂ →
      ∀ P : Measure Config, IsGibbs m n β (muT m n t) P →
      ∀ y : Plane, ‖y‖ ≤ Real.exp (d*β) →
        ‖(∫ S, product (ell m n t) q (ell m n t • y) 0 S ∂P) - 1‖ < ε := by
  obtain ⟨q₀, h0, hq⟩ := h m n hn hm μ₁ μ₂ hμ h12
  refine ⟨q₀, h0, fun q hq0 hq1 => ?_⟩
  obtain ⟨c,C,b,hc,hC,hb,he⟩ := hq q hq0 hq1
  refine ⟨c/4, by positivity, fun ε hε => ?_⟩
  have h1 : Tendsto (fun β : ℝ => √(1/β)) atTop (𝓝 0) := by
    simpa only [one_div, Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have h2 : Tendsto (fun β : ℝ => Real.exp (-(c/2 * β))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
  have h3 := (h1.add (h2.const_mul 4)).const_mul (2*C)
  rw [mul_zero, add_zero, mul_zero] at h3
  filter_upwards [eventually_ge_atTop b, h3.eventually (gt_mem_nhds (sq_pos_of_pos hε))]
    with β hβ hsmall t ht ht' P hP y hy
  have := hP.prob
  have hr := correlation_dist (ℓ := ell m n t) (q := q) (y := y) (P := P)
    (he β hβ t ht ht' P hP y).2
  have hβ0 := hb.trans_le hβ
  have h4 : (1+‖y‖)^2 * Real.exp (-c*β) ≤ 4 * Real.exp (-(c/2*β)) := by
    have h5 : 1 ≤ Real.exp (c/4*β) := Real.one_le_exp_iff.mpr (by positivity)
    apply (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖y‖)
        (by linarith : 1+‖y‖ ≤ 2 * Real.exp (c/4*β)) 2) (Real.exp_pos (-c*β)).le).trans
    rw [mul_pow, pow_two (Real.exp _), mul_assoc, ← Real.exp_add, ← Real.exp_add,
      show c/4*β + c/4*β + -c*β = -(c/2*β) by ring]
    norm_num
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  linarith [mul_le_mul_of_nonneg_left h4 hC.le]

end LJ.Exp
