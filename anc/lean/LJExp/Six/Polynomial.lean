import LJExp.Six.Rate
import LJExp.Six.Control
import LJExp.Six.LocalRate

/-! # Polynomial-scale orientational correlations

Use the fixed tolerance `1/100000` along the strip. Reading the actual
mark at a smaller tolerance changes only the two endpoints, so there is
no product of the squared distance and the inverse squared tolerance.
-/

open MeasureTheory Set Filter
noncomputable section
namespace LJ.Exp
open LJ LJ.Local
namespace Six

variable {P : Measure Config} {ℓ q q' B K β V : ℝ}

lemma same_mark (h : q ≤ q') {z : Plane} {S : Config} (hc : Clean ℓ q S z) :
    markAt ℓ q S.1 z = markAt ℓ q' S.1 z := by
  obtain ⟨x,hx,he,_⟩ := hc
  obtain ⟨ν,hi,hr,hl,hs,ho⟩ := he.2
  have he' : Exp.HexAt ℓ q' S.1 x :=
    ⟨he.1, ν, hi, hr, fun i => (hl i).trans h, fun i => (hs i).trans h, ho⟩
  rw [mark_eq hx, mark_eq hx, psi_eq he hi hr, psi_eq he' hi hr]

lemma endpoints [IsProbabilityMeasure P] (h : q ≤ q') (hv : ∀ z, P.real (bad ℓ q z) ≤ V)
    (y : Plane) : corrLoss P ℓ q y ≤ corrLoss P ℓ q' y + 4*V := by
  let z := ℓ • y
  let f := product ℓ q z 0
  let g := product ℓ q' z 0
  let D := bad ℓ q z ∪ bad ℓ q 0
  have hm : MeasurableSet D := (bad_meas _ _ _).union (bad_meas _ _ _)
  have hd : P.real D ≤ 2*V := by
    exact (measureReal_union_le _ _).trans (by linarith [hv z, hv 0])
  have hf : Integrable f P := product_integrable _ _ _ _ _
  have hg : Integrable g P := product_integrable _ _ _ _ _
  have hi : Integrable (D.indicator (1 : Config → ℝ)) P := (integrable_const _).indicator hm
  have h1 : (∫ S, RCLike.re (g S) ∂P) ≤
      ∫ S, RCLike.re (f S) + 2 * D.indicator 1 S ∂P := by
    refine integral_mono hg.re (hf.re.fun_add (hi.const_mul _)) fun S => ?_
    change (g S).re ≤ (f S).re + 2 * D.indicator 1 S
    by_cases he : S ∈ D
    · rw [indicator_of_mem he, Pi.one_apply]
      have h2 : |(g S).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (product_norm _ _ _ _ _)
      have h3 : |(f S).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (product_norm _ _ _ _ _)
      linarith [(abs_le.mp h2).2, (abs_le.mp h3).1]
    · have hz : Clean ℓ q S z := by_contra fun h' => he (Or.inl h')
      have h0 : Clean ℓ q S 0 := by_contra fun h' => he (Or.inr h')
      rw [indicator_of_notMem he, mul_zero, add_zero]
      unfold f g product
      rw [same_mark h hz, same_mark h h0]
  rw [integral_add hf.re (hi.const_mul _), integral_const_mul, integral_indicator_one hm,
    integral_re hf, integral_re hg] at h1
  change (∫ S, g S ∂P).re ≤ (∫ S, f S ∂P).re + 2 * P.real D at h1
  change 1 - (∫ S, f S ∂P).re ≤ 1 - (∫ S, g S ∂P).re + 4*V
  linarith

lemma polynomial_bound (hs : Stationary P) (hl : 0 < ℓ) (hb : 0 < β) (hB : 0 < B)
    (hK : 0 < K) {e : Plane → Config → ℝ} (he : Control P ℓ (1/100000) (K/β) e)
    (hq : 0 < q) (hq' : q ≤ 1/100000)
    (htail : ∀ r : ℝ, 0 < r → r ≤ 1/100 → ∀ z, P.real (bad ℓ r z) * r^2 ≤ B / β)
    (y : Plane) :
    corrLoss P ℓ q y ≤ (112000000000 * K + 491520192000000000000 * B + 4*B) *
      (((1+‖y‖)^2 + (q^2)⁻¹) / β) := by
  have := hs.prob
  have hv (z) : P.real (bad ℓ (1/100000) z) ≤ 10000000000 * (B/β) := by
    linarith [htail (1/100000) (by norm_num) (by norm_num) z]
  have hqv (z) : P.real (bad ℓ q z) ≤ B/β * (q^2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact htail q hq (by linarith) z
  have h1 := (endpoints hq' hqv y).trans
    (add_le_add_left (corr_bound hs hl le_rfl hv he y) _)
  let R := (1+‖y‖)^2 + (q^2)⁻¹
  have h4 : 0 ≤ (q^2)⁻¹ := by positivity
  have h5 : 1 ≤ R := by unfold R; nlinarith [norm_nonneg y]
  have h6 : (1+‖y‖)^2 ≤ R := by unfold R; linarith
  have h7 : (q^2)⁻¹ ≤ R := by unfold R; linarith [sq_nonneg (1+‖y‖)]
  refine h1.trans ?_
  rw [add_mul, add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · calc
      _ = 112000000000 * K * (1 / β) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h5 hb.le) (by positivity)
  · calc
      _ = 491520192000000000000 * B * ((1+‖y‖)^2 / β) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h6 hb.le) (by positivity)
  · calc
      _ = 4 * B * ((q^2)⁻¹ / β) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h7 hb.le) (by positivity)

end Six
open Six

/-- A polynomial-distance version of Corollary 1.9. Both constants are
uniform for all indicated `q`; no exponential estimate is assumed. -/
theorem sixfold_polynomial {m n μ₁ μ₂ : ℝ} (hn : 2 < n) (hm : n < m)
    (hμ : Gen.e m n < μ₁) (h12 : μ₁ ≤ μ₂) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ t : ℝ, 1 < t → muT m n t ∈ Icc μ₁ μ₂ →
      ∀ P : Measure Config, IsGibbs m n β (muT m n t) P →
      ∀ q : ℝ, 0 < q → q ≤ 1/100000 → ∀ y : Plane,
        Integrable (product (ell m n t) q (ell m n t • y) 0) P ∧
        1 - C * (((1+‖y‖)^2 + (q^2)⁻¹) / β) ≤
          (∫ S, product (ell m n t) q (ell m n t • y) 0 S ∂P).re := by
  obtain ⟨B,hB,htail⟩ := bad_tail hn hm hμ h12
  obtain ⟨K,hK,hctl⟩ := linear_control hn hm hμ h12
  obtain ⟨b,h⟩ := eventually_atTop.mp (htail.and hctl)
  refine ⟨112000000000 * K + 491520192000000000000 * B + 4*B, max 1 b, by positivity,
    le_max_left _ _, fun β hβ t ht ht' P hP q hq hq' y => ?_⟩
  have := hP.prob
  have hb := (le_max_left _ _).trans hβ
  have hs := gibbsStationary _ _ _ _ hn hm (zero_lt_one.trans_le hb) P hP
  have hl := ell_pos hn hm (zero_lt_one.trans ht)
  obtain ⟨h1,h2⟩ := h β ((le_max_right _ _).trans hβ)
  have he := polynomial_bound hs hl (zero_lt_one.trans_le hb) hB hK
    (h2 t ht ht' P hP _ (by norm_num) (by norm_num)) hq hq' (h1 t ht ht' P hP) y
  unfold corrLoss at he
  exact ⟨product_integrable _ _ _ _ _, by linarith⟩

end LJ.Exp
