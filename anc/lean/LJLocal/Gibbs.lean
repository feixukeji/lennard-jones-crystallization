import LJLocal.GibbsDefect

/-!
# Theorem 1.7: infinite-volume Gibbs states

The inequalities `star`, `dual` and `defectDensity_le` in squares of side `L`, and the limit
`L → ∞`.  The two density estimates of the paper are replaced by the comparison with the lattice
at a spacing `ℓ(t')` with `μ_t - μ_{t'} = 40 T log β`.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace LJ.Local

open LJ

variable {P : Measure Config} {β μ t t' : ℝ}

/-! ### The density of the lattice as a function of `t` -/

lemma rhoT_cube (ht : 1 ≤ t) : ∃ τ : ℝ, 1 ≤ τ ∧ τ ^ 3 = t ∧ rhoT t = rhoT 1 * τ := by
  have h0 : 0 < t := by linarith
  have ha := aLJ_pos
  refine ⟨t ^ (1 / 3 : ℝ), Real.one_le_rpow ht (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  · have h1 : (t ^ (-(1 / 6) : ℝ)) ^ 2 = (t ^ (1 / 3 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_neg h0.le]; norm_num
    have h2 : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos h0 _
    unfold rhoT
    rw [spc_one]
    unfold spc
    rw [mul_pow, h1]
    field_simp

lemma rhoT_one_bounds : 1.17 ≤ rhoT 1 ∧ rhoT 1 ≤ 1.19 := by
  have h1 := aLJ_sq_le
  have h2 := le_aLJ_sq
  have h3 : √3 ≤ 1.7321 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h4 : 1.732 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have ha := aLJ_pos
  unfold rhoT
  rw [spc_one]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have : √3 * aLJ ^ 2 ≤ 1.7321 * 0.981 := by
      refine mul_le_mul h3 ?_ (by positivity) (by norm_num)
      linarith
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have : 1.732 * 0.98048 ≤ √3 * aLJ ^ 2 := mul_le_mul h4 h2 (by norm_num) (by positivity)
    linarith

lemma rhoT_le_two (ht : 1 ≤ t) (ht2 : t ≤ 2) : rhoT t ≤ 1.5 := by
  obtain ⟨τ, h1, h2, h3⟩ := rhoT_cube ht
  obtain ⟨-, h5⟩ := rhoT_one_bounds
  have h6 : τ ≤ 1.26 := by
    by_contra h
    have := pow_lt_pow_left₀ (not_le.mp h) (by norm_num) three_ne_zero
    rw [h2] at this; norm_num at this; linarith
  rw [h3]
  calc rhoT 1 * τ ≤ 1.19 * 1.26 := mul_le_mul h5 h6 (by linarith) (by norm_num)
    _ ≤ 1.5 := by norm_num

lemma rhoT_ge_one (ht : 1 ≤ t) : rhoT 1 ≤ rhoT t := by
  obtain ⟨τ, h1, -, h3⟩ := rhoT_cube ht
  rw [h3]; exact le_mul_of_one_le_right (rhoT_pos le_rfl).le h1

lemma rhoT_diff (ht' : 1 ≤ t') (htt : t' ≤ t) : rhoT t - rhoT t' ≤ 0.4 * (t - t') := by
  obtain ⟨τ, h1, h2, h3⟩ := rhoT_cube (ht'.trans htt)
  obtain ⟨τ', h1', h2', h3'⟩ := rhoT_cube ht'
  obtain ⟨h4, h5⟩ := rhoT_one_bounds
  have h6 : τ' ≤ τ := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by linarith) ?_
    rw [h2, h2']; exact htt
  have h7 : 3 * (τ - τ') ≤ t - t' := by
    have e : t - t' = (τ - τ') * (τ ^ 2 + τ * τ' + τ' ^ 2) := by rw [← h2, ← h2']; ring
    rw [e]
    have : 3 ≤ τ ^ 2 + τ * τ' + τ' ^ 2 := by nlinarith
    nlinarith
  rw [h3, h3']
  nlinarith

/-- Convexity of the pressure. -/
lemma pT_diff (ht' : 1 ≤ t') (htt : t' ≤ t) : (muT t - muT t') * rhoT t' ≤ pT t - pT t' := by
  obtain ⟨τ, h1, h2, h3⟩ := rhoT_cube (ht'.trans htt)
  obtain ⟨τ', h1', h2', h3'⟩ := rhoT_cube ht'
  have hρ := rhoT_pos (le_refl (1 : ℝ))
  have h6 : τ' ≤ τ := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by linarith) ?_
    rw [h2, h2']; exact htt
  have ht : 1 ≤ t := ht'.trans htt
  have h7 : τ' * (τ ^ 2 + τ * τ' + τ' ^ 2) ≤ 3 * t := by
    rw [← h2]
    have g1 : τ' * τ ^ 2 ≤ τ * τ ^ 2 := mul_le_mul_of_nonneg_right h6 (by positivity)
    have g2 : τ' ^ 2 * τ ≤ τ ^ 2 * τ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h6 2) (by linarith)
    have g3 : τ' ^ 3 ≤ τ ^ 3 := pow_le_pow_left₀ (by linarith) h6 3
    nlinarith
  have h8 : 0 ≤ (τ - τ') * (6 * (t * (t - 1)) -
      τ' * (τ ^ 2 + τ * τ' + τ' ^ 2) * (t + t' - 2)) := by
    refine mul_nonneg (by linarith) ?_
    have g1 : τ' * (τ ^ 2 + τ * τ' + τ' ^ 2) * (t + t' - 2) ≤ 3 * t * (2 * (t - 1)) :=
      mul_le_mul h7 (by linarith) (by linarith) (by linarith)
    linarith
  have e1 : t - t' = (τ - τ') * (τ ^ 2 + τ * τ' + τ' ^ 2) := by rw [← h2, ← h2']; ring
  have e : pT t - pT t' - (muT t - muT t') * rhoT t' = |eTri| * rhoT 1 *
      ((τ - τ') * (6 * (t * (t - 1)) - τ' * (τ ^ 2 + τ * τ' + τ' ^ 2) * (t + t' - 2))) := by
    unfold pT
    rw [muT_sub_eT, muT_sub_eT, h3, h3']
    unfold muT
    linear_combination (|eTri| * rhoT 1 * τ' * (t + t' - 2)) * -e1
  have h9 := mul_nonneg (mul_nonneg (abs_nonneg eTri) hρ.le) h8
  rw [← e] at h9
  linarith

lemma abs_eTri_ge : 3.38 ≤ |eTri| := by
  rw [abs_of_neg eTri_neg]; linarith [eTri_bounds.1]

lemma muT_diff (ht' : 1 ≤ t') (htt : t' ≤ t) : 20 * (t - t') ≤ muT t - muT t' := by
  have e : muT t - muT t' = |eTri| * ((t - t') * (7 * (t + t') - 8)) := by unfold muT; ring
  rw [e]
  have h := abs_eTri_ge
  have h1 : 6 * (t - t') ≤ (t - t') * (7 * (t + t') - 8) := by nlinarith
  have h2 : 0 ≤ t - t' := by linarith
  nlinarith

/-! ### Real versions of the inequalities -/

/-- The expected excess in the square of side `L`. -/
noncomputable def DL (P : Measure Config) (t L : ℝ) : ℝ :=
  (∫⁻ S, ENNReal.ofReal (dL t L S) ∂P).toReal

lemma DL_nonneg (P : Measure Config) (t L : ℝ) : 0 ≤ DL P t L := ENNReal.toReal_nonneg

/-- The constant on the right-hand side of (star). -/
noncomputable def cA (β t : ℝ) : ℝ :=
  rhoT t * Real.log (Real.exp 1 * 2400 * β / Real.pi) + 1

lemma star_real (hG : IsGibbs β μ P) (hP : Stationary P) (hβ : 1e12 ≤ β) (ht : 1 ≤ t)
    (ht2 : t ≤ 2) (hμ : μ = muT t) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 5 ≤ L →
      ∫⁻ S, ENNReal.ofReal (dL t L S) ∂P ≠ ⊤ ∧
      Real.log (β / 1e12) * ((density P).toReal * L ^ 2) + β / 2 * DL P t L ≤
        cA β t * L ^ 2 + K * (L * √L) := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  have hd := density_ne_top hG hP hβ0
  obtain ⟨K, hK, h⟩ := star hG hP hβ ht ht2 hμ
  have hlog : 0 ≤ Real.log (β / 1e12) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ (by norm_num)]; linarith
  refine ⟨K, hK, fun L hL => ?_⟩
  have h1 := h L hL
  have hL0 : 0 ≤ L := by linarith
  have hfin : ∫⁻ S, ENNReal.ofReal (dL t L S) ∂P ≠ ⊤ := by
    intro h2
    rw [h2, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', add_top, top_le_iff] at h1
    exact ENNReal.ofReal_ne_top h1
  refine ⟨hfin, ?_⟩
  have hc : 0 ≤ cA β t := by
    unfold cA
    have := mul_nonneg (rhoT_pos ht).le (log_A_pos hβ)
    linarith
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal hd, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hlog, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hc (sq_nonneg L))
    (by positivity))).mp h1

lemma dual_real (hG : IsGibbs β μ P) (hP : Stationary P) (hβ : 1e12 ≤ β) (ht' : 1 ≤ t')
    (htt : t' ≤ t) (ht2 : t ≤ 2) (hμ : μ = muT t) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 5 ≤ L →
      (muT t - muT t') * (rhoT t' - (density P).toReal) * L ^ 2 ≤ DL P t L + K * (L * √L) := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  have hd := density_ne_top hG hP hβ0
  obtain ⟨K, hK, h⟩ := dual hG hP hβ0 ht' htt ht2
  obtain ⟨_, _, hs⟩ := star_real hG hP hβ (ht'.trans htt) ht2 hμ
  have hΔ : 0 ≤ muT t - muT t' := by have := muT_diff ht' htt; linarith
  refine ⟨K, hK, fun L hL => ?_⟩
  have h1 := h L hL
  obtain ⟨hfin, -⟩ := hs L hL
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal hd, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hΔ, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg (by positivity))).mp h1
  have h3 := mul_le_mul_of_nonneg_right (pT_diff ht' htt) (sq_nonneg L)
  change _ ≤ DL P t L + _ at h2
  nlinarith

lemma defect_real (hG : IsGibbs β μ P) (hP : Stationary P) (hβ : 1e12 ≤ β) (ht : 1 ≤ t)
    (ht2 : t ≤ 2) (hμ : μ = muT t) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεa : ε ≤ aLJ / 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 5 ≤ L →
      (defectDensity P t R ε).toReal * L ^ 2 ≤ Creg R ε * DL P t L + K * (L * √L) := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  have hd := density_ne_top hG hP hβ0
  have hdd : defectDensity P t R ε ≠ ⊤ :=
    ne_top_of_le_ne_top hd (lintegral_mono fun S => measure_mono fun x hx => hx.1)
  obtain ⟨_, _, hs⟩ := star_real hG hP hβ ht ht2 hμ
  set d := (defectDensity P t R ε).toReal with hdr
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hC := (Creg_pos R ε).le
  refine ⟨4 * (R + 4) * d, by positivity, fun L hL => ?_⟩
  have hD := DL_nonneg P t L
  have hL0 : 0 ≤ L := by linarith
  have h1 : 1 ≤ √L := Real.one_le_sqrt.mpr (by linarith)
  have h2 : L ≤ L * √L := le_mul_of_one_le_right hL0 h1
  have h3 : 4 * (R + 4) * d * L ≤ 4 * (R + 4) * d * (L * √L) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 0 ≤ Creg R ε * DL P t L := mul_nonneg hC hD
  rcases le_total (2 * (R + 4)) L with h | h
  · have h5 := defectDensity_le hP hd ht ht2 hR hε hεa h
    obtain ⟨hfin, -⟩ := hs L hL
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal hdd,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hC] at h5
    have h6 := (ENNReal.ofReal_le_ofReal_iff h4).mp h5
    rw [← hdr] at h6
    have h7 : 0 ≤ d * (R + 4) ^ 2 := by positivity
    nlinarith
  · have h5 : d * L ^ 2 ≤ d * (2 * (R + 4) * L) := by
      refine mul_le_mul_of_nonneg_left ?_ hd0
      nlinarith
    have h6 : 0 ≤ (R + 4) * d * L := by positivity
    nlinarith

/-! ### Numerical bounds for the logarithms -/

lemma exp_one_ge : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]

lemma log_const_le : Real.log (Real.exp 1 * 2400 / Real.pi) ≤ 8 := by
  have hπ := Real.pi_pos
  rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hπ]
  have h1 : Real.exp 8 = Real.exp 1 * Real.exp 1 ^ 7 := by
    rw [← pow_succ', ← Real.exp_nat_mul]; norm_num
  have h2 : (2.718 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) exp_one_ge 7
  have h3 : (2400 : ℝ) ≤ Real.exp 1 ^ 7 * Real.pi := by
    have h4 : (2.718 : ℝ) ^ 7 * 3 ≤ Real.exp 1 ^ 7 * Real.pi :=
      mul_le_mul h2 Real.pi_gt_three.le (by norm_num) (by positivity)
    refine le_trans ?_ h4; norm_num
  rw [h1, mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos 1).le

lemma log_12_le : Real.log 1e12 ≤ 28 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : Real.exp 28 = Real.exp 1 ^ 28 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) exp_one_ge 28)
  norm_num

lemma log_beta_ge (hβ : 1e12 ≤ β) : 27 ≤ Real.log β := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  rw [Real.le_log_iff_exp_le hβ0]
  refine le_trans ?_ hβ
  have h1 : Real.exp 27 = Real.exp 1 ^ 27 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  refine (pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1 ≤ 2.7183 by
    linarith [Real.exp_one_lt_d9]) 27).trans ?_
  norm_num

lemma cA_eq (hβ : 1e12 ≤ β) : cA β t =
    rhoT t * (Real.log (Real.exp 1 * 2400 / Real.pi) + Real.log β) + 1 := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  have hπ := Real.pi_pos
  unfold cA
  rw [← Real.log_mul (by positivity) hβ0.ne']
  congr 3; ring

lemma log_sq_le (hβ : 1e12 ≤ β) : Real.log β ^ 2 ≤ 4 * β := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  have h1 : 0 ≤ Real.log β := by linarith [log_beta_ge hβ]
  have h2 : Real.log β ≤ 2 * √β := by
    have h3 : Real.log β = 2 * Real.log √β := by rw [Real.log_sqrt hβ0.le]; ring
    have h4 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hβ0)
    rw [h3]; linarith
  calc Real.log β ^ 2 ≤ (2 * √β) ^ 2 := pow_le_pow_left₀ h1 h2 2
    _ = 4 * β := by rw [mul_pow, Real.sq_sqrt hβ0.le]; norm_num

/-! ### The theorem -/

/-- Part (b), in terms of real numbers. -/
lemma part_b (hG : IsGibbs β μ P) (hP : Stationary P) (hβ : 1e12 ≤ β) (ht : 1 ≤ t)
    (ht2 : t ≤ 2) (hμ : μ = muT t) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεa : ε ≤ aLJ / 4) :
    (defectDensity P t R ε).toReal ≤ 2 * Creg R ε * (1 / β) * (rhoT t * Real.log β + 52) := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  have hC := (Creg_pos R ε).le
  obtain ⟨K1, hK1, h1⟩ := star_real hG hP hβ ht ht2 hμ
  obtain ⟨K2, hK2, h2⟩ := defect_real hG hP hβ ht ht2 hμ hR hε hεa
  have hlog : 0 ≤ Real.log (β / 1e12) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ (by norm_num)]; linarith
  have h3 : (defectDensity P t R ε).toReal ≤ Creg R ε * (2 / β) * cA β t := by
    refine limit_le (K := Creg R ε * (2 / β) * K1 + K2) fun L hL => ?_
    obtain ⟨-, h4⟩ := h1 L hL
    have h5 : 0 ≤ Real.log (β / 1e12) * ((density P).toReal * L ^ 2) :=
      mul_nonneg hlog (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg L))
    have h6 : DL P t L ≤ 2 / β * (cA β t * L ^ 2 + K1 * (L * √L)) := by
      have h7 : β / 2 * DL P t L ≤ cA β t * L ^ 2 + K1 * (L * √L) := by linarith
      calc DL P t L = 2 / β * (β / 2 * DL P t L) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
    have h8 := mul_le_mul_of_nonneg_left h6 hC
    refine (h2 L hL).trans ?_
    linarith
  refine h3.trans ?_
  have h4 : cA β t ≤ rhoT t * Real.log β + 52 := by
    rw [cA_eq hβ]
    have h5 := mul_le_mul_of_nonneg_left log_const_le (rhoT_pos ht).le
    have h6 := rhoT_le_two ht ht2
    linarith
  calc Creg R ε * (2 / β) * cA β t ≤ Creg R ε * (2 / β) * (rhoT t * Real.log β + 52) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- Part (c), in terms of real numbers. -/
lemma part_c (hG : IsGibbs β μ P) (hP : Stationary P) (hβ : 1e12 ≤ β) (ht : 1 ≤ t)
    (ht2 : t ≤ 2) (hμ : μ = muT t) (hμ2 : eTri + 40 * (1 / β) * Real.log β ≤ μ) :
    1 ≤ (density P).toReal ∧ ∀ R ε : ℝ, 0 < R → 0 < ε → ε ≤ aLJ / 4 →
      (defectDensity P t R ε).toReal ≤ 125 * Creg R ε * (1 / β) := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  have hl := log_beta_ge hβ
  have hl0 : 0 < Real.log β := by linarith
  set l := Real.log β with hldef
  set Δ := 40 * (1 / β) * l with hΔ
  have hΔ0 : 0 < Δ := by positivity
  -- the second spacing
  obtain ⟨t', ⟨ht', htt⟩, hμ'⟩ : ∃ t' ∈ Icc 1 t, muT t' = muT t - Δ := by
    have hcont : ContinuousOn muT (Icc 1 t) := by
      unfold muT; fun_prop
    have h1 := intermediate_value_Icc ht hcont
    refine h1 ⟨?_, by linarith⟩
    have h2 : muT 1 = eTri := by
      unfold muT; rw [abs_of_neg eTri_neg]; ring
    rw [h2]; linarith
  have hdiff : muT t - muT t' = Δ := by rw [hμ']; ring
  have hD := DL_nonneg P t
  obtain ⟨K1, hK1, h1⟩ := star_real hG hP hβ ht ht2 hμ
  obtain ⟨K2, hK2, h2⟩ := dual_real hG hP hβ ht' htt ht2 hμ
  rw [hdiff] at h2
  set ρ := (density P).toReal with hρ
  set ρ' := rhoT t' with hρ'
  have hρ0 : 0 ≤ ρ := ENNReal.toReal_nonneg
  -- `Λ = log (10⁻¹² β)`
  set lam := Real.log (β / 1e12) with hlam
  have hlam1 : lam = l - Real.log 1e12 := Real.log_div hβ0.ne' (by norm_num)
  have h12 : 0 ≤ Real.log 1e12 := Real.log_nonneg (by norm_num)
  have hlam0 : 0 ≤ lam := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hlaml : lam ≤ l := by linarith
  set B := cA β t - lam * ρ' with hB
  -- elimination of the density
  have hq : lam / Δ ≤ β / 40 := by
    rw [div_le_iff₀ hΔ0, hΔ]
    have : β / 40 * (40 * (1 / β) * l) = l := by field_simp
    rw [this]; exact hlaml
  have hq0 : 0 ≤ lam / Δ := by positivity
  have hDbound : ∀ L : ℝ, 5 ≤ L → DL P t L ≤
      40 / (19 * β) * (B * L ^ 2 + (K1 + β / 40 * K2) * (L * √L)) := by
    intro L hL
    have hLL : 0 ≤ L * √L := by positivity
    obtain ⟨-, h3⟩ := h1 L hL
    have h4 := mul_le_mul_of_nonneg_left (h2 L hL) hq0
    have e1 : lam / Δ * (Δ * (ρ' - ρ) * L ^ 2) = lam * (ρ' - ρ) * L ^ 2 := by field_simp
    have h5 := mul_le_mul_of_nonneg_right hq (add_nonneg (hD L) (mul_nonneg hK2 hLL))
    have h6 : 19 * β / 40 * DL P t L ≤ B * L ^ 2 + (K1 + β / 40 * K2) * (L * √L) := by
      rw [hB]
      rw [e1] at h4
      linarith
    calc DL P t L = 40 / (19 * β) * (19 * β / 40 * DL P t L) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  -- the constant
  have hBle : B ≤ 59 := by
    rw [hB, cA_eq hβ, ← hldef]
    have g1 := rhoT_diff ht' htt
    have g2 := muT_diff ht' htt
    rw [hdiff] at g2
    have g3 : rhoT t - ρ' ≤ 0.02 * Δ := by linarith
    have g4 : lam * (rhoT t - ρ') ≤ 3.2 := by
      have g5 : 0 ≤ rhoT t - ρ' := by
        obtain ⟨τ, a1, a2, a3⟩ := rhoT_cube ht
        obtain ⟨τ', b1, b2, b3⟩ := rhoT_cube ht'
        have : τ' ≤ τ := by
          refine le_of_pow_le_pow_left₀ three_ne_zero (by linarith) ?_
          rw [a2, b2]; exact htt
        rw [hρ', a3, b3, ← mul_sub]
        exact mul_nonneg (rhoT_pos le_rfl).le (by linarith)
      calc lam * (rhoT t - ρ') ≤ l * (0.02 * Δ) := mul_le_mul hlaml g3 g5 hl0.le
        _ = 0.8 * (l ^ 2 / β) := by rw [hΔ]; field_simp; norm_num
        _ ≤ 0.8 * 4 := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [div_le_iff₀ hβ0]; exact log_sq_le hβ
        _ = 3.2 := by norm_num
    have g6 : Real.log (Real.exp 1 * 2400 / Real.pi) + Real.log 1e12 ≤ 36 := by
      linarith [log_const_le, log_12_le]
    have g7 : rhoT t * (Real.log (Real.exp 1 * 2400 / Real.pi) + Real.log 1e12) ≤ 1.5 * 36 := by
      rcases le_total 0 (Real.log (Real.exp 1 * 2400 / Real.pi) + Real.log 1e12) with h | h
      · exact mul_le_mul (rhoT_le_two ht ht2) g6 h (by norm_num)
      · exact (mul_nonpos_of_nonneg_of_nonpos (rhoT_pos ht).le h).trans (by norm_num)
    have e : rhoT t * (Real.log (Real.exp 1 * 2400 / Real.pi) + l) + 1 - lam * ρ' =
        rhoT t * (Real.log (Real.exp 1 * 2400 / Real.pi) + Real.log 1e12) + 1 +
          lam * (rhoT t - ρ') := by rw [hlam1]; ring
    rw [e]; linarith
  constructor
  · have h3 : Δ * (ρ' - ρ) ≤ 40 / (19 * β) * B := by
      refine limit_le (K := 40 / (19 * β) * (K1 + β / 40 * K2) + K2) fun L hL => ?_
      have := h2 L hL
      have := hDbound L hL
      linarith
    have h4 : 40 / (19 * β) * B ≤ 40 / (19 * β) * 59 :=
      mul_le_mul_of_nonneg_left hBle (by positivity)
    have h5 : l * (ρ' - ρ) ≤ 59 / 19 := by
      have h6 := mul_le_mul_of_nonneg_left (h3.trans h4) (show 0 ≤ β / 40 by positivity)
      have e1 : β / 40 * (Δ * (ρ' - ρ)) = l * (ρ' - ρ) := by rw [hΔ]; field_simp
      have e2 : β / 40 * (40 / (19 * β) * 59) = 59 / 19 := by field_simp
      rwa [e1, e2] at h6
    have h6 : 1.17 ≤ ρ' := rhoT_one_bounds.1.trans (rhoT_ge_one ht')
    by_contra hcon
    have h7 : 0.17 ≤ ρ' - ρ := by linarith [not_le.mp hcon]
    have h8 : 27 * 0.17 ≤ l * (ρ' - ρ) := mul_le_mul hl h7 (by norm_num) hl0.le
    norm_num at h8 h5
    linarith
  · intro R ε hR hε hεa
    have hC := (Creg_pos R ε).le
    obtain ⟨K3, hK3, h3⟩ := defect_real hG hP hβ ht ht2 hμ hR hε hεa
    have h4 : (defectDensity P t R ε).toReal ≤ Creg R ε * (40 / (19 * β) * B) := by
      refine limit_le (K := Creg R ε * (40 / (19 * β) * (K1 + β / 40 * K2)) + K3) fun L hL => ?_
      have h5 := mul_le_mul_of_nonneg_left (hDbound L hL) hC
      have := h3 L hL
      linarith
    refine h4.trans ?_
    have h5 : 40 / (19 * β) * B ≤ 125 * (1 / β) := by
      calc 40 / (19 * β) * B ≤ 40 / (19 * β) * 59 := mul_le_mul_of_nonneg_left hBle (by positivity)
        _ = 2360 / 19 * (1 / β) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h5 hC
    linarith

/-- Theorem 1.7 for translation invariant tempered Gibbs states. -/
theorem gibbsStates : GibbsStates := by
  intro β μ hβ P hG hP
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  have hd := density_ne_top hG hP hβ0
  refine ⟨free_density hG hP hβ, fun t ht ht2 hμ => ⟨fun R ε hR hε hεa => ⟨measurable_defect ht hR, ?_⟩,
    fun hμ2 => ?_⟩⟩
  · have hdd : defectDensity P t R ε ≠ ⊤ :=
      ne_top_of_le_ne_top hd (lintegral_mono fun S => measure_mono fun x hx => hx.1)
    rw [← ENNReal.ofReal_toReal hdd]
    exact ENNReal.ofReal_le_ofReal (part_b hG hP hβ ht ht2 hμ hR hε hεa)
  · obtain ⟨h1, h2⟩ := part_c hG hP hβ ht ht2 hμ hμ2
    constructor
    · rw [← ENNReal.ofReal_toReal hd]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ h1)
      linarith [rhoT_one_bounds.2]
    · intro R ε hR hε hεa
      have hdd : defectDensity P t R ε ≠ ⊤ :=
        ne_top_of_le_ne_top hd (lintegral_mono fun S => measure_mono fun x hx => hx.1)
      have hC := (Creg_pos R ε).le
      have h3 : (1 : ℝ≥0∞) ≤ density P := by
        rw [← ENNReal.ofReal_toReal hd, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal h1
      calc defectDensity P t R ε / density P ≤ defectDensity P t R ε / 1 :=
            ENNReal.div_le_div_left h3 _
        _ = ENNReal.ofReal (defectDensity P t R ε).toReal := by
            rw [div_one, ENNReal.ofReal_toReal hdd]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ((h2 R ε hR hε hεa).trans ?_)
            have : 0 ≤ Creg R ε * (1 / β) := by positivity
            linarith

end LJ.Local
