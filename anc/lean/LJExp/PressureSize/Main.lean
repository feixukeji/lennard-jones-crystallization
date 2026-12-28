import LJExp.PressureSize.Limit

/-! # Uniform finite-size error for the grand canonical pressure (§11.6)

For `β ≥ 1` and `|μ| ≤ M`, the logarithm of the free partition function in a square of
side `L` differs from `β p L²` by at most `C β L^(2-δ)`. The same estimate holds after
shortening the side by up to three, while keeping the reference area `L²`.
-/

namespace LJ.Exp

open LJ LJ.Low LJ.LowStatement

variable {m n M L : ℝ}

namespace PressureSize

/-- Power saved by taking a boundary strip of width `√L`. -/
noncomputable def delta (n : ℝ) : ℝ := min (1 / 2) ((n - 2) / 4)

lemma delta_pos (hn : 2 < n) : 0 < delta n := lt_min (by norm_num) (by linarith)

lemma delta_le (n : ℝ) : delta n ≤ 1 / 2 := min_le_left _ _

lemma err_bound (hn : 2 < n) (hL : 1 ≤ L) :
    GB.wL n L * L ^ 2 + 4 * (L * √L) ≤ 5 * L ^ (2 - delta n) := by
  have hL' : 0 < L := by linarith
  have hd : delta n ≤ (n - 2) / 4 := min_le_right _ _
  have hw : GB.wL n L ≤ L ^ (-delta n) := by
    refine le_trans (Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hL')
      (show √L ≤ 1 + √L by linarith) (show -(n - GB.qn n) ≤ 0 by linarith [GB.qn_lt hn])) ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL'.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by unfold GB.qn; linarith)
  have h₁ : GB.wL n L * L ^ 2 ≤ L ^ (2 - delta n) := by
    rw [sub_eq_add_neg, Real.rpow_add hL', Real.rpow_two, mul_comm]
    exact mul_le_mul_of_nonneg_left hw (sq_nonneg L)
  have h₂ : L * √L ≤ L ^ (2 - delta n) := by
    rw [Real.sqrt_eq_rpow]
    calc L * L ^ (1 / 2 : ℝ) = L ^ (1 + 1 / 2 : ℝ) := by
           rw [Real.rpow_add hL', Real.rpow_one]
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith [delta_le n])
  linarith only [h₁, h₂]

lemma linear_le (n : ℝ) (hL : 1 ≤ L) : L ≤ L ^ (2 - delta n) := by
  conv_lhs => rw [← Real.rpow_one L]
  exact Real.rpow_le_rpow_of_exponent_le hL (by linarith [delta_le n])

end PressureSize

open PressureSize

/-- One constant for every `0 ≤ d ≤ 3`, relative to the unshortened area. -/
theorem pressure_size_eroded (hn : 2 < n) (hm : n < m) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β μ L d : ℝ}, 1 ≤ β → |μ| ≤ M → 0 ≤ d → d ≤ 3 → 1 ≤ L - d →
      |lX m n β μ (L - d) - β * pressure m n β μ * L ^ 2| ≤ C * β * L ^ (2 - delta n) := by
  obtain ⟨K, hK, hlow⟩ := pressure_le_square hn hm hM
  obtain ⟨B, hB, hbound⟩ := pressure_bounded hn hm hM
  refine ⟨5 * K + 6 * B, by positivity, ?_⟩
  intro β μ L d hb hμ hd hd' hL
  have hb' : 0 < β := by linarith
  have hL' : 1 ≤ L := by linarith
  have hL₀ : 0 < L - d := by linarith
  have hp := pressure_nonneg hn hm hb' μ
  have hp' := hbound hb hμ
  have hlin := linear_le n hL'
  have hpow : (L - d) ^ (2 - delta n) ≤ L ^ (2 - delta n) :=
    Real.rpow_le_rpow hL₀.le (by linarith) (by linarith [delta_le n])
  have hcost : β * K * err n (L - d) ≤ β * K * (5 * L ^ (2 - delta n)) :=
    mul_le_mul_of_nonneg_left ((err_bound hn hL).trans (mul_le_mul_of_nonneg_left hpow
      (by norm_num))) (by positivity)
  have harea : β * pressure m n β μ * (L ^ 2 - (L - d) ^ 2) ≤
      β * B * (6 * L ^ (2 - delta n)) := by
    have ha : L ^ 2 - (L - d) ^ 2 ≤ 6 * L ^ (2 - delta n) := by
      nlinarith [mul_le_mul_of_nonneg_left hd' (show 0 ≤ L by linarith), sq_nonneg d]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp' hb'.le) ha (by nlinarith) (by positivity)
  rw [abs_le]
  constructor
  · linarith only [harea, hcost, hlow hb hμ hL₀]
  · have hu := (lX_mono hn hm hb' μ (sub_le_self L hd)).trans
      (square_le_pressure hn hm hb' μ (show 0 ≤ L by linarith))
    have h₁ : β * pressure m n β μ * (2 * L + 1) ≤ β * B * (6 * L ^ (2 - delta n)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp' hb'.le) (by linarith) (by linarith) (by positivity)
    have h₂ : 0 ≤ β * K * L ^ (2 - delta n) := by
      have : 0 < L := by linarith
      positivity
    linarith only [hu, h₁, h₂]

/-- Uniform finite-size estimate for all `L ≥ 1`. -/
theorem pressure_size (hn : 2 < n) (hm : n < m) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β μ L : ℝ}, 1 ≤ β → |μ| ≤ M → 1 ≤ L →
      |lX m n β μ L - β * pressure m n β μ * L ^ 2| ≤ C * β * L ^ (2 - delta n) := by
  obtain ⟨C, hC, h⟩ := pressure_size_eroded hn hm hM
  refine ⟨C, hC, ?_⟩
  intro β μ L hb hμ hL
  simpa only [sub_zero] using h (L := L) (d := 0) hb hμ le_rfl (by norm_num) (by linarith)

/-- The version for the eroded partition function in `LJ.Exp.defect_square`. -/
theorem pressure_size_shift (hn : 2 < n) (hm : n < m) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β μ L : ℝ}, 1 ≤ β → |μ| ≤ M → 4 ≤ L →
      |lX m n β μ (L - 3) - β * pressure m n β μ * L ^ 2| ≤ C * β * L ^ (2 - delta n) := by
  obtain ⟨C, hC, h⟩ := pressure_size_eroded hn hm hM
  refine ⟨C, hC, ?_⟩
  intro β μ L hb hμ hL
  exact h hb hμ (by norm_num) le_rfl (by linarith)

end LJ.Exp
