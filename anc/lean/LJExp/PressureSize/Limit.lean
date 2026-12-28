import LJExp.PressureSize.Compare
import LJExp.Subgrad.Main
import LJExp.Exists

/-!
# Passing to the limit in the number of squares

The exterior charge of the large square disappears in the limit. The tile charges remain
and are bounded uniformly in the Gibbs law. The reverse inequality follows by packing
with free corridors of width one.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LJ.Exp.PressureSize

open LJ LJ.Local LJ.Low LJ.LowStatement

variable {m n β μ M L : ℝ}

/-- Comparison of the pressure with a single finite-volume partition function. -/
theorem pressure_le_square (hn : 2 < n) (hm : n < m) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {β μ L : ℝ}, 1 ≤ β → |μ| ≤ M → 0 < L →
      β * pressure m n β μ * L ^ 2 ≤ lX m n β μ L + β * K * err n L := by
  obtain ⟨D, hD, hV⟩ := GB.V_ge hn hm
  obtain ⟨K, hK, hA⟩ := uniform_attraction hn hm hM hD
  refine ⟨K, hK, ?_⟩
  intro β μ L hb hμ hL
  have hb' : 0 < β := by linarith
  obtain ⟨P, hP⟩ := gibbsExists m n β μ hn hm hb'
  have hs := gibbsStationary m n β μ hn hm hb' P hP
  have hG := toLowGibbs hn hm hb' hP
  have ht : Tendsto (fun k : ℕ => (k : ℝ) * L) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hL
  have h₁ := ((Subgrad.pressure_shift hn hm hb' μ 3).comp ht).mul_const (L ^ 2)
  have h₂ := (((GB.attr_rate hn).comp ht).const_mul (β * K) |>.mul_const (L ^ 2)).const_add
    (lX m n β μ L + β * K * err n L)
  rw [mul_zero, zero_mul, add_zero] at h₂
  refine le_of_tendsto_of_tendsto h₁ h₂ ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hc := compare_tiles hn hm hb' hG hs hD hV hK (hA β μ P hb hμ hP) hL hk
  have h := div_le_div_of_nonneg_right hc (sq_nonneg (k : ℝ))
  rw [add_div, mul_div_cancel_left₀ _ (show (k : ℝ) ^ 2 ≠ 0 by positivity)] at h
  simp only [Function.comp_apply]
  unfold err at h ⊢
  convert h using 1 <;> field_simp

/-- A square loses at most one unit of side length in the packing argument. -/
theorem square_le_pressure (hn : 2 < n) (hm : n < m) (hb : 0 < β) (μ : ℝ) (hL : 0 ≤ L) :
    lX m n β μ L ≤ β * pressure m n β μ * (L + 1) ^ 2 := by
  have hL' : 0 < L + 1 := by positivity
  have ht : Tendsto (fun k : ℕ => (k : ℝ) * (L + 1)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hL'
  have h := ((Subgrad.pressure_shift hn hm hb μ 0).comp ht).mul_const ((L + 1) ^ 2)
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  simp only [Function.comp_apply, sub_zero]
  have e : lX m n β μ (k * (L + 1)) / ((k : ℝ) * (L + 1)) ^ 2 * (L + 1) ^ 2 =
      lX m n β μ (k * (L + 1)) / (k : ℝ) ^ 2 := by field_simp
  rw [e, le_div_iff₀ (by positivity), mul_comm]
  exact lX_super hn hm hb μ hL k

/-- At `μ = e` the elementary stability estimate suffices. A uniform density
bound and the density subgradient then give a uniform bound on any compact interval. -/
theorem pressure_bounded (hn : 2 < n) (hm : n < m) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β μ : ℝ}, 1 ≤ β → |μ| ≤ M → pressure m n β μ ≤ C := by
  obtain ⟨B, hB, h⟩ := mean_Tf_le hn hm hM
  refine ⟨1 + (M + |Gen.e m n|) * B, by positivity, ?_⟩
  intro β μ hb hμ
  have hb' : 0 < β := by linarith
  obtain ⟨P, hP⟩ := gibbsExists m n β μ hn hm hb'
  have hs := gibbsStationary m n β μ hn hm hb' P hP
  have hd : (density P).toReal ≤ B := by
    rw [density_eq]
    exact ENNReal.toReal_le_of_le_ofReal hB.le
      ((lintegral_mono fun S => cnt_le_Tf n S 0).trans (h β μ P hb hμ hP 0))
  have he : pressure m n β (Gen.e m n) ≤ 1 := by
    refine le_of_tendsto (GB.lX_rate hn hm hb' (Gen.e m n)) ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have h₁ := lX_le hn hm hb' (Gen.e m n) hL.le
    rw [sub_self, mul_zero, Real.exp_zero] at h₁
    rw [div_le_one (by positivity)]
    exact h₁.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  have h₁ := GB.density_subgradient hn hm (toLowGibbs hn hm hb' hP) hs hb' (Gen.e m n)
  have h₂ : μ - Gen.e m n ≤ M + |Gen.e m n| :=
    by linarith [(le_abs_self μ).trans hμ, neg_le_abs (Gen.e m n)]
  have h₃ := mul_le_mul h₂ hd ENNReal.toReal_nonneg (by positivity)
  linarith only [h₁, h₃, he]

end LJ.Exp.PressureSize
