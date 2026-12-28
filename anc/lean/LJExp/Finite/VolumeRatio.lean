import LJExp.Finite.Sublevels

/-!
# Absolute volume comparison in the low-energy band

We first compare the sublevel volumes of `U - c - θ H` and `U - c`
at radii differing by `O(N E)`, at a cost `exp (C N)`. At energies
`r ≤ 3 D N E` even this factor is unnecessary. `LevelBound` requires
the smaller cost `exp (D s N E)` in the rest of the band.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp.Finite

open LowStatement (confs)
open Low (LZ)

variable {N : ℕ} {β θ θ₀ A E c r R D : ℝ} {Λ : Set Plane}
  {U H : (Fin N → Plane) → ℝ}

namespace TwoTemps

variable (h : TwoTemps β θ₀ A E c Λ U H)
include h

theorem volume_inclusion (ht : θ ≤ θ₀) (hr : r ≤ 3 * D * N * E) :
    let μ := (volume : Measure (Fin N → Plane)).restrict (confs Λ N)
    μ {x | U x - c - θ * H x ≤ r} ≤ μ {x | U x - c ≤ r + D * N * E} := by
  intro μ
  refine measure_mono_ae ?_
  filter_upwards [h.gap] with x hx hr'
  change U x - c - θ * H x ≤ r at hr'
  linarith only [hr, hr', hx, mul_le_mul_of_nonneg_right ht (h.bounds x).1]

lemma volume_upper (ht : θ ≤ θ₀) (r : ℝ) :
    (N.factorial : ℝ≥0∞)⁻¹ * volume.restrict (confs Λ N) {x | U x - c - θ * H x ≤ r} ≤
    ENNReal.ofReal (Real.exp (β * r + LZ Λ U c (β / 2))) := by
  let S := {x | U x - c - θ * H x ≤ r}
  have hm : MeasurableSet S :=
    measurableSet_le ((h.ens.mU.sub_const _).sub (h.meas.const_mul _)) measurable_const
  have hb := h.hb
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, ← h.ens.lintegral_eq (by positivity),
    mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator_one hm]
  refine mul_le_mul_right (lintegral_mono_ae ?_) _
  filter_upwards [h.gap] with x hx
  by_cases hxs : x ∈ S
  · rw [indicator_of_mem hxs, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    change U x - c - θ * H x ≤ r at hxs
    have h1 := h.bounds x
    have h2 : (U x - c) / 2 ≤ r := by
      linarith only [hx, hxs, mul_le_mul_of_nonneg_right ht h1.1, mul_nonneg h.ht.le h1.1]
    simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp
      (show 0 ≤ β * r + -(β / 2) * (U x - c) by linarith [mul_le_mul_of_nonneg_left h2 hb.le]))
  rw [indicator_of_notMem hxs]; exact zero_le

lemma volume_lower (hr : LZ Λ U c (β / 2) - LZ Λ U c β + 1 ≤ β / 2 * R) :
    ENNReal.ofReal (Real.exp (LZ Λ U c β - 1)) ≤
      (N.factorial : ℝ≥0∞)⁻¹ * volume.restrict (confs Λ N) {x | U x - c ≤ R} := by
  let S := {x | U x - c ≤ R}
  have hm : MeasurableSet S := measurableSet_le (h.ens.mU.sub_const _) measurable_const
  have hb := h.hb
  have h1 : ENNReal.ofReal (Real.exp (LZ Λ U c β)) ≤
      (N.factorial : ℝ≥0∞)⁻¹ * volume.restrict (confs Λ N) S +
      ENNReal.ofReal (Real.exp (-(β / 2) * R + LZ Λ U c (β / 2))) := by
    rw [← h.ens.lintegral_eq hb.le, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← h.ens.lintegral_eq (by positivity), mul_left_comm (ENNReal.ofReal _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator_one hm,
      ← mul_add, ← lintegral_add_left (show Measurable (S.indicator (1 : (Fin N → Plane) → ℝ≥0∞))
        from measurable_const.indicator hm)]
    refine mul_le_mul_right (lintegral_mono_ae ?_) _
    filter_upwards [h.gap] with x hx
    by_cases hxs : x ∈ S
    · rw [indicator_of_mem hxs]
      have hx0 := (mul_nonneg (show 0 ≤ 4 * θ₀ by have := h.ht; positivity) (h.bounds x).1).trans hx
      refine le_add_right ?_
      simpa using ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
        (show -β * (U x - c) ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by linarith) hx0))
    · have hgt : R < U x - c := lt_of_not_ge hxs
      rw [indicator_of_notMem hxs, zero_add, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_left hgt.le hb.le]))
  have h2 : -(β / 2) * R + LZ Λ U c (β / 2) ≤ LZ Λ U c β - 1 := by linarith
  refine (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
    (le_trans ?_ (h1.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h2)))))
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (LZ Λ U c β - 1)).le
  rw [← Real.exp_add, sub_add_cancel] at h3
  linarith only [h3]

theorem volume_ratio (ht : θ ≤ θ₀) (r : ℝ)
    (hr : LZ Λ U c (β / 2) - LZ Λ U c β + 1 ≤ β / 2 * R) :
    let μ := (volume : Measure (Fin N → Plane)).restrict (confs Λ N)
    μ {x | U x - c - θ * H x ≤ r} ≤
      ENNReal.ofReal (Real.exp (β * r + 2 * A * (N + β * N * E) + 1)) *
        μ {x | U x - c ≤ R} := by
  intro μ
  have h0 : (N.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N.factorial))
    (ENNReal.inv_ne_top.mpr h0)).mp ?_
  rw [mul_left_comm (N.factorial : ℝ≥0∞)⁻¹ (ENNReal.ofReal _)]
  refine (h.volume_upper ht r).trans (le_trans ?_ (mul_le_mul_right (h.volume_lower hr) _))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [h.ratio]))

end TwoTemps

/-- At every energy below a fixed extensive cutoff, with no dependence
on the number of particles in either constant. -/
theorem volume_ratio_uniform {β₀ : ℝ} (hA : 0 < A) (hb : 0 < β₀) (hN : 1 ≤ N)
    (h : ∀ β : ℝ, β₀ ≤ β → TwoTemps β θ₀ A E c Λ U H)
    (ht : θ ≤ θ₀) (hr : r ≤ (4 * A + 2) / β₀ * N) :
    let K := 4 * A + 2
    let μ := (volume : Measure (Fin N → Plane)).restrict (confs Λ N)
    μ {x | U x - c - θ * H x ≤ r} ≤
      ENNReal.ofReal (Real.exp ((K + 2 * A * (1 + K) + 1) * N)) *
        μ {x | U x - c ≤ r + K * N * E} := by
  intro K μ
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hK : 0 < K := by unfold K; positivity
  have he := (h β₀ le_rfl).he
  rcases le_or_gt r (N * E) with hsmall | hbig
  · refine ((h β₀ le_rfl).volume_inclusion ht (D := K) (r := r) ?_).trans
      (le_mul_of_one_le_left' ?_)
    · unfold K
      linarith [show 0 ≤ (12 * A + 5) * N * E by positivity]
    · simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp
        (show 0 ≤ (K + 2 * A * (1 + K) + 1) * N by positivity))
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hbig
  let b := K * N / r
  have hb' : β₀ ≤ b := by
    rw [show (4 * A + 2) / β₀ * N = K * N / β₀ by rw [div_mul_eq_mul_div]] at hr
    exact (le_div_iff₀ hr0).mpr (by linarith [(le_div_iff₀ hb).mp hr])
  have h1 := h b hb'
  have h2 : b * r = K * N := div_mul_cancel₀ _ hr0.ne'
  have h3 : b * N * E ≤ K * N := by linarith [mul_le_mul_of_nonneg_left hbig.le h1.hb.le]
  refine (h1.volume_ratio ht r (R := r + K * N * E) ?_).trans (mul_le_mul_left ?_ _)
  · have h4 := h1.ratio
    unfold K at h2 ⊢
    linarith only [h4, h2, hn, show 0 ≤ b * N * E by have := h1.hb; positivity]
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      linarith only [h2, hn, mul_le_mul_of_nonneg_left h3 hA.le]))

/-- No volume loss up to `3 D N E`; at larger levels only this
remaining interval needs to be controlled to prove `LevelBound`. -/
def BandVolumes (θ δ D s E c : ℝ) (Λ : Set Plane) {N : ℕ} (U H : (Fin N → Plane) → ℝ) : Prop :=
  let μ := (volume : Measure (Fin N → Plane)).restrict (confs Λ N)
  ∀ r : ℝ, 3 * D * N * E < r → r ≤ δ * N / s →
    μ {x | N * E < H x ∧ U x - c - θ * H x ≤ r} ≤
      ENNReal.ofReal (Real.exp (D * s * N * E)) * μ {x | U x - c ≤ r + D * N * E}

lemma TwoTemps.levels_of_band {s δ : ℝ}
    (h : TwoTemps β θ₀ A E c Λ U H) (ht : θ ≤ θ₀) (hs : 0 < s) (hd : 0 < D)
    (hv : BandVolumes θ δ D s E c Λ U H) :
    LevelBound θ δ D s E c Λ U H := by
  intro r _ hr
  rcases le_or_gt r (3 * D * N * E) with h1 | h1
  · refine le_trans (measure_mono ?_) ((h.volume_inclusion ht h1).trans (le_mul_of_one_le_left' ?_))
    · exact fun _ hx => hx.2
    · have := h.he
      simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity : 0 ≤ D * s * N * E))
  exact hv r h1 hr

end LJ.Exp.Finite
