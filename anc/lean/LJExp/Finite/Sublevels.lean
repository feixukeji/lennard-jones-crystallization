import LJExp.Finite.RewardBand

/-!
# Comparing volumes instead of partition functions

The comparison below is sufficient, not assumed in the unconditional
estimates. For a geometric error `E`, a volume factor `exp (D s N E)` and
an energy shift `D N E` are allowed. One can take `s = 1 + log u` or
`s = (1 + log u)²` in the two ranges of the frozen problem.
The layer-cake argument introduces no factor depending on the number
of energy levels, on `N`, or on `β`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Real

namespace LJ.Exp.Finite

open LowStatement (confs partition)

variable {N : ℕ} {β θ θ₀ A D E c L s u : ℝ} {Λ : Set Plane}
  {U H : (Fin N → Plane) → ℝ}

/-- A temperature-independent volume criterion. Only the energy range
between the static gap for `N E` failures and `L N/s` is tested. -/
def LevelBound (θ L D s E c : ℝ) (Λ : Set Plane) {N : ℕ} (U H : (Fin N → Plane) → ℝ) : Prop :=
  let μ := (volume : Measure (Fin N → Plane)).restrict (confs Λ N)
  ∀ r : ℝ, 3 * θ * N * E ≤ r → r ≤ L * N / s →
    μ {x | N * E < H x ∧ U x - c - θ * H x ≤ r} ≤
      ENNReal.ofReal (Real.exp (D * s * N * E)) * μ {x | U x - c ≤ r + D * N * E}

lemma log_scale (hb : 4 ≤ β) (hu : 1 ≤ u) :
    (u ≤ cap (1/2) β → 1 + Real.log u ≤ β) ∧
    (u ≤ cap (1/2) √β → (1 + Real.log u) ^ 2 ≤ β) := by
  have h := Real.log_nonneg hu
  have h1 (v : ℝ) (hv : u ≤ cap (1/2) v) : Real.log u ≤ 1/2 * v :=
    (Real.log_le_iff_le_exp (zero_lt_one.trans_le hu)).mpr
      (hv.trans (Nat.floor_le (Real.exp_pos _).le))
  refine ⟨fun he => by linarith [h1 β he], fun he => ?_⟩
  have hs : 2 ≤ √β := Real.le_sqrt_of_sq_le (by linarith)
  exact (pow_le_pow_left₀ (by positivity) (show 1 + Real.log u ≤ √β by
    linarith [h1 _ he]) 2).trans (Real.sq_sqrt (by linarith : 0 ≤ β)).le

namespace TwoTemps

variable (h : TwoTemps β θ₀ A E c Λ U H)
include h

private lemma level_all (ht : θ ≤ θ₀) (hθ : 0 ≤ θ) (hL : 0 ≤ L)
    (hs : 0 < s) (hs' : s ≤ β) (hD : 0 ≤ D) (hv : LevelBound θ L D s E c Λ U H)
    (r : ℝ) :
    let μ := (volume : Measure (Fin N → Plane)).restrict (confs Λ N)
    μ {x | (U x - c ≤ L * N / β ∧ N * E < H x) ∧ U x - c - θ * H x ≤ r} ≤
      ENNReal.ofReal (Real.exp (D * s * N * E)) * μ {x | U x - c ≤ r + D * N * E} := by
  intro μ
  have he := h.he
  by_cases hr : 3 * θ * N * E ≤ r
  swap
  · refine le_trans ?_ (zero_le : (0 : ℝ≥0∞) ≤ _)
    refine nonpos_iff_eq_zero.mpr (measure_eq_zero_iff_ae_notMem.mpr ?_)
    filter_upwards [h.gap] with x hx
    rintro ⟨⟨-, h1⟩, h2⟩
    apply hr
    linarith only [h2, hx, mul_le_mul_of_nonneg_left h1.le hθ,
      mul_le_mul_of_nonneg_right ht (h.bounds x).1]
  rcases le_or_gt r (L * N / s) with h1 | h1
  · refine le_trans (measure_mono ?_) (hv r hr h1)
    exact fun _ hx => ⟨hx.1.2, hx.2⟩
  have h2 := div_le_div_of_nonneg_left (show 0 ≤ L * N by positivity) hs hs'
  refine le_trans (measure_mono ?_) (le_mul_of_one_le_left' ?_)
  · intro x hx
    exact (hx.1.1.trans (h2.trans h1.le)).trans (le_add_of_nonneg_right (by positivity))
  · simpa using ENNReal.ofReal_le_ofReal
      (Real.one_le_exp (by positivity : 0 ≤ D * s * N * E))

theorem core_of_levels (ht : θ ≤ θ₀) (hθ : 0 ≤ θ) (hL : 0 ≤ L)
    (hs : 0 < s) (hs' : s ≤ β) (hD : 0 ≤ D) (hv : LevelBound θ L D s E c Λ U H) :
    Core β θ L (2 * D) E c Λ U H := by
  let μ := (volume : Measure (Fin N → Plane)).restrict (confs Λ N)
  let T := {x | U x - c ≤ L * N / β ∧ N * E < H x}
  let W := fun x => Real.exp (-β * U x + θ * β * H x)
  let d := D * N * E
  let V := fun x => Real.exp (β * d) * Real.exp (-β * U x)
  let J := D * s * N * E
  have hb := h.hb
  have he := h.he
  have hm : MeasurableSet T := (measurableSet_le (h.ens.mU.sub_const c) measurable_const).inter
    (measurableSet_lt measurable_const h.meas)
  have hw : Measurable W := ((h.ens.mU.const_mul _).add (h.meas.const_mul _)).exp
  have hv' : Measurable V := (h.ens.mU.const_mul _).exp.const_mul _
  have h1 : (∫⁻ x, ENNReal.ofReal (T.indicator W x) ∂μ) ≤
      ENNReal.ofReal (Real.exp J) * ∫⁻ x, ENNReal.ofReal (V x) ∂μ := by
    rw [lintegral_eq_lintegral_meas_le μ (ae_of_all _ (fun x => indicator_nonneg
          (fun _ _ => (Real.exp_pos _).le) x)) (hw.indicator hm).aemeasurable,
        lintegral_eq_lintegral_meas_le μ (ae_of_all _ (fun x => by
          change 0 ≤ V x; unfold V; positivity)) hv'.aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
    have ht' : 0 < t := ht0
    let r := -Real.log t / β - c
    refine (measure_mono ?_).trans ((h.level_all ht hθ hL hs hs' hD hv r).trans
      (mul_le_mul_right (measure_mono ?_) _))
    · intro x hx
      change t ≤ T.indicator W x at hx
      have hxt : x ∈ T := by
        by_contra hxt; rw [indicator_of_notMem hxt] at hx; exact ht'.not_ge hx
      rw [indicator_of_mem hxt] at hx
      unfold W at hx
      rw [← Real.log_le_iff_le_exp ht'] at hx
      refine ⟨hxt, ?_⟩
      unfold r
      rw [le_sub_iff_add_le, le_div_iff₀ hb]
      linarith
    · intro x hx
      change U x - c ≤ -Real.log t / β - c + d at hx
      change t ≤ Real.exp (β * d) * Real.exp (-β * U x)
      rw [← Real.exp_add, ← Real.log_le_iff_le_exp ht']
      linarith [mul_le_mul_of_nonneg_right hx hb.le, div_mul_cancel₀ (-Real.log t) hb.ne']
  have heq : (fun x => ENNReal.ofReal (T.indicator W x)) =
      T.indicator (fun x => ENNReal.ofReal (W x)) := by
    funext x
    by_cases hx : x ∈ T <;> simp [hx]
  have h2 : (N.factorial : ℝ≥0∞)⁻¹ * (∫⁻ x, ENNReal.ofReal (V x) ∂μ) =
      ENNReal.ofReal (Real.exp (β * d + Real.log (partition β Λ U))) := by
    simp only [V, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (h.ens.integrable_exp hb.le)
        (ae_of_all _ fun _ => (Real.exp_pos _).le),
      Real.exp_add, Real.exp_log (h.ens.partition_pos hb.le), mul_left_comm,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rfl
  rw [heq] at h1
  unfold Core rewardOn
  refine (mul_le_mul_right h1 _).trans ?_
  rw [mul_left_comm, h2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  unfold J d
  linarith [mul_le_mul_of_nonneg_left hs' (show 0 ≤ D * N * E by positivity)]

/-- Suppression of the entire large-count tail. The threshold is a
multiple of `N (E + 1/β)`. The exponent is linear in the count. -/
theorem count_tail {q : ℝ} (ht : θ ≤ θ₀)
    (hq : 4 * A * (N + β * N * E) ≤ β * θ₀ * q) :
    rewardOn β θ Λ U H {x | q ≤ H x} ≤
      ENNReal.ofReal (Real.exp (Real.log (partition β Λ U) - β * θ₀ * q / 2)) := by
  let S := {x | 4 * θ₀ * q ≤ U x - c}
  have hb := h.hb
  refine le_trans ?_ ((h.reward_tail ht S _ (fun _ hx => hx)).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)))
  · unfold rewardOn
    refine mul_le_mul_right (lintegral_mono_ae ?_) _
    filter_upwards [h.gap] with x hx
    by_cases hq' : q ≤ H x
    · have h1 : x ∈ S := le_trans (mul_le_mul_of_nonneg_left hq'
        (mul_nonneg (by norm_num) h.ht.le)) hx
      rw [indicator_of_mem h1, indicator_of_mem (show x ∈ {x | q ≤ H x} from hq')]
    rw [indicator_of_notMem (show x ∉ {x | q ≤ H x} from hq')]; exact zero_le
  · have h1 := h.ratio
    unfold Low.LZ at h1 ⊢
    linarith only [h1, hq]

end TwoTemps

end LJ.Exp.Finite
