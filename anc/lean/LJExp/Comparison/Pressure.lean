import LJExp.Comparison.Scale

/-! # Recovering pressure and the reward comparison from the reference bounds -/

open MeasureTheory Set
open scoped ENNReal

namespace LJ.Exp.Comparison

open LJ LJ.Local LJ.LowStatement

variable {m n β μ ℓ R ε θ L U α c C κ η tp : ℝ} {χ : ℝ → ℝ}

/-- Take the exterior empty and drop the nonnegative reward. This bounds the
eroded free partition function by the same number as the rewarded one. -/
lemma free_le (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hθ : 0 < θ) (hL : 0 ≤ L)
    (hU : RewardBound m n β μ ℓ R ε θ L U) : Low.lX m n β μ (L - 3) ≤ U := by
  have h := Low.GB.partOut_lower hn hm hb μ hL emp
  have he : emp.out (Local.square 0 L) = emp := Config.ext' (by simp [emp, Config.out])
  rw [he] at h
  have h₁ : partOut m n β μ (Local.square 0 L) emp ≤
      poissonInt (Local.square 0 L) (rewardWeight m n β μ ℓ R ε θ L) := by
    refine poissonInt_mono_ae (measurableSet_square 0 L) fun N => ?_
    filter_upwards with x _
    have h0 : outerV m n x emp = 0 := by
      have : IsEmpty emp.1 := ⟨fun y => y.2⟩
      simp [outerV]
    rw [LowStatement.boltz, h0, add_zero, rewardWeight]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
  have h₂ := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp ((h.trans h₁).trans hU)
  exact (sub_le_sub_iff_right _).mp (Real.exp_le_exp.mp h₂)

lemma Attainment.exists_max (h : Attainment m n χ κ η tp β μ) (hη : 0 < η) (htp : 1 < tp) :
    ∃ t ∈ Icc (1 - η) tp, IsMaxOn (refBranch m n χ κ β μ) (Icc (1 - η) tp) t := by
  rcases h with h | h
  · exact h
  · exact isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith)) h

/-- Subtract the lower reference estimate from the upper one. -/
lemma ReferenceBox.reward (h : ReferenceBox m n χ κ η tp R ε c C θ β μ L) {t : ℝ}
    (ht : Tested m n χ κ η tp β μ t) :
    RewardBound m n β μ (ell m n t) R ε θ L
      (Low.lX m n β μ (L - 3) + (2 * C) * β * L ^ 2 * Real.exp (-c * β)) := by
  refine (h.upper t ht).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  linarith only [h.lower]

private lemma divide_pressure {p q X K F E W : ℝ} (hb : 0 < β) (hL : 0 < L)
    (hC : 0 < C) (hK : 0 < K) (hf : F ≤ E) (hw : W ≤ L ^ 2 * E)
    (hs : |X - β * p * L ^ 2| ≤ K * β * W)
    (hl : β * q * L ^ 2 - C * β * L ^ 2 * F ≤ X)
    (hu : X ≤ β * q * L ^ 2 + C * β * L ^ 2 * F) :
    |p - q| ≤ (K + C) * E := by
  have h₁ := mul_le_mul_of_nonneg_left hf (show 0 ≤ C * β * L ^ 2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hw (show 0 ≤ K * β by positivity)
  obtain ⟨h₃, h₄⟩ := abs_le.mp hs
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (show 0 < β * L ^ 2 by positivity) <;>
    linarith only [h₁, h₂, h₃, h₄, hl, hu]

/-- At every admissible temperature one tested spacing is enough for the pressure
estimate. The spacing need not be unique. -/
theorem uniform_pressure (hn : 2 < n) (hm : n < m) (μ₁ μ₂ : ℝ)
    (ha : 0 < α) (hc : 0 < c) (hC : 0 < C) (hθ : 0 < θ) :
    ∃ r A b : ℝ, 0 < r ∧ 0 < A ∧ 0 < b ∧ ∀ {β μ L : ℝ}, b ≤ β → μ ∈ Icc μ₁ μ₂ →
      Scale α β L → ∀ {χ : ℝ → ℝ} {κ η tp R ε t : ℝ},
      Tested m n χ κ η tp β μ t → ReferenceBox m n χ κ η tp R ε c C θ β μ L →
      |pressure m n β μ - pRef m n χ κ η tp β μ| ≤ A * Real.exp (-r * β) := by
  obtain ⟨K, hK, hs⟩ := pressure_size_shift hn hm
    (show 0 ≤ max |μ₁| |μ₂| from (abs_nonneg _).trans (le_max_left _ _))
  obtain ⟨r, b, hr, hb, hscale⟩ := large_scale hn ha hc 4
  refine ⟨r, K + C, b, hr, by positivity, by linarith, ?_⟩
  intro β μ L hβ hi hL χ κ η tp R ε t ht h
  obtain ⟨h4, -, hf, hw⟩ := hscale hβ hL
  have hb' : 0 < β := by linarith
  exact divide_pressure hb' (by linarith) hC hK hf hw
    (hs (hb.trans hβ) (abs_le_max_abs_abs hi.1 hi.2) h4) h.lower
    (free_le hn hm hb' hθ (by linarith) (h.upper t ht))

end LJ.Exp.Comparison
