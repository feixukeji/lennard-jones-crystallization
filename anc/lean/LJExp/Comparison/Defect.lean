import LJExp.Comparison.Scale

/-! # From a finite-volume reward estimate to `DefectUpper` -/

open MeasureTheory Set
open scoped ENNReal

namespace LJ.Exp.Comparison

open LJ LJ.Local LJ.LowStatement

variable {m n μ₁ μ₂ R ε α c C θ : ℝ}

/-- Divide by the area left for testing defects. At most half of each side was
removed. The two error terms here are the finite-volume error and the exterior charge. -/
private lemma divide_reward {β L d z K E F W X : ℝ} (hb : 0 < β) (hL : 0 < L)
    (hd : 4 * d ≤ L) (hz : 0 ≤ z) (hC : 0 < C) (hK : 0 ≤ K) (hθ : 0 < θ)
    (hf : F ≤ E) (hw : W ≤ 5 * (L ^ 2 * E))
    (h : β * θ * (z * (L - 2 * d) ^ 2) + X ≤ X + C * β * L ^ 2 * F + β * (K * W)) :
    z ≤ 4 * (C + 5 * K) / θ * E := by
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ L / 2) (show L / 2 ≤ L - 2 * d by linarith) 2)
    (show 0 ≤ β * θ * z by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hf (show 0 ≤ C * β * L ^ 2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hw (show 0 ≤ β * K by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
  apply le_of_mul_le_mul_left _ (show 0 < β * L ^ 2 by positivity)
  linarith only [h, h₁, h₂, h₃]

/-- A common prefactor for the intensity and the intensity divided by `ρ`. -/
private lemma normalized {z ρ : ℝ≥0∞} {A B ρ₀ E : ℝ} (hz : z ≠ ⊤) (hA : 0 < A)
    (hr : 0 < ρ₀) (hE : 0 < E) (hρ : ENNReal.ofReal ρ₀ ≤ ρ) (h : z.toReal ≤ A * E)
    (hB : B = max A (A / ρ₀)) :
    z ≤ ENNReal.ofReal (B * E) ∧ z ≤ ENNReal.ofReal (B * E) * ρ := by
  have h₁ : A ≤ B := hB.symm ▸ le_max_left _ _
  have h₂ : A ≤ B * ρ₀ := (div_le_iff₀ hr).mp (by rw [hB]; exact le_max_right _ _)
  have hb := hA.trans_le h₁
  have he : z ≤ ENNReal.ofReal (A * E) := by
    exact (ENNReal.ofReal_toReal hz).symm.le.trans (ENNReal.ofReal_le_ofReal h)
  refine ⟨he.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₁ hE.le)),
    he.trans (le_trans ?_ (mul_le_mul_right hρ _))⟩
  rw [← ENNReal.ofReal_mul (by positivity), mul_right_comm B]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₂ hE.le)

/-- The constants do not depend on the tested spacing. This lets the same argument
handle both the zero-temperature spacing and spacings at reference maxima. -/
theorem uniform_defects (hn : 2 < n) (hm : n < m) (hμ : Gen.e m n < μ₁) (μ₂ : ℝ)
    (hR : 0 < R) (ha : 0 < α) (hc : 0 < c) (hC : 0 < C) (hθ : 0 < θ) :
    ∃ r A b : ℝ, 0 < r ∧ 0 < A ∧ 0 < b ∧ ∀ {β μ L ℓ ε : ℝ},
      b ≤ β → μ ∈ Icc μ₁ μ₂ → Scale α β L → 0 < ℓ → ℓ ≤ 2 * Gen.spacing m n →
      RewardBound m n β μ ℓ R ε θ L
        (Low.lX m n β μ (L - 3) + C * β * L ^ 2 * Real.exp (-c * β)) →
      ∀ P : Measure Config, IsGibbs m n β μ P →
        defectDensity m n ℓ R ε P ≤ ENNReal.ofReal (A * Real.exp (-r * β)) ∧
        defectDensity m n ℓ R ε P ≤ ENNReal.ofReal (A * Real.exp (-r * β)) * density P := by
  let M := max |μ₁| |μ₂|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨K, hK, hsq⟩ := defect_square hn hm hM
  obtain ⟨b₁, hb₁, hρ⟩ := density_lower hn hm hμ
  let d := 2 * R + 1
  obtain ⟨r, b₂, hr, hb₂, hs⟩ := large_scale hn ha hc (4 * d)
  let A := 4 * (C + 5 * K) / θ
  have hA : 0 < A := by unfold A; positivity
  have hsp := Gen.spacing_pos hn hm
  have hρ₀ : 0 < rhoGround m n / 2 := by unfold rhoGround; positivity
  refine ⟨r, max A (A / (rhoGround m n / 2)), max b₁ b₂, hr, hA.trans_le (le_max_left _ _),
    hb₁.trans_le (le_max_left _ _), ?_⟩
  intro β μ L ℓ ε hb hi hL hℓ hℓ' hU P hP
  obtain ⟨hb₁', hb₂'⟩ := max_le_iff.mp hb
  obtain ⟨hL₁, hd, hf, hw⟩ := hs hb₂' hL
  have hb1 := hb₂.trans hb₂'
  have hb0 := hb₁.trans_le hb₁'
  have hd' : R * ℓ / Gen.spacing m n < d := by
    rw [div_lt_iff₀ hsp]
    unfold d
    linarith only [hsp, mul_le_mul_of_nonneg_left hℓ' hR.le]
  have h := hsq hb1 (abs_le_max_abs_abs hi.1 hi.2) hP hℓ hR hθ hd' (by linarith) hU
  have he := (PressureSize.err_bound hn (show 1 ≤ L by linarith)).trans
    (mul_le_mul_of_nonneg_left hw (by norm_num))
  have hz := divide_reward hb0 (by linarith : 0 < L) hd ENNReal.toReal_nonneg hC hK hθ hf he h
  have hfin := Low.GB.density_ne_top hn hm (toLowGibbs hn hm hb0 hP)
    (gibbsStationary _ _ _ _ hn hm hb0 P hP) hb0
  exact normalized (ne_top_of_le_ne_top hfin (defect_le_density m n ℓ R ε P))
    hA hρ₀ (Real.exp_pos _) (hρ β hb₁' μ hi.1 P hP) hz rfl

/-- The finite comparison at the zero-temperature spacing suffices for both
upper bounds in the original statement. -/
theorem defectUpper (h : FiniteDefectUpper) : DefectUpper := by
  intro m n hn hm μ₁ μ₂ hμ hi R ε hR hε
  obtain ⟨α, c, C, θ, β₀, ha, hc, hC, hθ, hb, hbox⟩ :=
    h m n hn hm μ₁ μ₂ hμ hi R ε hR hε
  obtain ⟨r, A, b, hr, hA, _, hu⟩ := uniform_defects hn hm hμ μ₂ hR ha hc hC hθ
  refine ⟨r, A, max β₀ b, hr, hA, hb.trans_le (le_max_left _ _), ?_⟩
  intro β hβ t ht hI
  obtain ⟨L, hL, hU⟩ := hbox β ((le_max_left _ _).trans hβ)
  obtain ⟨hl, hl'⟩ := spacing_bounds hn hm (show 1 / 2 ≤ t by linarith)
  exact hu ((le_max_right _ _).trans hβ) hI hL hl hl' (hU _ hI t ht rfl)

end LJ.Exp.Comparison
