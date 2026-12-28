import LJExp.Reference.Pressure

/-!
# Pressure and defects at both choices of spacing

The estimates in `reference_linear` are unconditional. The exponential
lower bounds hold at every tested spacing. The upper estimates here and
the pressure comparison have error `C/β`.
-/

open MeasureTheory Set
open scoped ENNReal
namespace LJ.Exp
open LJ LJ.Local Comparison Reference

variable {m n tp R ε : ℝ} {χ : ℝ → ℝ}

theorem reference_linear (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∀ μ₁ μ₂ : ℝ, Gen.e m n < μ₁ → μ₁ ≤ μ₂ → μ₂ < muT m n tp →
      ∀ R ε : ℝ, 0 < R → 0 < ε →
      ∃ c C b : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ b ∧ ∀ β : ℝ, b ≤ β →
      ∀ μ ∈ Icc μ₁ μ₂,
        (∃ t ∈ Icc (1 - η) tp, IsMaxOn (refBranch m n χ κ β μ) (Icc (1 - η) tp) t) ∧
        |LowStatement.pressure m n β μ - pRef m n χ κ η tp β μ| ≤ C / β ∧
        ∀ s : ℝ, Tested m n χ κ η tp β μ s → ∀ P : Measure Config, IsGibbs m n β μ P →
          ENNReal.ofReal (c * Real.exp (-C * β)) ≤ defectDensity m n (ell m n s) R ε P ∧
          defectDensity m n (ell m n s) R ε P ≤ ENNReal.ofReal (C / β) ∧
          ENNReal.ofReal (c * Real.exp (-C * β)) * density P ≤ defectDensity m n (ell m n s) R ε P ∧
          defectDensity m n (ell m n s) R ε P ≤ ENNReal.ofReal (C / β) * density P := by
  obtain ⟨k₁, hk₁, h₁⟩ := maxima hn hm hχ htp
  obtain ⟨k₂, hk₂, h₂⟩ := vibration hn hm hχ htp
  refine ⟨min k₁ k₂, lt_min hk₁ hk₂, ?_⟩
  intro κ hk hk'
  obtain ⟨e₁, he₁, he₁', h₃⟩ := h₁ κ hk (hk'.trans (min_le_left _ _))
  obtain ⟨e₂, he₂, h₄⟩ := h₂ κ hk (hk'.trans (min_le_right _ _))
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  intro η he he' μ₁ μ₂ hμ hi ht R ε hR hε
  have hη := he'.trans (min_le_left _ _)
  obtain ⟨D, hD, hmax⟩ := h₃ η he hη μ₁ hμ
  obtain ⟨ε', b₁, heps, hb₁, htr⟩ := transfer hn hm hR hε hD
  obtain ⟨K, b₂, hK, _, hd⟩ := defect_linear hn hm hμ hi
    (show 0 < 2 * R by positivity) heps
  obtain ⟨J, b₃, hJ, _, hp⟩ := pressure_center hn hm hμ hi
  obtain ⟨c, A, b₄, hc, _, _, hl⟩ := defectLower m n hn hm μ₁ μ₂ hμ hi R ε hR hε
  let C := max (J + D) (max K A)
  have hC : J + D ≤ C := le_max_left _ _
  have hK' : K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hA : A ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c, C, max (max b₁ b₂) (max b₃ b₄), hc, hK.trans_le hK',
    hb₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro β hβ μ hI
  obtain ⟨⟨hb, hβ₂⟩, hβ₃, hβ₄⟩ := (and_congr max_le_iff max_le_iff).mp (max_le_iff.mp hβ)
  have hβ₁ := hb₁.trans hb
  have hb₀ := zero_lt_one.trans_le hβ₁
  obtain ⟨t, ⟨ht', rfl⟩, -⟩ := exists_unique_t hn hm (hμ.trans_le hI.1)
  have hM := hmax β hβ₁ t ht' hI.1 (hI.2.trans ht.le)
  refine ⟨(h₄ η he (he'.trans (min_le_right _ _)) β hb₀).2 _,
    (compared hb₀ (hp β hβ₃ t ht' hI) hM.1).trans (div_le_div_of_nonneg_right hC hb₀.le), ?_⟩
  intro s hs P hP
  have hη' := hη.trans he₁'
  have hle : defectDensity m n (ell m n s) R ε P ≤
      defectDensity m n (ell m n t) (2 * R) ε' P :=
    lintegral_mono fun _ => measure_mono fun _ h =>
      ⟨h.1, htr hη' hb ht' hM hs h.2⟩
  obtain ⟨hℓ, hℓ'⟩ := spacing_bounds hn hm (hs.half_le hη')
  obtain ⟨hl₁, hl₂⟩ := hl β hβ₄ _ hI P hP _ hℓ hℓ'
  obtain ⟨hu₁, hu₂⟩ := hd β hβ₂ t ht' hI P hP
  have low := ENNReal.ofReal_le_ofReal (weaken hb₀.le hc.le hA (le_refl c))
  have high := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hK' hb₀.le)
  exact ⟨low.trans hl₁, hle.trans (hu₁.trans high), (mul_le_mul_left low _).trans hl₂,
    hle.trans (hu₂.trans (mul_le_mul_left high _))⟩

end LJ.Exp
