import LJExp.Vibration.Main
import LJExp.Comparison.Main

/-! # Reduction of Theorem 1.8 to just the two finite-square estimates

The vibrational limit and the maximum in `Comparison.FiniteExponentialBounds`
are now theorems. Intersect the two admissible cutoff ranges before choosing
the chemical potential interval, as in the order of quantifiers in the paper.
-/

open Set

namespace LJ.Exp.Vibration

open LJ Comparison

/-- The remaining finite-volume estimates: an eroded free lower bound and the
rewarded upper bound at all tested spacings. -/
def ReferenceBoxes : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ χ : ℝ → ℝ, IsCutoff χ → ∀ tp : ℝ, 1 < tp →
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∀ μ₁ μ₂ : ℝ, Gen.e m n < μ₁ → μ₁ ≤ μ₂ → μ₂ < muT m n tp →
          ∀ R ε : ℝ, 0 < R → 0 < ε →
            ∃ α c C θ β₀ : ℝ, 0 < α ∧ 0 < c ∧ 0 < C ∧ 0 < θ ∧ 0 < β₀ ∧
              ∀ β : ℝ, β₀ ≤ β → ∃ L : ℝ, Scale α β L ∧ ∀ μ ∈ Icc μ₁ μ₂,
                ReferenceBox m n χ κ η tp R ε c C θ β μ L

theorem exponentialBounds_of_boxes (h : ReferenceBoxes) : ExponentialBounds := by
  apply Comparison.exponentialBounds
  intro m n hn hm χ hχ tp htp
  obtain ⟨k₁, hk₁, h₁⟩ := h m n hn hm χ hχ tp htp
  obtain ⟨k₂, hk₂, h₂⟩ := vibration hn hm hχ htp
  refine ⟨min k₁ k₂, lt_min hk₁ hk₂, ?_⟩
  intro κ hk hk'
  obtain ⟨e₁, he₁, hbox⟩ := h₁ κ hk (hk'.trans (min_le_left _ _))
  obtain ⟨e₂, he₂, hlim⟩ := h₂ κ hk (hk'.trans (min_le_right _ _))
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  intro η he he' μ₁ μ₂ hμ hI ht R ε hR hε
  obtain ⟨α, c, C, θ, β₀, ha, hc, hC, hθ, hb, hv⟩ :=
    hbox η he (he'.trans (min_le_left _ _)) μ₁ μ₂ hμ hI ht R ε hR hε
  refine ⟨α, c, C, θ, β₀, ha, hc, hC, hθ, hb, fun β hβ => ?_⟩
  obtain ⟨L, hL, hU⟩ := hv β hβ
  obtain ⟨hconv, hmax⟩ := hlim η he (he'.trans (min_le_right _ _)) β (hb.trans_le hβ)
  exact ⟨hconv, L, hL, fun μ hi => ⟨Or.inl (hmax μ), hU μ hi⟩⟩

end LJ.Exp.Vibration
