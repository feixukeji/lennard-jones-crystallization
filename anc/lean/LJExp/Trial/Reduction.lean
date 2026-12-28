import LJExp.Trial.Main
import LJExp.Vibration.Reduction

/-! # Combining the trial estimate with a rewarded upper estimate

Only the upper estimate chooses the square and the reward. Apply the trial
estimate at that same side and weaken the two error terms to common constants.
-/

open Set
open scoped ENNReal
namespace LJ.Exp.Trial
open LJ Comparison

private lemma cost_mono {β c C c' C' : ℝ} (hb : 0 ≤ β) (hC : 0 ≤ C)
    (hc : c' ≤ c) (h : C ≤ C') (L : ℝ) :
    C * β * L ^ 2 * Real.exp (-c * β) ≤ C' * β * L ^ 2 * Real.exp (-c' * β) := by
  have h₁ := weaken hb hC hc h
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ β * L ^ 2 by positivity)]

/-- The upper field alone suffices. The trial period does not constrain `α`. -/
theorem exponentialBounds_of_upper
    (upper : ∀ m n : ℝ, 2 < n → n < m → ∀ χ : ℝ → ℝ, IsCutoff χ → ∀ tp : ℝ, 1 < tp →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
          ∀ μ₁ μ₂ : ℝ, Gen.e m n < μ₁ → μ₁ ≤ μ₂ → μ₂ < muT m n tp →
            ∀ R ε : ℝ, 0 < R → 0 < ε →
              ∃ α c C θ β₀ : ℝ, 0 < α ∧ 0 < c ∧ 0 < C ∧ 0 < θ ∧ 0 < β₀ ∧
                ∀ β : ℝ, β₀ ≤ β → ∃ L : ℝ, Scale α β L ∧ ∀ μ ∈ Icc μ₁ μ₂,
                  ∀ t : ℝ, Tested m n χ κ η tp β μ t →
                    RewardBound m n β μ (ell m n t) R ε θ L
                      (β * pRef m n χ κ η tp β μ * L ^ 2 + C * β * L ^ 2 * Real.exp (-c * β))) :
    ExponentialBounds := by
  apply Vibration.exponentialBounds_of_boxes
  intro m n hn hm χ hχ tp htp
  obtain ⟨k₁,hk₁,h₁⟩ := upper m n hn hm χ hχ tp htp
  obtain ⟨k₂,hk₂,h₂⟩ := trial_square_lower hn hm hχ htp
  refine ⟨min k₁ k₂,lt_min hk₁ hk₂,?_⟩
  intro κ hk hk'
  obtain ⟨e₁,he₁,h₃⟩ := h₁ κ hk (hk'.trans (min_le_left _ _))
  obtain ⟨e₂,he₂,h₄⟩ := h₂ κ hk (hk'.trans (min_le_right _ _))
  refine ⟨min e₁ e₂,lt_min he₁ he₂,?_⟩
  intro η he he' μ₁ μ₂ hμ hi ht R ε hR hε
  obtain ⟨α,c,C,θ,b,ha,hc,hC,hθ,hb,hU⟩ :=
    h₃ η he (he'.trans (min_le_left _ _)) μ₁ μ₂ hμ hi ht R ε hR hε
  obtain ⟨d,D,a,hd,hD,hab,hL⟩ := h₄ η he (he'.trans (min_le_right _ _)) μ₁ μ₂ α ha
  refine ⟨α,min c d,max C D,θ,max b a,ha,lt_min hc hd,hC.trans_le (le_max_left _ _),
    hθ,hb.trans_le (le_max_left _ _),?_⟩
  intro β hβ
  obtain ⟨hb₁,hb₂⟩ := max_le_iff.mp hβ
  have hb' := (hab.trans_le hb₂).le
  obtain ⟨L,hs,h⟩ := hU β hb₁
  refine ⟨L,hs,fun μ hI => ⟨?_,?_⟩⟩
  · exact (sub_le_sub_left (cost_mono hb' hD.le (min_le_right _ _) (le_max_right _ _) L) _).trans
      (hL β hb₂ L hs μ hI)
  · intro t htest
    exact (h μ hI t htest).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (sub_le_sub (add_le_add le_rfl
        (cost_mono hb' hC.le (min_le_left _ _) (le_max_left _ _) L)) le_rfl)))

end LJ.Exp.Trial
