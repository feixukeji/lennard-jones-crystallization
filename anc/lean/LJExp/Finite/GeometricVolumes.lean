import LJExp.Finite.Comparisons
import LJExp.Finite.VolumeRatio

/-!
# Uniform sublevel volume ratios in the three boundary problems

The result compares the full rewarded sublevel to the ordinary one,
including at levels below the first defect. Both sets are measured with
the same labels and container. The prefactor is `exp (C N)`. The stronger
volume ratio in `BandVolumes` is unnecessary for `Finite.canonical_all`.
-/

open MeasureTheory Set
open scoped Real

namespace LJ.Exp.Finite

open Low (Site)
open LowStatement (confs)

variable {N : ℕ} {m n k τ a θ₀ β₀ A E c : ℝ} {Λ : Set Plane}
  {U H : (Fin N → Plane) → ℝ}

def VolumeControl (θ₀ δ C E c : ℝ) (Λ : Set Plane) {N : ℕ} (U H : (Fin N → Plane) → ℝ) : Prop :=
  let μ := (volume : Measure (Fin N → Plane)).restrict (confs Λ N)
  ∀ θ : ℝ, θ ≤ θ₀ → ∀ r : ℝ, r ≤ δ * N →
    μ {x | U x - c - θ * H x ≤ r} ≤
      ENNReal.ofReal (Real.exp (C * N)) * μ {x | U x - c ≤ r + C * N * E}

noncomputable def volumeConst (A : ℝ) := (4 * A + 2) + 2 * A * (1 + (4 * A + 2)) + 1

lemma control_of_temps (hA : 0 < A) (hb : 0 < β₀) (hN : 1 ≤ N)
    (h : ∀ β : ℝ, β₀ ≤ β → TwoTemps β θ₀ A E c Λ U H) :
    VolumeControl θ₀ ((4 * A + 2) / β₀) (volumeConst A) E c Λ U H := by
  intro θ ht r hr
  have he := (h β₀ le_rfl).he
  have h1 : 4 * A + 2 ≤ volumeConst A := by unfold volumeConst; nlinarith
  refine (volume_ratio_uniform hA hb hN h ht hr).trans (mul_le_mul_right (measure_mono ?_) _)
  intro x hx
  exact le_trans hx (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) he))

theorem hard_volumes (hn : 2 < n) (hm : n < m) (hk : 0 < k)
    (ht : 0 < τ) (ht' : τ ≤ 1 / 50) :
    ∃ θ₀ δ C : ℝ, 0 < θ₀ ∧ 0 < δ ∧ 0 < C ∧
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N →
    ∀ Λ : Set Plane, Local.HardBox ρ k N Λ →
      VolumeControl θ₀ δ C (bn n √N) (N * Gen.e m n) Λ
        (N := N) (Gen.energy m n) (wallHex m n τ) := by
  obtain ⟨θ₀, A, β₀, hθ, hA, hb, h⟩ := hard_comparison hn hm hk ht ht'
  have hb0 := zero_lt_one.trans_le hb
  refine ⟨θ₀, (4 * A + 2) / β₀, volumeConst A, hθ, by positivity, by unfold volumeConst; positivity,
    fun ρ hρ hd N hN Λ hΛ => control_of_temps hA hb0 hN fun β hβ => ?_⟩
  exact h β hβ ρ hρ hd N hN Λ hΛ _ (Real.one_le_sqrt.mpr (by exact_mod_cast hN)) le_rfl

theorem periodic_volumes (hn : 2 < n) (hm : n < m) (ht : 0 < τ) (ht' : τ ≤ 1 / 50) :
    ∃ θ₀ δ C : ℝ, 0 < θ₀ ∧ 0 < δ ∧ 0 < C ∧
    ∀ N : ℕ, 1 ≤ N → ∀ b₁ b₂ : Site, (Low.dt b₁ b₂).natAbs = N →
      VolumeControl θ₀ δ C (bn n (max 1 (wPer m n b₁ b₂))) (N * Gen.e m n)
        (perDom m n b₁ b₂) (N := N) (perE m n b₁ b₂) (torusHex m n τ b₁ b₂) := by
  obtain ⟨θ₀, A, β₀, hθ, hA, hb, h⟩ := periodic_comparison hn hm ht ht'
  have hb0 : 0 < β₀ := by linarith [Gen.spacing_pos hn hm]
  exact ⟨θ₀, (4 * A + 2) / β₀, volumeConst A, hθ, by positivity, by unfold volumeConst; positivity,
    fun N hN b₁ b₂ hd => control_of_temps hA hb0 hN fun β hβ =>
      h β hβ N hN b₁ b₂ hd _ (le_max_left _ _) le_rfl⟩

/-- In the frozen case both volumes are evaluated at exactly the same
energy threshold, with no boundary term. -/
theorem frozen_volumes (hn : 2 < n) (hm : n < m) (ha : 0 < a)
    (ht : 0 < τ) (ht' : τ ≤ 1 / 50) :
    ∃ θ₀ δ C : ℝ, 0 < θ₀ ∧ 0 < δ ∧ 0 < C ∧
    ∀ ℓ : ℝ, a ≤ ℓ → ℓ ≤ Gen.spacing m n → ∀ S : Finset Site, S.Nonempty →
    ∀ Λ : Set Plane, MeasurableSet Λ → Local.FrozenBox ℓ S Λ →
      VolumeControl θ₀ δ C 0 (frozenRef m n ℓ S) Λ
        (N := S.card) (frozenE m n ℓ S) (frozenHex ℓ τ S) := by
  obtain ⟨θ₀, A, β₀, hθ, hA, hb, h⟩ := frozen_comparison hn hm ha ht ht'
  have hb0 := zero_lt_one.trans_le hb
  exact ⟨θ₀, (4 * A + 2) / β₀, volumeConst A, hθ, by positivity, by unfold volumeConst; positivity,
    fun ℓ hℓ hle S hS Λ hmΛ hΛ => control_of_temps hA hb0 (Finset.card_pos.mpr hS)
      fun β hβ => h β hβ ℓ hℓ hle S hS Λ hmΛ hΛ 0 le_rfl⟩

end LJ.Exp.Finite
