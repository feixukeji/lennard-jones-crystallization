import LJExp.Finite.CoreReduction
import LJExp.Finite.VolumeRatio

/-!
# Sufficient geometric hypotheses with no temperature variable

`δ` may be arbitrarily small, but must be independent of the length and
the volume. The reduction chooses both exponential cutoffs afterwards.
Only `s E < 1` is required, where `s` is `1 + log u` or its square.
-/

open MeasureTheory Set
open scoped Real

namespace LJ.Exp.Finite

open Low (Site)

variable {N : ℕ} {β θ θ₀ A D E c L s u δ q : ℝ} {Λ : Set Plane}
  {U H : (Fin N → Plane) → ℝ}

private lemma rescale_levels (h : TwoTemps β θ₀ A E c Λ U H) (ht : θ ≤ θ₀) (hθ : 0 < θ)
    (hL : 0 < L) (hD : 0 < D) (hs : 0 < s) (hq : 1 ≤ q)
    (hl : L ≤ q * δ) (hb : q * s ≤ β) (he : E < 1 / β)
    (hv : s * E < 1 → BandVolumes θ δ D s E c Λ U H) : Core β θ L (2 * D) E c Λ U H := by
  have h0 := zero_lt_one.trans_le hq
  have h1 := le_mul_of_one_le_left hs.le hq
  have h2 := h.he
  have hh := h.levels_of_band ht hs hD (hv (by
    have := (lt_div_iff₀ h.hb).mp he
    linarith [mul_le_mul_of_nonneg_right (h1.trans hb) h2]))
  refine h.core_of_levels ht hθ.le hL.le (mul_pos h0 hs) hb hD.le ?_
  intro r hr hr'
  have hr'' : r ≤ δ * N / s := by
    refine hr'.trans ((div_le_div_iff₀ (by positivity) hs).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ N * s by positivity)]
  refine (hh r hr hr'').trans (mul_le_mul_left ?_ _)
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by gcongr))

private lemma scales (hL : 0 < L) (hd : 0 < δ) :
    ∃ q α β₀ : ℝ, 1 ≤ q ∧ L ≤ q * δ ∧ 0 < α ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ u : ℝ, 1 ≤ u →
    (u ≤ cap α β → q * (1 + Real.log u) ≤ β) ∧
    (u ≤ cap α √β → q * (1 + Real.log u) ^ 2 ≤ β) := by
  let q := 1 + L / δ
  have hq : 1 ≤ q := by unfold q; exact le_add_of_nonneg_right (by positivity)
  have hq0 := zero_lt_one.trans_le hq
  have hL' : L ≤ q * δ := by rw [← div_le_iff₀ hd]; unfold q; linarith
  refine ⟨q, 1 / (2 * q), 4 * q ^ 2, hq, hL', by positivity, by positivity, fun β hb u hu => ?_⟩
  have hb0 := lt_of_lt_of_le (by positivity : 0 < 4 * q ^ 2) hb
  have hlog := Real.log_nonneg hu
  have h1 (v : ℝ) (h : u ≤ cap (1 / (2 * q)) v) (hv : 2 * q ≤ v) :
      q * (1 + Real.log u) ≤ v := by
    have hx := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hu)).mpr
      (h.trans (Nat.floor_le (Real.exp_pos _).le))
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hx
    linarith
  refine ⟨fun h => h1 β h (by nlinarith), fun h => ?_⟩
  have h2 := h1 _ h (Real.le_sqrt_of_sq_le (by linarith))
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [mul_pow, Real.sq_sqrt hb0.le] at h3
  exact (mul_le_mul_of_nonneg_right (show q ≤ q ^ 2 by nlinarith) (sq_nonneg _)).trans h3

def HardLevels : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ k τ : ℝ, 0 < k → 0 < τ → τ ≤ 1 / 50 →
    ∀ θ₀ : ℝ, 0 < θ₀ → ∃ θ δ D : ℝ, 0 < θ ∧ θ ≤ θ₀ ∧ 0 < δ ∧ 0 < D ∧
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N → ∀ Λ : Set Plane, Local.HardBox ρ k N Λ →
    ∀ u : ℝ, 1 ≤ u → u ≤ √N → (1 + Real.log u) * bn n u < 1 →
      BandVolumes θ δ D (1 + Real.log u) (bn n u) (N * Gen.e m n) Λ
        (N := N) (Gen.energy m n) (wallHex m n τ)

def PeriodicLevels : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 50 →
    ∀ θ₀ : ℝ, 0 < θ₀ → ∃ θ δ D : ℝ, 0 < θ ∧ θ ≤ θ₀ ∧ 0 < δ ∧ 0 < D ∧
    ∀ N : ℕ, 1 ≤ N → ∀ b₁ b₂ : Site, (Low.dt b₁ b₂).natAbs = N →
    ∀ u : ℝ, 1 ≤ u → u ≤ max 1 (wPer m n b₁ b₂) → (1 + Real.log u) * bn n u < 1 →
      BandVolumes θ δ D (1 + Real.log u) (bn n u) (N * Gen.e m n) (perDom m n b₁ b₂)
        (N := N) (perE m n b₁ b₂) (torusHex m n τ b₁ b₂)

def FrozenLevels : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ tp τ : ℝ, 1 < tp → 0 < τ → τ ≤ 1 / 50 →
    ∀ θ₀ : ℝ, 0 < θ₀ → ∃ θ δ D : ℝ, 0 < θ ∧ θ ≤ θ₀ ∧ 0 < δ ∧ 0 < D ∧
    ∀ t ∈ Icc 1 tp, ∀ S : Finset Site, S.Nonempty →
    ∀ Λ : Set Plane, MeasurableSet Λ → Local.FrozenBox (ell m n t) S Λ →
    ∀ u : ℝ, 1 ≤ u →
      let ℓ := ell m n t
      let E := bn n u + u ^ 2 * bdry S / S.card
      let test := fun s e => s * e < 1 → BandVolumes θ δ D s e (frozenRef m n ℓ S) Λ
        (N := S.card) (frozenE m n ℓ S) (frozenHex ℓ τ S)
      test (1 + Real.log u) (E + hLam ℓ S Λ / S.card) ∧ test ((1 + Real.log u) ^ 2) E

theorem hardCore_of_levels (hv : HardLevels) : HardCore := by
  intro m n hn hm k τ hk ht ht' θ₀ L hθ₀ hL
  obtain ⟨θ₁, A, β₁, ht1, -, -, hall⟩ := hard_comparison hn hm hk ht ht'
  obtain ⟨θ, δ, D, hθ, hθ', hd, hD, hh⟩ :=
    hv m n hn hm k τ hk ht ht' _ (lt_min hθ₀ ht1)
  obtain ⟨q, α, β₀, hq, hl, ha, hb, hs⟩ := scales hL hd
  refine ⟨α, θ, 2 * D, max β₀ β₁, ha, hθ, hθ'.trans (min_le_left _ _), by positivity, by positivity,
    fun β hβ ρ hρ hρ' N hN Λ hΛ => ?_⟩
  intro E he
  obtain ⟨hb1, hb2⟩ := max_le_iff.mp hβ
  let u := min (cap α β) √N
  have hu : 1 ≤ u := le_min (one_le_cap ha (hb.trans_le hb1))
    (Real.one_le_sqrt.mpr (by exact_mod_cast hN))
  have := Real.log_nonneg hu
  exact rescale_levels (hall β hb2 ρ hρ hρ' N hN Λ hΛ u hu (min_le_right _ _))
    (hθ'.trans (min_le_right _ _)) hθ hL hD (by positivity) hq hl
    ((hs β hb1 u hu).1 (min_le_left _ _)) he (hh ρ hρ hρ' N hN Λ hΛ u hu (min_le_right _ _))

theorem periodicCore_of_levels (hv : PeriodicLevels) : PeriodicCore := by
  intro m n hn hm τ ht ht' θ₀ L hθ₀ hL
  obtain ⟨θ₁, A, β₁, ht1, -, -, hall⟩ := periodic_comparison hn hm ht ht'
  obtain ⟨θ, δ, D, hθ, hθ', hd, hD, hh⟩ := hv m n hn hm τ ht ht' _ (lt_min hθ₀ ht1)
  obtain ⟨q, α, β₀, hq, hl, ha, hb, hs⟩ := scales hL hd
  refine ⟨α, θ, 2 * D, max β₀ β₁, ha, hθ, hθ'.trans (min_le_left _ _), by positivity, by positivity,
    fun β hβ N hN b₁ b₂ hdet => ?_⟩
  intro E he
  obtain ⟨hb1, hb2⟩ := max_le_iff.mp hβ
  let u := min (cap α β) (max 1 (wPer m n b₁ b₂))
  have hu : 1 ≤ u := le_min (one_le_cap ha (hb.trans_le hb1)) (le_max_left _ _)
  have := Real.log_nonneg hu
  exact rescale_levels (hall β hb2 N hN b₁ b₂ hdet u hu (min_le_right _ _))
    (hθ'.trans (min_le_right _ _)) hθ hL hD (by positivity) hq hl
    ((hs β hb1 u hu).1 (min_le_left _ _)) he (hh N hN b₁ b₂ hdet u hu (min_le_right _ _))

theorem frozenCore_of_levels (hv : FrozenLevels) : FrozenCore := by
  intro m n hn hm tp τ htp ht ht' θ₀ L hθ₀ hL
  have ha0 := ell_pos hn hm (show 0 < tp by linarith)
  obtain ⟨θ₁, A, β₁, ht1, -, -, hall⟩ := frozen_comparison hn hm ha0 ht ht'
  obtain ⟨θ, δ, D, hθ, hθ', hd, hD, hh⟩ := hv m n hn hm tp τ htp ht ht' _ (lt_min hθ₀ ht1)
  obtain ⟨q, α, β₀, hq, hl, ha, hb, hs⟩ := scales hL hd
  refine ⟨α, α, θ, 2 * D, max β₀ β₁, ha, ha, hθ, hθ'.trans (min_le_left _ _), by positivity, by positivity,
    fun β hβ t htr S hS Λ hmΛ hΛ u hu => ?_⟩
  obtain ⟨hb1, hb2⟩ := max_le_iff.mp hβ
  have hℓ : ell m n tp ≤ ell m n t := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith [htr.1]) htr.2 (neg_nonpos.mpr (by positivity)))
    (Gen.spacing_pos hn hm).le
  have h1 := hall β hb2 _ hℓ (ell_le hn hm htr.1) S hS Λ hmΛ hΛ
  have h2 := hh t htr S hS Λ hmΛ hΛ u hu
  have h3 := hs β hb1 u hu
  have h4 := Real.log_nonneg hu
  have h5 := bn_pos n hu
  constructor
  · intro hcap he
    exact rescale_levels (h1 _ (by positivity)) (hθ'.trans (min_le_right _ _)) hθ hL hD
      (by positivity) hq hl (h3.1 hcap) he h2.1
  · intro hcap he
    exact rescale_levels (h1 _ (by positivity)) (hθ'.trans (min_le_right _ _)) hθ hL hD
      (by positivity) hq hl (h3.2 hcap) he h2.2

end LJ.Exp.Finite
