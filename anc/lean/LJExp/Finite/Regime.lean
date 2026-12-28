import LJExp.Finite.Reduction

/-!
# Explicit ranges of validity of the geometric estimates

The cutoff below is the inverse of `bn` at the thermal error. In particular
at the borderline exponent `n = 3` it equals `β` exactly. In these ranges the
original geometric bounds hold with no extra term and arbitrary positive
exponential cutoff parameters.
-/

open MeasureTheory Set

namespace LJ.Exp.Finite

open Low (Site)

variable {n β : ℝ}

noncomputable def radius (n β : ℝ) : ℝ :=
  if n < 3 then (thermal β)⁻¹ ^ (1 / (n - 2)) else if n = 3 then β else (thermal β)⁻¹

lemma radius_spec (hn : 2 < n) (hb : 1 ≤ β) :
    1 ≤ radius n β ∧ bn n (radius n β) = thermal β := by
  have ht := thermal_pos hb
  have hi := (one_le_inv₀ ht).mpr (thermal_le_one hb)
  rcases lt_trichotomy n 3 with h | rfl | h
  · have hn' : 0 < n - 2 := by linarith
    rw [radius, ite_eq_left h, bn, ite_eq_left h, ← Real.rpow_mul (by positivity),
      show 1 / (n - 2) * (2 - n) = -1 by field_simp; ring, Real.rpow_neg_one, inv_inv]
    exact ⟨Real.one_le_rpow hi (by positivity), rfl⟩
  · simp [radius, bn, thermal, hb]
  · simp [radius, bn, h.not_gt, h.ne', hi]

lemma thermal_le_bn_iff (hn : 2 < n) (hb : 1 ≤ β) {u : ℝ} (hu : 1 ≤ u) :
    thermal β ≤ bn n u ↔ u ≤ radius n β := by
  obtain ⟨hr, he⟩ := radius_spec hn hb
  rw [← he]
  refine ⟨fun h => ?_, fun h => bn_antitone hn hu h⟩
  by_contra! hlt
  have hr0 : 0 < radius n β := by linarith
  have hu0 : 0 < u := by linarith
  unfold bn at h
  split_ifs at h
  · exact (Real.rpow_lt_rpow_of_neg hr0 hlt (by linarith : 2 - n < 0)).not_ge h
  · have hr' : 1 < u / radius n β := (one_lt_div hr0).mpr hlt
    have hlog := Real.log_lt_sub_one_of_pos (by positivity : 0 < u / radius n β) hr'.ne'
    rw [Real.log_div hu0.ne' hr0.ne', lt_sub_iff_add_lt, lt_div_iff₀ hr0] at hlog
    rw [div_le_div_iff₀ hr0 hu0] at h
    nlinarith [mul_le_mul_of_nonneg_right hlt.le (Real.log_nonneg hr)]
  · exact (one_div_lt_one_div_of_lt hr0 hlt).not_ge h

lemma frozen_range (hn : 2 < n) (hb : 1 ≤ β) {S : Finset Site} (hS : S.Nonempty)
    (hs : thermal β * S.card ≤ radius n β ^ 2 * bdry S) {u : ℝ} (hu : 1 ≤ u) :
    thermal β ≤ bn n u + u ^ 2 * bdry S / S.card := by
  rcases le_total u (radius n β) with h | h
  · exact ((thermal_le_bn_iff hn hb hu).mpr h).trans (le_add_of_nonneg_right (by positivity))
  · have hN : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
    refine le_add_of_nonneg_of_le (bn_pos n hu).le ((le_div_iff₀ hN).mpr (hs.trans ?_))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (zero_le_one.trans (radius_spec hn hb).1) h 2) (Nat.cast_nonneg _)

/-- Both frozen estimates with all `u ≥ 1` in the stated size range; even the
first bound uses no `hLam` term. -/
theorem frozen_size {m tp R ε : ℝ} (hn : 2 < n) (hm : n < m)
    (htp : 1 < tp) (hR : 0 < R) (hε : 0 < ε) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ t ∈ Icc 1 tp, ∀ S : Finset Site, S.Nonempty →
    thermal β * S.card ≤ radius n β ^ 2 * bdry S →
    ∀ Λ : Set Plane, MeasurableSet Λ → Local.FrozenBox (ell m n t) S Λ →
    ∀ u : ℝ, 1 ≤ u →
      canonMean β Λ (N := S.card) (frozenE m n (ell m n t) S)
        (frozenDef m n (ell m n t) R ε S) ≤ C * (bn n u + u ^ 2 * bdry S / S.card) := by
  obtain ⟨C, β₀, hC, hb, h⟩ := frozen_uniform hn hm htp hR hε
  exact ⟨C, β₀, hC, hb, fun β hβ t ht S hS hs Λ hmΛ hΛ _ hu =>
    (h β hβ t ht S hS Λ hmΛ hΛ).trans
      (mul_le_mul_of_nonneg_left (frozen_range hn (hb.trans hβ) hS hs hu) hC.le)⟩

theorem hard_size {m k R ε : ℝ} (hn : 2 < n) (hm : n < m)
    (hk : 0 < k) (hR : 0 < R) (hε : 0 < ε) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N → √N ≤ radius n β →
    ∀ Λ : Set Plane, Local.HardBox ρ k N Λ → ∀ α : ℝ, 0 < α →
      canonMean β Λ (N := N) (Gen.energy m n)
        (fun x => (Gen.nDefective (Gen.spacing m n) R ε x : ℝ) / N) ≤
        C * bn n (min (⌊Real.exp (α * β)⌋₊ : ℝ) √N) := by
  obtain ⟨C, β₀, hC, hb, h⟩ := hard_geometric hn hm hk hR hε
  refine ⟨C, max 1 β₀, hC, le_max_left _ _, fun β hβ ρ hρ hρ' N hN hs Λ hΛ α hα =>
    h β ((le_max_right _ _).trans hβ) ρ hρ hρ' N hN Λ hΛ α hα ?_⟩
  have h1 := (le_max_left _ _).trans hβ
  have hu := le_min (one_le_cap hα (zero_lt_one.trans_le h1))
    (Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ N by exact_mod_cast hN))
  exact (thermal_le_bn_iff hn h1 hu).mpr ((min_le_right _ _).trans hs)

theorem periodic_size {m R ε : ℝ} (hn : 2 < n) (hm : n < m) (hR : 0 < R) (hε : 0 < ε) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ N : ℕ, 1 ≤ N → ∀ b₁ b₂ : Site, (b₁.1 * b₂.2 - b₁.2 * b₂.1).natAbs = N →
    wPer m n b₁ b₂ ≤ radius n β → ∀ α : ℝ, 0 < α →
      canonMean β (perDom m n b₁ b₂) (N := N) (perE m n b₁ b₂)
        (fun x => (Nat.card {i : Fin N // ¬ Gen.Regular (Gen.spacing m n) R ε
          (lift m n b₁ b₂ x) (i, 0)} : ℝ) / N) ≤
        C * bn n (min (⌊Real.exp (α * β)⌋₊ : ℝ) (max 1 (wPer m n b₁ b₂))) := by
  obtain ⟨C, β₀, hC, hb, h⟩ := periodic_uniform hn hm hR hε
  refine ⟨C, β₀, hC, hb, fun β hβ N hN b₁ b₂ hd hw α hα =>
    (h β hβ N hN b₁ b₂ hd).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  have h1 := hb.trans hβ
  have hu := le_min (one_le_cap hα (zero_lt_one.trans_le h1)) (le_max_left 1 (wPer m n b₁ b₂))
  exact (thermal_le_bn_iff hn h1 hu).mpr ((min_le_right _ _).trans
    (max_le (radius_spec hn h1).1 hw))

end LJ.Exp.Finite
