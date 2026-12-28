import LJExp.Finite.Linear

/-!
# Geometric ranges after cancellation of the logarithms

At `n = 3` the explicit length `β (1 + log β)` is a lower bound on
the inverse of `bn` at `1 / β`. For frozen sites a projection estimate
gives a size range independent of the shape and of the container.
-/

open MeasureTheory Set
open scoped Real

namespace LJ.Exp.Finite

open Low (Site)

variable {m n β k tp R ε : ℝ} {S : Finset Site}

noncomputable def linearRadius (n β : ℝ) : ℝ :=
  if n < 3 then β ^ (1 / (n - 2)) else if n = 3 then β * (1 + Real.log β) else β

lemma linearRadius_spec (hn : 2 < n) (hb : 1 ≤ β) :
    1 ≤ linearRadius n β ∧ 1 / β ≤ bn n (linearRadius n β) := by
  have h0 := zero_lt_one.trans_le hb
  rcases lt_trichotomy n 3 with h | rfl | h
  · have hn' : 0 < n - 2 := by linarith
    rw [linearRadius, ite_eq_left h, bn, ite_eq_left h, ← Real.rpow_mul h0.le,
      show 1 / (n - 2) * (2 - n) = -1 by field_simp; ring, Real.rpow_neg_one]
    exact ⟨Real.one_le_rpow hb (by positivity), (one_div β).le⟩
  · have ht := Real.log_nonneg hb
    have h1 : β ≤ β * (1 + Real.log β) := le_mul_of_one_le_right h0.le (by linarith)
    simp only [linearRadius, bn, lt_self_iff_false, ↓reduceIte]
    refine ⟨hb.trans h1, (div_le_div_iff₀ h0 (by positivity)).mpr ?_⟩
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_log h0 h1) h0.le]
  · simp [linearRadius, bn, h.not_gt, h.ne', hb]

/-- Every nonempty horizontal and vertical fibre has a boundary endpoint. -/
lemma card_le_bdry_sq (S : Finset Site) : S.card ≤ bdry S ^ 2 := by
  classical
  let B := Low.bdr 1 1 S
  have hs : S ⊆ (B.image Prod.fst) ×ˢ (B.image Prod.snd) := by
    intro p hp
    obtain ⟨q, hq, hmax⟩ := (S.filter fun q => q.1 = p.1).exists_max_image Prod.snd
      ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    obtain ⟨r, hr, hmax'⟩ := (S.filter fun r => r.2 = p.2).exists_max_image Prod.fst
      ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    obtain ⟨hq', hq1⟩ := Finset.mem_filter.mp hq
    obtain ⟨hr', hr1⟩ := Finset.mem_filter.mp hr
    have hq2 : q + (0,1) ∉ S := fun h => by
      have := hmax _ (Finset.mem_filter.mpr ⟨h, by simpa using hq1⟩)
      simp at this
    have hr2 : r + (1,0) ∉ S := fun h => by
      have := hmax' _ (Finset.mem_filter.mpr ⟨h, by simpa using hr1⟩)
      simp at this
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr
      ⟨q, mem_edge hq' hq2 (by rw [add_sub_cancel_left]; exact norm_unit _ rfl), hq1⟩,
      Finset.mem_image.mpr
      ⟨r, mem_edge hr' hr2 (by rw [add_sub_cancel_left]; exact norm_unit _ rfl), hr1⟩⟩
  rw [bdry_eq, pow_two]
  exact (Finset.card_le_card hs).trans (by
    rw [Finset.card_product]; exact Nat.mul_le_mul Finset.card_image_le Finset.card_image_le)

lemma linear_frozen_range (hn : 2 < n) (hb : 1 ≤ β) (hS : S.Nonempty)
    (hs : (S.card : ℝ) ≤ β * linearRadius n β ^ 2 * bdry S) {u : ℝ} (hu : 1 ≤ u) :
    1 / β ≤ bn n u + u ^ 2 * bdry S / S.card := by
  obtain ⟨hr, he⟩ := linearRadius_spec hn hb
  rcases le_total u (linearRadius n β) with h | h
  · exact (he.trans (bn_antitone hn hu h)).trans (le_add_of_nonneg_right (by positivity))
  have hN : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hb0 := zero_lt_one.trans_le hb
  refine le_add_of_nonneg_of_le (bn_pos n hu).le ((div_le_div_iff₀ hb0 hN).mpr ?_)
  rw [one_mul, mul_comm _ β, ← mul_assoc]
  exact hs.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hr) h 2) hb0.le)
    (Nat.cast_nonneg _))

/-- Either size condition suffices. The first depends only on `N`. -/
theorem frozen_linear_size (hn : 2 < n) (hm : n < m) (htp : 1 < tp) (hR : 0 < R) (hε : 0 < ε) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ t ∈ Icc 1 tp, ∀ S : Finset Site, S.Nonempty →
    ((S.card : ℝ) ≤ (β * linearRadius n β ^ 2) ^ 2 ∨
      (S.card : ℝ) ≤ β * linearRadius n β ^ 2 * bdry S) →
    ∀ Λ : Set Plane, MeasurableSet Λ → Local.FrozenBox (ell m n t) S Λ →
    ∀ u : ℝ, 1 ≤ u →
      canonMean β Λ (N := S.card) (frozenE m n (ell m n t) S)
        (frozenDef m n (ell m n t) R ε S) ≤ C * (bn n u + u ^ 2 * bdry S / S.card) := by
  obtain ⟨C, _, _, β₀, hC, -, -, hb, h⟩ := frozen_linear hn hm htp hR hε
  refine ⟨C, β₀, hC, hb, fun β hβ t ht S hS hs Λ hmΛ hΛ u hu => ?_⟩
  have hb0 := zero_lt_one.trans_le (hb.trans hβ)
  refine (h β hβ t ht S hS Λ hmΛ hΛ).1.trans ?_
  rw [← mul_one_div]
  refine mul_le_mul_of_nonneg_left (linear_frozen_range hn (hb.trans hβ) hS ?_ hu) hC.le
  rcases hs with hs | hs
  · rw [← Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) S.card)]
    exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨by positivity, hs⟩)
      (Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast card_le_bdry_sq S⟩)
      (Real.sqrt_nonneg _) (by positivity)
  exact hs

theorem hard_linear_size (hn : 2 < n) (hm : n < m) (hk : 0 < k) (hR : 0 < R) (hε : 0 < ε) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N → ∀ Λ : Set Plane, Local.HardBox ρ k N Λ →
    ∀ u : ℝ, 1 ≤ u → u ≤ √N → u ≤ linearRadius n β →
      canonMean β Λ (N := N) (Gen.energy m n)
        (fun x => (Gen.nDefective (Gen.spacing m n) R ε x : ℝ) / N) ≤ C * bn n u := by
  obtain ⟨C, β₀, hC, hb, h⟩ := hard_linear hn hm hk hR hε
  refine ⟨2 * C, β₀, by positivity, hb, fun β hβ ρ hρ hd N hN Λ hΛ u hu hu' hu'' =>
    (h β hβ ρ hρ hd N hN Λ hΛ).trans ?_⟩
  rw [mul_assoc, mul_left_comm, two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (bn_antitone hn hu hu')
    ((linearRadius_spec hn (hb.trans hβ)).2.trans (bn_antitone hn hu hu''))) hC.le

theorem periodic_linear_size (hn : 2 < n) (hm : n < m) (hR : 0 < R) (hε : 0 < ε) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ N : ℕ, 1 ≤ N → ∀ b₁ b₂ : Site, (b₁.1 * b₂.2 - b₁.2 * b₂.1).natAbs = N →
    ∀ u : ℝ, 1 ≤ u → u ≤ linearRadius n β →
      canonMean β (perDom m n b₁ b₂) (N := N) (perE m n b₁ b₂)
        (fun x => (Nat.card {i : Fin N // ¬ Gen.Regular (Gen.spacing m n) R ε
          (lift m n b₁ b₂ x) (i, 0)} : ℝ) / N) ≤ C * bn n u := by
  obtain ⟨C, _, _, β₀, hC, -, -, hb, h⟩ := periodic_linear hn hm hR hε
  refine ⟨C, β₀, hC, hb, fun β hβ N hN b₁ b₂ hd u hu hu' =>
    (h β hβ N hN b₁ b₂ hd).1.trans ?_⟩
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left
    ((linearRadius_spec hn (hb.trans hβ)).2.trans (bn_antitone hn hu hu')) hC.le

end LJ.Exp.Finite
