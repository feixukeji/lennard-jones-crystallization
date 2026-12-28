import LJExp.Finite.Main

/-!
# Using the gap for a single defect

Jensen gives the bound at large particle numbers. When `N` is at most a
small multiple of `β`, integrality of the defect count and the energy gap
give exponential decay instead. This absorbs the logarithmic correction
associated with the two zero modes on a torus.
-/

open MeasureTheory Filter Set

namespace LJ.Exp.Finite

open Low (Ens LZ)
open LowStatement (confs mean partition)

variable {N : ℕ} {β c K A : ℝ} {Λ : Set Plane}
  {U f : (Fin N → Plane) → ℝ}

lemma positive_gap (he : Ens Λ U c) (hb : 0 < β) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {r : ℝ} (hgap : ∀ᵐ x ∂volume.restrict (confs Λ N), f x ≠ 0 → r ≤ U x - c) :
    canonMean β Λ U f ≤ Real.exp (LZ Λ U c (β / 2) - LZ Λ U c β - β / 2 * r) := by
  let Z := fun b => ∫ x in confs Λ N, Real.exp (-b * U x)
  have hz : 0 < Z β := he.integral_pos hb.le
  have hz' : 0 < Z (β / 2) := he.integral_pos (by positivity)
  have hfac : (0 : ℝ) < (N.factorial : ℝ)⁻¹ := by positivity
  have e : Real.exp (LZ Λ U c (β / 2) - LZ Λ U c β - β / 2 * r) =
      Real.exp (-(β / 2) * (c + r)) * Z (β / 2) / Z β := by
    change Real.exp ((Real.log ((N.factorial : ℝ)⁻¹ * Z (β / 2)) + β / 2 * c) -
      (Real.log ((N.factorial : ℝ)⁻¹ * Z β) + β * c) - β / 2 * r) = _
    rw [Real.log_mul hfac.ne' hz'.ne', Real.log_mul hfac.ne' hz.ne',
      show Real.log ((N.factorial : ℝ)⁻¹) + Real.log (Z (β / 2)) + β / 2 * c -
        (Real.log ((N.factorial : ℝ)⁻¹) + Real.log (Z β) + β * c) - β / 2 * r =
        (-(β / 2) * (c + r) + Real.log (Z (β / 2))) - Real.log (Z β) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_log hz, Real.exp_log hz']
  rw [e]
  change (∫ x in confs Λ N, f x * Real.exp (-β * U x)) / Z β ≤ _
  rw [div_le_div_iff_of_pos_right hz]
  unfold Z
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (hf x).1 (Real.exp_pos _).le)
    ((he.integrable_exp (by positivity : 0 ≤ β / 2)).const_mul _) ?_
  filter_upwards [hgap] with x hx
  by_cases h0 : f x = 0
  · rw [h0, zero_mul]; positivity
  rw [← Real.exp_add]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le (hf x).2).trans (Real.exp_le_exp.mpr ?_)
  linarith [mul_le_mul_of_nonneg_left (hx h0) hb.le]

lemma fraction_gap {d : (Fin N → Plane) → ℕ} (hN : 1 ≤ N)
    (hK : 0 < K) (he : Ens Λ U c) (hb : 0 < β) (hd : ∀ x, d x ≤ N)
    (hpt : ∀ᵐ x ∂volume.restrict (confs Λ N), (d x : ℝ) ≤ K * (U x - c)) :
    canonMean β Λ U (fun x => (d x : ℝ) / N) ≤
      Real.exp (LZ Λ U c (β / 2) - LZ Λ U c β - β / 2 * (1 / K)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  refine positive_gap he hb (fun x =>
    ⟨by positivity, (div_le_one hn).mpr (Nat.cast_le.mpr (hd x))⟩) ?_
  filter_upwards [hpt] with x hx hh
  have h1 : d x ≠ 0 := by intro h'; simp [h'] at hh
  have h2 : (1 : ℝ) ≤ d x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h1
  rw [div_le_iff₀ hK, mul_comm]
  exact h2.trans hx

/-- A fixed pair of rates for any family with a half-temperature ratio
`log Z(β/2) - log Z(β) ≤ A N + 2 log β` for the excess. -/
theorem count_rates (hA : 0 < A) (hK : 0 < K) :
    ∃ C α r β₀ : ℝ, 0 < C ∧ 0 < α ∧ 0 < r ∧ 1 ≤ β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ {N : ℕ}, 1 ≤ N → ∀ {Λ : Set Plane} {U : (Fin N → Plane) → ℝ}
    {c : ℝ}, Ens Λ U c → LZ Λ U c (β / 2) - LZ Λ U c β ≤ A * N + 2 * Real.log β →
    ∀ d : (Fin N → Plane) → ℕ, (∀ x, d x ≤ N) →
    (∀ᵐ x ∂volume.restrict (confs Λ N), (d x : ℝ) ≤ K * (U x - c)) →
    canonMean β Λ U (fun x => (d x : ℝ) / N) ≤ C / β ∧
    ((N : ℝ) ≤ α * β → canonMean β Λ U (fun x => (d x : ℝ) / N) ≤ Real.exp (-r * β)) := by
  let r := 1 / (8 * K)
  let α := r / A
  have hr : 0 < r := by unfold r; positivity
  have ha : 0 < α := by unfold α; positivity
  obtain ⟨β₀, hb₀, hlog⟩ := Low.exists_log_le (half_pos hr)
  refine ⟨max r⁻¹ (K * (4 * A)), α, r, β₀, by positivity, ha, hr, hb₀, ?_⟩
  intro β hβ N hN Λ U c he hratio d hd hpt
  have hb := zero_lt_one.trans_le (hb₀.trans hβ)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hα : A * (α * β) = r * β := by unfold α; field_simp
  have hsmall : (N : ℝ) ≤ α * β →
      canonMean β Λ U (fun x => (d x : ℝ) / N) ≤ Real.exp (-r * β) := by
    intro hs
    refine (fraction_gap hN hK he hb hd hpt).trans (Real.exp_le_exp.mpr ?_)
    have hg : β / 2 * (1 / K) = 4 * r * β := by unfold r; ring
    linarith [mul_le_mul_of_nonneg_left hs hA.le, hlog β hβ, mul_pos hr hb]
  refine ⟨?_, hsmall⟩
  rcases le_total (N : ℝ) (α * β) with hs | hs
  · refine (hsmall hs).trans (le_trans ?_ (div_le_div_of_nonneg_right (le_max_left _ _) hb.le))
    rw [neg_mul, Real.exp_neg]
    exact le_trans (inv_anti₀ (mul_pos hr hb) (by linarith [Real.add_one_le_exp (r * β)]))
      (le_of_eq (by field_simp))
  have h1 := he.jensen hb (γ := β / 2) (by positivity)
  have h2 : mean β Λ U (fun x => U x - c) ≤ N * (4 * A / β) := by
    rw [← mul_div_assoc, le_div_iff₀ hb]
    linarith [mul_le_mul_of_nonneg_left hs hA.le, hlog β hβ]
  refine (defects_of_excess he hb hN hK.le (fun x => by positivity) ?_ h2).trans ?_
  · filter_upwards [hpt] with x hx
    rw [div_mul_cancel₀ _ hn.ne']; exact hx
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_max_right _ _) hb.le

end LJ.Exp.Finite
