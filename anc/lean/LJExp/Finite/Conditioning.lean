import LJExp.Finite.Tests

/-!
# The two conditioning scales of the trial

These implications start from the corresponding tail estimates on a piece.
All constants are chosen before the scale and the number of sites. In the
second estimate `log (2+u)` is kept in the denominator up to the last step.
-/

namespace LJ.Exp.Finite

variable {γ c α β u : ℝ}

lemma exp_piece (h : u ≤ Real.exp (α * β)) (hu : 0 ≤ u)
    (ht : 8 * (α * β) ≤ c) :
    u ^ 2 * Real.exp (-c) ≤ Real.exp (-6 * (α * β)) := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu h 2) (Real.exp_pos _).le).trans ?_
  rw [pow_two, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

lemma exp_piece_cap (hγ : 0 < γ) :
    ∃ α : ℝ, 0 < α ∧ ∀ β : ℝ, 1 ≤ β → ∀ u : ℝ, 1 ≤ u → u ≤ cap α β →
      u ^ 2 * Real.exp (-(γ * β)) ≤ Real.exp (-6 * (α * β)) := by
  refine ⟨γ / 8, by positivity, fun β _ u hu hc => exp_piece
    (hc.trans (Nat.floor_le (Real.exp_pos _).le)) (zero_le_one.trans hu) ?_⟩
  exact le_of_eq (by ring)

lemma log_piece (hα : 0 < α) (hc : 16 * α ^ 2 ≤ c) (hb : 1 ≤ β)
    (hb' : Real.log 3 / α ≤ √β) (hu : 1 ≤ u) (hu' : u ≤ Real.exp (α * √β)) :
    8 * (α * √β) ≤ c * β / Real.log (2 + u) := by
  have hb0 : 0 < β := by linarith
  have hu0 : 0 < u := by linarith
  have hlog : 0 < Real.log (2 + u) := Real.log_pos (by linarith)
  have h1 : Real.log (2 + u) ≤ 2 * (α * √β) := by
    have h2 := Real.log_le_log (show 0 < 2 + u by linarith)
      (show 2 + u ≤ 3 * u by linarith)
    rw [Real.log_mul (by norm_num) hu0.ne'] at h2
    linarith [(div_le_iff₀ hα).mp hb', (Real.log_le_iff_le_exp hu0).mpr hu']
  rw [le_div_iff₀ hlog]
  calc
    _ ≤ 8 * (α * √β) * (2 * (α * √β)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 16 * α ^ 2 * β := by linear_combination (16 * α ^ 2) * Real.sq_sqrt hb0.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hb0.le

/-- The union-bound step in the second frozen trial. -/
theorem conditioned_piece (hγ : 0 < γ) (hc : 0 < c) :
    ∃ α β₀ : ℝ, 0 < α ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ u : ℝ, 1 ≤ u → u ≤ (⌊Real.exp (α * √β)⌋₊ : ℝ) →
    ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ N : ℕ, (N : ℝ) ≤ A * u ^ 2 →
    ∀ q : ℝ, q ≤ B * N * (Real.exp (-(γ * β)) + Real.exp (-(c * β / Real.log (2 + u)))) →
      q ≤ 2 * A * B * Real.exp (-6 * (α * √β)) ∧ q * u ^ 6 ≤ 2 * A * B := by
  let α := min (γ / 8) (min 1 (c / 16))
  have ha : 0 < α := by unfold α; positivity
  have ha1 : α ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hac : 16 * α ^ 2 ≤ c := by
    have h : α ≤ c / 16 := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith
  refine ⟨α, max 1 (Real.log 3 / α) ^ 2, ha, one_le_pow₀ (le_max_left _ _),
    fun β hb u hu hu' A B hA hB N hN q hq => ?_⟩
  have hb1 : 1 ≤ β := (one_le_pow₀ (le_max_left _ _)).trans hb
  have hs' : Real.log 3 / α ≤ √β := (le_max_right _ _).trans (Real.le_sqrt_of_sq_le hb)
  have hg : 8 * (α * √β) ≤ γ * β := by
    have h : α ≤ γ / 8 := min_le_left _ _
    have hl : √β ≤ β := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    linarith [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg β),
      mul_le_mul_of_nonneg_left hl hγ.le]
  have he := hu'.trans (Nat.floor_le (Real.exp_pos _).le)
  have h1 := exp_piece he (zero_le_one.trans hu) hg
  have h2 := exp_piece he (zero_le_one.trans hu) (log_piece ha hac hb1 hs' hu he)
  have h3 : q ≤ 2 * A * B * Real.exp (-6 * (α * √β)) := by
    refine hq.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hB)
      (by positivity)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg hA hB)]
  refine ⟨h3, (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ u ^ 6)).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_of_le_one_right (by positivity) ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hu) he 6)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  norm_num

end LJ.Exp.Finite
