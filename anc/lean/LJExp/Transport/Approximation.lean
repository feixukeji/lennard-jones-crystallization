import LJExp.Transport.Restriction
import LJExp.Vibration.Limit

/-!
# An approximation to the reference integral using the physical potential

Choose the period after the allowed displacement increment has been fixed.
The period must grow slowly enough to keep the union bound effective. At
the same time the error in passing to the infinite-volume integral is a
negative power of the period. Both errors are exponential in `β`.
-/

open Filter Set
noncomputable section
namespace LJ.Exp.Transport
open LJ Vibration

variable {m n tp r κ β t α c : ℝ} {χ : ℝ → ℝ}

def index (α β : ℝ) := ⌊Real.exp (α * β)⌋₊

lemma index_tendsto (ha : 0 < α) : Tendsto (index α) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha))

lemma side_range (ha : 0 < α) (hb : 0 ≤ β) :
    Real.exp (α * β) ≤ side (index α β) ∧ side (index α β) ≤ 200 * Real.exp (α * β) := by
  have h₁ := Real.one_le_exp (mul_nonneg ha.le hb)
  have h₂ := Nat.floor_le (Real.exp_pos (α * β)).le
  have h₃ := Nat.lt_floor_add_one (Real.exp (α * β))
  unfold side index
  push_cast
  constructor <;> linarith

lemma exp_scale (ha : 0 < α) (hc : 4 * α ≤ c) :
    ∀ᶠ β : ℝ in atTop, 8 * side (index α β) ^ 2 * Real.exp (-c * β) ≤ 1 / 2 ∧
      side (index α β) ^ (-(1 / 3 : ℝ)) ≤ Real.exp (-(α / 3) * β) ∧
      Real.exp (-c * β) ≤ Real.exp (-(α / 3) * β) := by
  have he := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually_ge_atTop 1000
  filter_upwards [he, eventually_ge_atTop 0] with β he' hb
  change 1000 ≤ Real.exp (α * β) at he'
  obtain ⟨hs, hs'⟩ := side_range ha hb
  refine ⟨?_, ?_, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hb)⟩
  · have h : Real.exp (-c * β) ≤ (Real.exp (α * β) ^ 4)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg, Real.exp_le_exp]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hc hb]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (side_pos _).le hs' 2) (by norm_num)) h (by positivity) (by positivity)).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) he' 2
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (Real.exp (α * β))),
      sq_nonneg (Real.exp (α * β))]
  · refine (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hs (by norm_num : -(1 / 3 : ℝ) ≤ 0)).trans_eq ?_
    rw [← Real.exp_mul]; congr 1; ring

/-- The true potential in a restricted, massive, finite torus approximates `fBeta`.
One may use any sufficiently small positive exponent for the period. -/
theorem physical_approximation (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η₀ C : ℝ, 0 < κ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ 0 < C ∧
    ∀ r : ℝ, 0 < r → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ β : ℝ in atTop, ∀ κ ∈ Icc r κ₀, ∀ t ∈ Icc (1 - η₀) tp,
      |fBeta m n χ κ β (ell m n t) -
        physicalFree m n β (ell m n t) r (100 * (index α β + 1))| ≤
        C * Real.exp (-(α / 3) * β) := by
  obtain ⟨k₁, e₁, c, hk₁, he₁, he', hc, h₁⟩ := uniform_restriction hn hm hχ htp
  obtain ⟨k₂, e₂, D, hk₂, he₂, -, hD, b, h₂⟩ := fB_limit hn hm hχ htp
  have he := lt_min he₁ he₂
  refine ⟨min k₁ k₂, min e₁ e₂, D + 16, lt_min hk₁ hk₂, he,
    (min_le_left _ _).trans he', by positivity, ?_⟩
  intro r hr
  refine ⟨c * r ^ 2 / 4, by positivity, ?_⟩
  intro α ha ha'
  have hscale := exp_scale ha (show 4 * α ≤ c * r ^ 2 by linarith)
  have hi := index_tendsto ha
  filter_upwards [hi.eventually h₁, hi.eventually_ge_atTop b, hscale,
    eventually_gt_atTop 0] with β h hbi hβ hb κ hk t ht
  have hk' := hr.trans_le hk.1
  obtain ⟨hs, hd, hf⟩ := hβ
  have ht₁ : t ∈ Icc (1 - e₁) tp := ⟨(sub_le_sub_left (min_le_left _ _) 1).trans ht.1, ht.2⟩
  have hu := h hk' (hk.2.trans (min_le_left _ _)) hb hr hk.1 ht₁ hs
  have hv := (h₂ hk' (hk.2.trans (min_le_right _ _)) he (min_le_right _ _) hb).2 _ hbi t ht
  rw [abs_sub_comm] at hv
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (hv.trans (mul_le_mul_of_nonneg_left hd hD.le))
    (hu.trans (mul_le_mul_of_nonneg_left hf (by norm_num))))

/-- The exponentially accurate approximation is common to two cutoff functions
and to different cutoff radii, as long as both radii are bounded away from zero. -/
theorem cutoff_comparison (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ)
    {ψ : ℝ → ℝ} (hψ : IsCutoff ψ) (htp : 1 < tp) :
    ∃ κ₀ η₀ : ℝ, 0 < κ₀ ∧ 0 < η₀ ∧ ∀ r : ℝ, 0 < r →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ β : ℝ in atTop,
    ∀ κ ∈ Icc r κ₀, ∀ κ' ∈ Icc r κ₀, ∀ t ∈ Icc (1 - η₀) tp,
      |fBeta m n χ κ β (ell m n t) - fBeta m n ψ κ' β (ell m n t)| ≤ C * Real.exp (-c * β) := by
  obtain ⟨k₁, e₁, C₁, hk₁, he₁, -, hc₁, h₁⟩ := physical_approximation hn hm hχ htp
  obtain ⟨k₂, e₂, C₂, hk₂, he₂, -, hc₂, h₂⟩ := physical_approximation hn hm hψ htp
  refine ⟨min k₁ k₂, min e₁ e₂, lt_min hk₁ hk₂, lt_min he₁ he₂, ?_⟩
  intro r hr
  obtain ⟨a, ha, h⟩ := h₁ r hr
  obtain ⟨d, hd, g⟩ := h₂ r hr
  have hp := lt_min ha hd
  refine ⟨min a d / 3, C₁ + C₂, by positivity, by positivity, ?_⟩
  filter_upwards [h _ hp (min_le_left _ _), g _ hp (min_le_right _ _)] with β f₁ f₂ κ hk κ' hk' t ht
  have h₃ := f₁ κ ⟨hk.1, hk.2.trans (min_le_left _ _)⟩ t
    ⟨(sub_le_sub_left (min_le_left _ _) 1).trans ht.1, ht.2⟩
  have h₄ := f₂ κ' ⟨hk'.1, hk'.2.trans (min_le_right _ _)⟩ t
    ⟨(sub_le_sub_left (min_le_right _ _) 1).trans ht.1, ht.2⟩
  rw [abs_sub_comm] at h₄
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h₃ h₄)

end LJ.Exp.Transport
