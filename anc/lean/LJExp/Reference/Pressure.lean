import LJExp.Reference.Transfer

/-! # An unconditional comparison with the reference pressure at order `T`

The harmonic term need not be estimated directly. Subtract the uniform
pressure expansion at a single fixed inverse temperature where it holds.
The two harmonic terms then cancel exactly.
-/

open Set
namespace LJ.Exp.Reference
open LJ LJ.Low LJ.LowStatement

variable {m n μ₁ μ₂ tp : ℝ}

lemma ground_le (hn : 2 < n) (hm : n < m) (htp : 1 < tp)
    {t : ℝ} (ht : 1 < t) (hi : muT m n t ≤ muT m n tp) :
    0 ≤ pT m n t ∧ pT m n t ≤ pT m n tp := by
  have hr := (rT_pos hn hm (zero_lt_one.trans ht)).le
  refine ⟨mul_nonneg hr (gT_nonneg hn hm ht.le), ?_⟩
  exact (le_add_of_nonneg_right (mul_nonneg hr (sub_nonneg.mpr hi))).trans
    (crystal_support hn hm ht.le htp.le)

theorem pressure_center (hn : 2 < n) (hm : n < m) (hμ : Gen.e m n < μ₁)
    (hi : μ₁ ≤ μ₂) :
    ∃ C b : ℝ, 0 < C ∧ 1 ≤ b ∧ ∀ β : ℝ, b ≤ β → ∀ t : ℝ, 1 < t →
    muT m n t ∈ Icc μ₁ μ₂ →
      |β * pressure m n β (muT m n t) - center m n β t| ≤ C := by
  obtain ⟨u, ⟨hu, hmu⟩, -⟩ := exists_unique_t hn hm hμ
  obtain ⟨v, ⟨hv, hmv⟩, -⟩ := exists_unique_t hn hm (hμ.trans_le hi)
  obtain ⟨b₀, _, h⟩ := expansion_scaled hn hm hu hv
  obtain ⟨K, hK, hp⟩ := PressureSize.pressure_bounded hn hm
    (show 0 ≤ max |μ₁| |μ₂| from (abs_nonneg _).trans (le_max_left _ _))
  let b := max 1 b₀
  have hb : 1 ≤ b := le_max_left _ _
  have hb' : b₀ ≤ b := le_max_right _ _
  have hb₀ := zero_lt_one.trans_le hb
  have hl := Real.log_nonneg hb
  have hr := rT_pos hn hm (zero_lt_one.trans hv)
  have hv₀ := (ground_le hn hm hv hv le_rfl).1
  refine ⟨2 + b * K + b * pT m n v + rT m n v * Real.log b, b, by positivity, hb, ?_⟩
  intro β hβ t ht ht'
  have ht₂ := ht'.2.trans hmv.ge
  have hI : t ∈ Icc u v := ⟨Rescale.mu_strict hn hm hu ht (hmu.le.trans ht'.1),
    Rescale.mu_strict hn hm ht hv ht₂⟩
  obtain ⟨h₁, h₂⟩ := abs_le.mp (h b hb' t hI)
  obtain ⟨h₃, h₄⟩ := abs_le.mp (h β (hb'.trans hβ) t hI)
  obtain ⟨h₅, h₆⟩ := ground_le hn hm hv ht ht₂
  have h₇ := hp hb (abs_le_max_abs_abs ht'.1 ht'.2)
  have h₈ := pressure_nonneg hn hm hb₀ (muT m n t)
  have h₉ := rho_mono hn hm (zero_lt_one.trans ht) hI.2
  rw [center, abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄, mul_nonneg hb₀.le h₅,
    mul_le_mul_of_nonneg_left h₆ hb₀.le, mul_le_mul_of_nonneg_left h₇ hb₀.le,
    mul_nonneg hb₀.le h₈, mul_le_mul_of_nonneg_right h₉ hl,
    mul_nonneg (rT_pos hn hm (zero_lt_one.trans ht)).le hl]

lemma compared {β t p q D C : ℝ} (hb : 0 < β)
    (hp : |β * p - t| ≤ C) (hq : |β * q - t| ≤ D) :
    |p - q| ≤ (C + D) / β := by
  rw [le_div_iff₀ hb, mul_comm, ← abs_of_pos hb, ← abs_mul, mul_sub]
  rw [abs_sub_comm] at hq
  exact (abs_sub_le _ _ _).trans (add_le_add hp hq)

end LJ.Exp.Reference
