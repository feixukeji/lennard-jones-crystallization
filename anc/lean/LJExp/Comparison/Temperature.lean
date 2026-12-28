import LJExp.Comparison.Static
import LJExp.Reference.Pressure

/-!
# Comparison at inverse temperatures β and β/2

Subtract the same static grand potential at the two temperatures. Both
the harmonic constant and the term proportional to the logarithm of the
inverse temperature cancel. The bound is uniform in the side length.
-/

open Set
noncomputable section
namespace LJ.Exp.Comparison
open LJ LJ.Low LJ.LowStatement PressureSize

variable {m n μ₁ μ₂ t β L : ℝ}

def scaleError (n β L : ℝ) := L ^ 2 + β * L ^ (2 - delta n)

lemma scaleError_nonneg (n : ℝ) (hb : 0 ≤ β) (hL : 0 ≤ L) : 0 ≤ scaleError n β L := by
  unfold scaleError; positivity

private lemma shift_bound {P p d : ℝ} (hp : 0 ≤ p) (hP : p ≤ P)
    (hd : 0 < d) (hL : 1 ≤ L) (n : ℝ) :
    p * (L+d)^2 ≤ p * L^2 + P * (2*d + d^2) * L ^ (2 - delta n) := by
  have h₁ : 2*L*d + d^2 ≤ (2*d + d^2) * L ^ (2 - delta n) := by
    have h₂ := mul_le_mul_of_nonneg_left hL (sq_nonneg d)
    linarith only [h₂, mul_le_mul_of_nonneg_left (linear_le n hL)
      (show 0 ≤ 2*d + d^2 by positivity)]
  linarith only [mul_le_mul hP h₁ (by positivity) (hp.trans hP)]

private lemma temperature {u v : ℝ} (hn : 2 < n) (hm : n < m) (hu : 1 < u) (hv : 1 < v) :
    ∃ A b : ℝ, 0 < A ∧ 2 ≤ b ∧ ∀ β : ℝ, b ≤ β → ∀ t ∈ Icc u v,
      β / 2 * pT m n t + β / 2 * pressure m n (β / 2) (muT m n t) ≤
        β * pressure m n β (muT m n t) + A := by
  obtain ⟨b, hb, h⟩ := expansion_scaled hn hm hu hv
  have hr := rT_pos hn hm (zero_lt_one.trans hv)
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨2 + rT m n v * Real.log 2, max 2 (2*b), by positivity, le_max_left _ _, ?_⟩
  intro β hβ t ht
  have hβ' := (le_max_right _ _).trans hβ
  have h₁ := (abs_le.mp (h β (by linarith) t ht)).1
  have h₂ := (abs_le.mp (h (β / 2) (by linarith) t ht)).2
  rw [Real.log_div (by linarith) (by norm_num)] at h₂
  have h₃ := Reference.rho_mono hn hm (by linarith [ht.1]) ht.2
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right h₃ hl.le]

theorem half_square (hn : 2 < n) (hm : n < m) (hμ : Gen.e m n < μ₁) (hi : μ₁ ≤ μ₂) :
    ∃ K b : ℝ, 0 < K ∧ 2 ≤ b ∧ ∀ β : ℝ, b ≤ β → ∀ t : ℝ, 1 < t →
      muT m n t ∈ Icc μ₁ μ₂ → ∀ L : ℝ, 4 ≤ L →
      β / 2 * pT m n t * (L + collar m n) ^ 2 + lX m n (β / 2) (muT m n t) L ≤
        lX m n β (muT m n t) (L - 3) + K * scaleError n β L := by
  obtain ⟨u, ⟨hu, hmu⟩, -⟩ := exists_unique_t hn hm hμ
  obtain ⟨v, ⟨hv, hmv⟩, -⟩ := exists_unique_t hn hm (hμ.trans_le hi)
  obtain ⟨A, b, hA, hb, h⟩ := temperature hn hm hu hv
  have hM : 0 ≤ max |μ₁| |μ₂| := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨C, hC, hU⟩ := pressure_size hn hm hM
  obtain ⟨D, hD, hV⟩ := pressure_size_shift hn hm hM
  let d := collar m n
  have hd : 0 < d := collar_pos _ _
  let W := pT m n v * (2*d + d^2)
  have hW : 0 ≤ W := mul_nonneg (Reference.ground_le hn hm hv hv le_rfl).1 (by positivity)
  refine ⟨A + (C/2 + D + W/2), b, by positivity, hb, ?_⟩
  intro β hβ t ht ht' L hL
  have hI : t ∈ Icc u v := ⟨Rescale.mu_strict hn hm hu ht (hmu.le.trans ht'.1),
    Rescale.mu_strict hn hm ht hv (ht'.2.trans hmv.ge)⟩
  have hb' := hb.trans hβ
  have hL' : 1 ≤ L := by linarith
  have h₁ := (abs_le.mp (hU (β := β / 2) (by linarith)
    (abs_le_max_abs_abs ht'.1 ht'.2) hL')).2
  have h₂ := (abs_le.mp (hV (β := β) (by linarith) (abs_le_max_abs_abs ht'.1 ht'.2) hL)).1
  obtain ⟨hp, hp'⟩ := Reference.ground_le hn hm hv ht (ht'.2.trans hmv.ge)
  have h₃ := shift_bound hp hp' hd hL' n
  have h₄ := mul_le_mul_of_nonneg_right (h β hβ t hI) (sq_nonneg L)
  have h₅ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ β / 2 by linarith)
  have h₆ : 0 ≤ A * (β * L ^ (2 - delta n)) := by positivity
  have h₇ : 0 ≤ (C/2 + D + W/2) * L ^ 2 := by positivity
  unfold scaleError W d at *
  linarith only [h₁, h₂, h₄, h₅, h₆, h₇]

end LJ.Exp.Comparison
