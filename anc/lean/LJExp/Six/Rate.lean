import LJExp.Six.Average

/-! # The correlation estimate in terms of the local mean square error
and the probability of a failed coarse probe

The width of each strip is independent of the averaging size `N`.
Consequently we can let `N` tend to infinity without changing the failure term.
-/

open MeasureTheory Set Filter
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local

variable {P : Measure Config} {ℓ q U V : ℝ}

theorem corr_bound (hs : Stationary P) (hl : 0 < ℓ) (hq : q ≤ 1/100000)
    (hv : ∀ z, P.real (bad ℓ q z) ≤ V)
    {e : Plane → Config → ℝ} (h : Control P ℓ q U e) (y : Plane) :
    corrLoss P ℓ q y ≤ 112000000000 * U + 49152019200 * (1+‖y‖)^2 * V := by
  obtain ⟨k, hk, hk', p, hg⟩ := grid_exists hl hq y
  have hV : 0 ≤ V := measureReal_nonneg.trans (hv 0)
  have h1 : 30720012 * (k:ℝ)^2 * V ≤ 49152019200 * (1+‖y‖)^2 * V := by
    apply mul_le_mul_of_nonneg_right _ hV
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N,hN⟩ := exists_nat_gt (5120000 * (k:ℝ) / ε)
  have hn : 0 < (N:ℝ) := (show 0 ≤ 5120000 * (k:ℝ) / ε by positivity).trans_lt hN
  have h2 : 5120000 * (k:ℝ) / N < ε := by
    rw [div_lt_iff₀ hn, mul_comm ε]
    exact (div_lt_iff₀ hε).mp hN
  linarith [average hs hg hk h hv (N := N) (by exact_mod_cast hn)]

end LJ.Exp.Six
