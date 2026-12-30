import LJExp.Vibration.Stress.Main
import LJExp.Pinned.Stress

/-! # An extensive bound for the average compression

Compare the torus weight with its dilation by two. Convexity at the
midpoint of `0` and `u` pays for half the energy. After integration
the logarithm of the Jacobian is proportional to the number of sites.
-/

open MeasureTheory Set
namespace LJ.Exp.Vibration.Stress
open LJ

variable {M : ℕ} [NeZero M] {B : ℝ}

private lemma dilation_bound {x y g : ℝ} (hB : 0 < B) (hy : 2 * y ≤ x)
    (hg : g ≤ B * x) (L : ℝ) :
    Real.exp (-x) * g ≤ 2 * B * (L - 1) * Real.exp (-x) +
      2 * B * Real.exp (-L) * Real.exp (-y) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x / 2 - L)) (Real.exp_pos (-x)).le
  rw [← Real.exp_add] at h
  have h' := h.trans (Real.exp_le_exp.mpr (show x / 2 - L + -x ≤ -L + -y by linarith))
  rw [Real.exp_add] at h'
  linarith only [mul_le_mul_of_nonneg_left hg (Real.exp_pos (-x)).le,
    mul_le_mul_of_nonneg_left h' hB.le]

theorem mean_bound {T g : (Tor M → Plane) → ℝ} (hB : 0 < B)
    (hi : Integrable fun u => Real.exp (-T u)) (hz : 0 < Pinned.part T)
    (hg : Integrable fun u => Real.exp (-T u) * g u)
    (h : ∀ u, 0 ≤ g u ∧ g u ≤ B * T u)
    (hh : ∀ u, 2 * T ((2 : ℝ)⁻¹ • u) ≤ T u) :
    (∫ u, Real.exp (-T u) * g u) / Pinned.part T / (M : ℝ)^2 ∈
      Icc 0 (4 * B * Real.log 2) := by
  let w := fun u => Real.exp (-T u)
  let J := (2 : ℝ) ^ Module.finrank ℝ (Tor M → Plane)
  let L := Real.log J
  have hJ : 0 < J := by unfold J; positivity
  have hM : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hL : L = 2 * (M : ℝ)^2 * Real.log 2 := by
    unfold L J
    rw [Real.log_pow, Low.finrank_conf, card_tor]
    push_cast
    rfl
  have hs : ∫ u, w ((2 : ℝ)⁻¹ • u) = J * ∫ u, w u :=
    Measure.integral_comp_inv_smul_of_nonneg volume w (by norm_num : (0 : ℝ) ≤ 2)
  have hd : Integrable (fun u => w ((2 : ℝ)⁻¹ • u)) :=
    hi.comp_smul (by norm_num : (2 : ℝ)⁻¹ ≠ 0)
  have hle := integral_mono hg ((hi.const_mul (2 * B * (L-1))).fun_add
    (hd.const_mul (2 * B * Real.exp (-L)))) (fun u => dilation_bound hB (hh u) (h u).2 L)
  rw [integral_add (hi.const_mul _) (hd.const_mul _), integral_const_mul,
    integral_const_mul, hs, Real.exp_neg, show Real.exp L = J from Real.exp_log hJ] at hle
  refine ⟨div_nonneg (div_nonneg (integral_nonneg (fun u =>
    mul_nonneg (Real.exp_pos _).le (h u).1)) hz.le) (sq_nonneg _), ?_⟩
  rw [div_le_iff₀ (by positivity), div_le_iff₀ hz]
  refine hle.trans_eq ?_
  change 2 * B * (L - 1) * Pinned.part T + 2 * B * J⁻¹ * (J * Pinned.part T) = _
  rw [hL]
  field_simp
  ring

lemma half_energy {m n κ β ℓ c C : ℝ} {χ : ℝ → ℝ} (hc : 0 < c)
    (hu : ∀ u, Kper m n χ κ β ℓ M u ≤ C * gradSq u)
    (hs : ∀ u v : Tor M → Plane, c * gradSq v ≤
      Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u)
    (u : Tor M → Plane) :
    2 * energy m n χ κ β ℓ M ((2 : ℝ)⁻¹ • u) ≤ energy m n χ κ β ℓ M u := by
  have hz : energy m n χ κ β ℓ M 0 ≤ 0 := by
    simpa [energy, gradSq, massSq, diff] using hu 0
  have h := Pinned.torus_midpoint hs u 0
  dsimp only at h
  rw [add_zero, sub_zero] at h
  linarith only [hz, h, mul_nonneg (show 0 ≤ c / 4 by positivity) (gradSq_nonneg u)]

end LJ.Exp.Vibration.Stress
