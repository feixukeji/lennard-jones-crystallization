import LJExp.Vibration.Compare
import LJExp.Vibration.Measurable

/-! # Integrability of energy observables under the massive density

The bare bond need not be positive. Its absolute contribution is controlled by
two point squares. The mass supplies a Gaussian majorant for these squares.
-/

open MeasureTheory Filter

namespace LJ.Exp.Vibration
open LJ LJ.Low

variable {m n β κ ℓ b : ℝ} {χ : ℝ → ℝ} {M : ℕ} [NeZero M]

private lemma square_exp (hb : 0 < b) (x : ℝ) :
    x * Real.exp (-(b * x / 2)) ≤ 4 / b * Real.exp (-(b / 2 * x / 2)) := by
  have he : b * x / 4 ≤ Real.exp (b * x / 4) := by linarith [Real.add_one_le_exp (b * x / 4)]
  have h := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(b * x / 2))).le
  rw [← Real.exp_add, show b * x / 4 + -(b * x / 2) = -(b / 2 * x / 2) by ring] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  linarith

lemma integrable_Kper (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1 / 8)
    (hb : 0 < β) (hl : 0 < ℓ) (hp : 0 < b) (h : ∀ u, 0 ≤ Kper m n χ κ β ℓ M u) :
    Integrable (fun u => Kper m n χ κ β ℓ M u * integrand m n χ κ β ℓ b M u) := by
  have hc := (continuous_Kper m n hχ hk hk' hb hl M).mul
    (continuous_integrand m n hχ hk hk' hb hl b M)
  refine (integrable_mass hp).mono' hc.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  dsimp only [integrand]
  rw [Real.norm_of_nonneg (mul_nonneg (h u) (Real.exp_pos _).le)]
  have h₁ : Kper m n χ κ β ℓ M u ≤ Real.exp (Kper m n χ κ β ℓ M u) := by
    linarith [Real.add_one_le_exp (Kper m n χ κ β ℓ M u)]
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring

lemma integrable_Wz (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (hk : 0 < κ)
    (hk' : κ ≤ 1 / 8) (hb : 0 < β) (hl : 0 < ℓ) (hp : 0 < b)
    (h : ∀ u, 0 ≤ Kper m n χ κ β ℓ M u) (v : NZ) (i j : Tor M) :
    Integrable (fun u => Wz m n χ κ β (triPoint ℓ v.1) (u j - u i) *
      integrand m n χ κ β ℓ b M u) := by
  obtain ⟨A, hA, hW⟩ := bond_upper hn hm hχ hl
  have hw := wt_pos n v
  have hc := (continuous_Wz m n hχ hk hk' hb (triPoint_ne_zero hl v.2)).comp
    (show Continuous (fun u : Tor M → Plane => u j - u i) by fun_prop)
  refine ((integrable_mass (ι := Tor M) (half_pos hp)).const_mul
    (A * wt n v * 4 * (4 / b))).mono'
      (hc.mul (continuous_integrand m n hχ hk hk' hb hl b M)).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
  have h₁ (i : Tor M) : ‖u i‖ ^ 2 ≤ massSq u :=
    Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have h₂ : ‖u j - u i‖ ^ 2 ≤ 4 * massSq u := by linarith [h₁ i, h₁ j, norm_sq_sub_le (u j) (u i)]
  have h₃ := (hW hk hk' hb le_rfl v (u j - u i)).trans
    (mul_le_mul_of_nonneg_left h₂ (mul_pos hA hw).le)
  rw [norm_mul, Real.norm_eq_abs (Wz _ _ _ _ _ _ _)]
  refine (mul_le_mul h₃ (integrand_bound (b := b) (h u)) (norm_nonneg _)
    (mul_nonneg (mul_pos hA hw).le (mul_nonneg (by norm_num) (massSq_nonneg _)))).trans ?_
  have h₄ := mul_le_mul_of_nonneg_left (square_exp hp (massSq u))
    (show 0 ≤ A * wt n v * 4 by positivity)
  unfold massSq at h₄ ⊢
  linarith only [h₄]

end LJ.Exp.Vibration
