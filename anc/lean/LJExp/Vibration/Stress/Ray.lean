import LJExp.Vibration.Curvature

/-! # Differentiation of the scaled remainder on a ray

The uniform second difference bound controls the error of a secant at either
endpoint. Applying this on the segment from `0` to `y` controls both the
remainder and its radial derivative at `y`.
-/

open Filter Set Topology

namespace LJ.Exp.Vibration.Stress
open LJ LJ.Low

variable {χ : ℝ → ℝ} {p κ ε : ℝ} {w : Plane}

private lemma secant {f : ℝ → ℝ} {d D : ℝ} (hd : HasDerivAt f d 0)
    (h : ∀ t : ℝ, |f (t+t) + f 0 - 2 * f t| ≤ D * t ^ 2) :
    |f 1 - f 0 - d| ≤ D := by
  have step (q : ℝ) (hq : 0 < q) :
      |slope f 0 q - slope f 0 (q / 2)| ≤ D * (q / 2) := by
    have hq' := h (q / 2)
    rw [add_halves] at hq'
    rw [slope_def_field, slope_def_field, sub_zero, sub_zero,
      show (f q - f 0) / q - (f (q / 2) - f 0) / (q / 2) =
        (f q + f 0 - 2 * f (q / 2)) / q by field_simp; ring,
      abs_div, abs_of_pos hq, div_le_iff₀ hq]
    linarith only [hq', abs_nonneg (f q + f 0 - 2 * f (q / 2))]
  have bound (j : ℕ) :
      |f 1 - f 0 - slope f 0 ((1/2 : ℝ) ^ j)| ≤ D * (1 - (1/2 : ℝ) ^ j) := by
    induction j with
    | zero => simp [slope_def_field]
    | succ j ih =>
      rw [pow_succ, mul_one_div]
      refine (abs_sub_le _ (slope f 0 ((1/2 : ℝ) ^ j)) _).trans ?_
      exact (add_le_add ih (step _ (by positivity))).trans_eq (by ring)
  have ht := tendsto_pow_atTop_nhdsWithin_zero_of_lt_one
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.comp ht
  have hlim := le_of_tendsto_of_tendsto
    (tendsto_const_nhds (x := f 1 - f 0) |>.sub hs |>.abs)
    ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_nhdsWithin_iff.mp ht).1 |>.const_mul D)
    (Eventually.of_forall bound)
  simpa using hlim

private lemma ray_bound {f : ℝ → ℝ} {d D : ℝ} (hp : 0 < p) (hf : f 0 = 0)
    (h₀ : HasDerivAt f 0 0) (h₁ : HasDerivAt f d 1)
    (h : ∀ x t : ℝ, |f (x+t) + f (x-t) - 2 * f x| ≤ D * t ^ 2) :
    |-p * f 1 - d| ≤ (p + 2) * D := by
  have ha := secant h₀ (fun t => by simpa only [sub_self] using h t t)
  have hr : HasDerivAt (fun t => f (1-t)) (-d) 0 := by
    simpa using! h₁.comp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_sub 1) (by simp)
  have hb := secant hr (fun t => by
    simpa only [sub_zero, sub_add_cancel, sub_sub, add_comm (f 1)] using h (1-t) t)
  simp only [sub_self, sub_zero, hf, abs_le] at ha hb
  rw [abs_le]
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2,
    mul_le_mul_of_nonneg_left ha.1 hp.le, mul_le_mul_of_nonneg_left ha.2 hp.le]

private lemma ray_derivs (hχ : IsCutoff χ) (p : ℝ) (hw : ‖w‖ = 1)
    (hk : 0 < κ) (hk' : κ ≤ 1 / 8) (y : Plane) :
    let f := fun t : ℝ => rem χ p w κ (t • y)
    HasDerivAt f 0 0 ∧ DifferentiableAt ℝ f 1 := by
  intro f
  have he (t : ℝ) : f t = χ ‖t • y‖ *
      ((‖w + t • (κ • y)‖ ^ 2) ^ (-p) - (‖w‖ ^ 2) ^ (-p) -
        t * pL p w (κ • y) - t ^ 2 * bf (pH p w) (κ • y) (κ • y) / 2) := by
    dsimp only [f, rem]
    rw [smul_comm κ t y, bf_smul, bf_smul, pL, pL, real_inner_smul_right,
      real_inner_smul_right]
    ring
  have hd (a : ℝ) (ha : w + a • (κ • y) ≠ 0) :=
    (((pow_first p w (κ • y) ha).sub_const ((‖w‖ ^ 2) ^ (-p))).fun_sub
      ((hasDerivAt_id' a).mul_const (pL p w (κ • y)))).fun_sub
        (((hasDerivAt_pow 2 a).mul_const (bf (pH p w) (κ • y) (κ • y))).div_const 2)
  have hc (a : ℝ) : DifferentiableAt ℝ (fun t : ℝ => χ ‖t • y‖) a :=
    ((smooth_cutoff hχ (a • y)).differentiableAt (by norm_num)).comp (f := fun t : ℝ => t • y) a
      ((hasDerivAt_id' a).smul_const y).differentiableAt
  constructor
  · have hw' := norm_ne_zero_iff.mp (by rw [hw]; norm_num : ‖w‖ ≠ 0)
    have h := (hc 0).hasDerivAt.fun_mul (hd 0 (by simpa using hw'))
    simp only [zero_smul, add_zero, sub_self, zero_mul, Nat.reduceSub, pow_one,
      one_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall he)
  rcases le_or_gt ‖y‖ 2 with hy | hy
  · have hz : w + (1 : ℝ) • (κ • y) ≠ 0 := by
      intro h
      have e : ‖w‖ = κ * ‖y‖ := by
        rw [eq_neg_of_add_eq_zero_left h, norm_neg, one_smul, norm_smul, Real.norm_of_nonneg hk.le]
      linarith [mul_le_mul_of_nonneg_left hy hk.le]
    exact ((hc 1).hasDerivAt.fun_mul (hd 1 hz)).differentiableAt.congr_of_eventuallyEq
      (Eventually.of_forall he)
  · have h : ContinuousAt (fun t : ℝ => ‖t • y‖) 1 :=
      ((hasDerivAt_id' (1 : ℝ)).smul_const y).continuousAt.norm
    refine (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [h.eventually (lt_mem_nhds (a := 2) (by simpa using hy))] with t ht
    rw [he, hχ.zero _ ht.le, zero_mul]

/-- Hold the physical displacement fixed while dilating the bond. -/
theorem ray_small (hχ : IsCutoff χ) (hp : 0 < p) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ {κ : ℝ}, 0 < κ → κ ≤ k → ∀ w : Plane, ‖w‖ = 1 →
      ∀ y : Plane, ∃ d : ℝ,
        HasDerivAt (fun s : ℝ => s ^ (-p) * rem χ (p/2) w κ (s⁻¹ • y)) d 1 ∧
        |d| ≤ ε * κ ^ 2 * ‖y‖ ^ 2 := by
  let e := ε / (p + 2)
  have he' : 0 < e := by unfold e; positivity
  obtain ⟨k, hk, hs⟩ := rem_second hχ (p/2) he'
  refine ⟨min k (1/8), by positivity, ?_⟩
  intro κ hκ hκ' w hw y
  let f := fun t : ℝ => rem χ (p/2) w κ (t • y)
  obtain ⟨h₀, h₁⟩ := ray_derivs hχ (p/2) hw hκ (hκ'.trans (min_le_right _ _)) y
  have h : HasDerivAt f (deriv f 1) 1 := h₁.hasDerivAt
  refine ⟨-p * f 1 - deriv f 1, ?_, ?_⟩
  · have hi : HasDerivAt (fun s : ℝ => s⁻¹) (-1) 1 := by
      simpa using! (hasDerivAt_id' (1 : ℝ)).inv one_ne_zero
    have hr := ((hasDerivAt_id' (1 : ℝ)).rpow_const (p := -p) (Or.inl one_ne_zero)).fun_mul
      (h.comp_of_eq 1 hi (by simp))
    refine hr.congr_deriv ?_
    simp [sub_eq_add_neg]
  · have hq (x t : ℝ) : |f (x+t) + f (x-t) - 2 * f x| ≤
        e * κ ^ 2 * ‖y‖ ^ 2 * t ^ 2 := by
      have h₂ := hs κ (by rw [abs_of_pos hκ]; exact hκ'.trans (min_le_left _ _))
        w hw (x • y) (t • y)
      rw [← add_smul, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h₂
      exact h₂.trans_eq (by ring)
    refine (ray_bound hp (by simp [rem, pL, bf_eq]) h₀ h hq).trans_eq ?_
    unfold e
    field_simp

end LJ.Exp.Vibration.Stress
