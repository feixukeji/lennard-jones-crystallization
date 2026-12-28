import LJExp.Vibration.Curvature
import LJExp.Vibration.Coercive

/-! # From the rescaled remainder to uniform second differences of the actual potential -/

open Filter Set Topology

namespace LJ.Exp.Vibration
open LJ LJ.Low

variable {m n κ β R ε : ℝ} {w : Plane} {χ : ℝ → ℝ}

private lemma pow_scale (p : ℝ) (hR : 0 < R) (x : Plane) :
    ‖R • x‖ ^ (-p) = R ^ (-p) * (‖x‖ ^ 2) ^ (-(p / 2)) := by
  rw [norm_smul, Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg _),
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 2; push_cast; ring

private lemma grad_scale (p b : ℝ) (hR : 0 < R) (hw : ‖w‖ = 1) (y : Plane) :
    pL (p / 2) (R • w) ((b * R) • y) = R ^ (-p) * b * pL (p / 2) w y := by
  simp only [pL, norm_smul, Real.norm_of_nonneg hR.le, hw, mul_one, one_pow, Real.one_rpow,
    real_inner_smul_left, real_inner_smul_right, sq_rpow R hR,
    mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  field_simp

private lemma hess_scale (p b : ℝ) (hR : 0 < R) (hw : ‖w‖ = 1) (y : Plane) :
    bf (pH (p / 2) (R • w)) ((b * R) • y) ((b * R) • y) =
      R ^ (-p) * b ^ 2 * bf (pH (p / 2) w) y y := by
  rw [bf_smul, bf_pH, bf_pH]
  simp only [norm_smul, Real.norm_of_nonneg hR.le, hw, mul_one, one_pow, Real.one_rpow,
    real_inner_smul_left, sq_rpow R hR, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  field_simp

private lemma scaled_point (hk : 0 < κ) (hb : 0 < β) (hR : 0 < R) (y : Plane) (w : Plane) :
    R • w + (√β)⁻¹ • ((κ * √β * R) • y) = R • (w + κ • y) := by
  rw [smul_smul, smul_add, smul_smul]
  congr 2
  have hs := Real.sqrt_pos.mpr hb
  field_simp

theorem Wz_scaled (m n : ℝ) (χ : ℝ → ℝ) (hk : 0 < κ) (hb : 0 < β) (hR : 0 < R)
    (hw : ‖w‖ = 1) (y : Plane) :
    Wz m n χ κ β (R • w) ((κ * √β * R) • y) - Lz m n (R • w) ((κ * √β * R) • y) =
      β / (m - n) * (n * R ^ (-m) * rem χ (m / 2) w κ y -
        m * R ^ (-n) * rem χ (n / 2) w κ y) := by
  have hs := Real.sqrt_pos.mpr hb
  have hz : R • w ≠ 0 := smul_ne_zero hR.ne' (norm_ne_zero_iff.mp (by rw [hw]; norm_num))
  have e : ‖(κ * √β * R) • y‖ / (κ * √β * ‖R • w‖) = ‖y‖ := by
    rw [norm_smul, norm_smul, hw, Real.norm_of_nonneg hR.le, Real.norm_of_nonneg (by positivity)]
    field_simp
  rw [Wz, add_sub_cancel_left, e, scaled_point hk hb hR, deriv_V _ _ hz, Lz_eq _ _ hz, LV,
    bf_HV, grad_scale _ _ hR hw, grad_scale _ _ hR hw, hess_scale _ _ hR hw,
    hess_scale _ _ hR hw, Gen.V, Gen.V, pow_scale _ hR, pow_scale _ hR, pow_scale _ hR,
    pow_scale _ hR]
  unfold rem
  have he := Real.sq_sqrt hb.le
  generalize √β = b at he ⊢
  rw [← he]
  ring

private lemma rem_pair (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ {κ β R : ℝ}, 0 < κ → κ ≤ k → 0 < β → 0 < R →
      ∀ w : Plane, ‖w‖ = 1 → ∀ x y : Plane,
      let F := fun d => Wz m n χ κ β (R • w) d - Lz m n (R • w) d
      let a := κ * √β * R
      |F (a • (x + y)) + F (a • (x - y)) - 2 * F (a • x)| ≤
        ε * (R ^ (-m) + R ^ (-n)) * (‖a • y‖ / R) ^ 2 := by
  have hmn := sub_pos.mpr hm
  have hn' : 0 < n := by linarith
  have hm' : 0 < m := by linarith
  let e := ε * (m - n) / m
  have e0 : 0 < e := by unfold e; positivity
  obtain ⟨km, hkm, h₁⟩ := rem_second hχ (m / 2) e0
  obtain ⟨kn, hkn, h₂⟩ := rem_second hχ (n / 2) e0
  refine ⟨min km kn, lt_min hkm hkn, ?_⟩
  intro κ β R hk hk' hb hR w hw x y F a
  have h₃ := h₁ κ (by rw [abs_of_pos hk]; exact (le_min_iff.mp hk').1) w hw x y
  have h₄ := h₂ κ (by rw [abs_of_pos hk]; exact (le_min_iff.mp hk').2) w hw x y
  let S := fun p => rem χ p w κ (x + y) + rem χ p w κ (x - y) - 2 * rem χ p w κ x
  have h₅ : |n * R ^ (-m) * S (m / 2) - m * R ^ (-n) * S (n / 2)| ≤
      m * (R ^ (-m) + R ^ (-n)) * (e * κ ^ 2 * ‖y‖ ^ 2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < n * R ^ (-m)), abs_mul,
      abs_of_pos (by positivity : 0 < m * R ^ (-n))]
    have h₆ : n * R ^ (-m) ≤ m * R ^ (-m) := mul_le_mul_of_nonneg_right hm.le (by positivity)
    exact (add_le_add (mul_le_mul h₆ h₃ (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ m * R ^ (-n)))).trans_eq (by ring)
  have h₇ : F (a • (x + y)) + F (a • (x - y)) - 2 * F (a • x) =
      β / (m - n) * (n * R ^ (-m) * S (m / 2) - m * R ^ (-n) * S (n / 2)) := by
    dsimp only [F, a, S]
    rw [Wz_scaled m n χ hk hb hR hw, Wz_scaled m n χ hk hb hR hw, Wz_scaled m n χ hk hb hR hw]
    ring
  rw [h₇, abs_mul, abs_of_pos (by positivity : 0 < β / (m - n))]
  refine (mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ β / (m - n))).trans_eq ?_
  have hs := Real.sqrt_pos.mpr hb
  rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ a by unfold a; positivity)]
  unfold e a
  field_simp
  rw [Real.sq_sqrt hb.le, mul_comm]

/-- Uniform control of all second differences. This directly gives the midpoint
estimate used in the comparison of finite-dimensional integrals. -/
theorem Wz_second (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ {κ β : ℝ}, 0 < κ → κ ≤ k → 0 < β →
      ∀ z : Plane, z ≠ 0 → ∀ x y : Plane,
      |Wz m n χ κ β z (x+y) + Wz m n χ κ β z (x-y) - 2 * Wz m n χ κ β z x -
        bf (HV m n z) y y| ≤ ε * decay m n z * (‖y‖ / ‖z‖) ^ 2 := by
  obtain ⟨k, hk, h⟩ := rem_pair hn hm hχ he
  refine ⟨k, hk, ?_⟩
  intro κ β hκ hκ' hb z hz x y
  have hr := norm_pos_iff.mpr hz
  let a := κ * √β * ‖z‖
  have ha : 0 < a := by unfold a; positivity
  have hw : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hr.ne']
  have h₁ := h hκ hκ' hb hr _ hw (a⁻¹ • x) (a⁻¹ • y)
  dsimp only at h₁
  rw [smul_inv_smul₀ hr.ne', smul_add, smul_sub, smul_inv_smul₀ ha.ne',
    smul_inv_smul₀ ha.ne'] at h₁
  refine le_trans (le_of_eq ?_) h₁
  congr 1
  rw [Lz_eq _ _ hz, Lz_eq _ _ hz, Lz_eq _ _ hz]
  simp only [bf_eq, PiLp.add_apply, PiLp.sub_apply]
  ring

end LJ.Exp.Vibration
