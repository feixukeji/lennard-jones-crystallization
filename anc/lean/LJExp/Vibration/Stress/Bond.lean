import LJExp.Vibration.Stress.Ray
import LJExp.Vibration.Scaling

/-! # Uniform error in the logarithmic derivative of the bond energy -/

open Filter Set Topology

namespace LJ.Exp.Vibration.Stress
open LJ LJ.Low

variable {m n κ β ε a : ℝ} {χ : ℝ → ℝ}

private lemma scaled_remainder (m n : ℝ) (χ : ℝ → ℝ) (hk : 0 < κ) (hb : 0 < β)
    (z d : Plane) (hz : z ≠ 0) {s : ℝ} (hs : 0 < s) :
    let R := ‖z‖
    let w := R⁻¹ • z
    let y := (κ * √β * R)⁻¹ • d
    Wz m n χ κ β (s • z) d - Lz m n (s • z) d =
      β / (m-n) * (n * R ^ (-m) * (s ^ (-m) * rem χ (m/2) w κ (s⁻¹ • y)) -
        m * R ^ (-n) * (s ^ (-n) * rem χ (n/2) w κ (s⁻¹ • y))) := by
  intro R w y
  have hR : 0 < R := norm_pos_iff.mpr hz
  have hw : ‖w‖ = 1 := by
    rw [show w = R⁻¹ • z from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hR.ne'
  have hz' : (s * R) • w = s • z := by
    rw [← smul_smul, show R • w = z from smul_inv_smul₀ hR.ne' z]
  have hd : (κ * √β * (s * R)) • (s⁻¹ • y) = d := by
    rw [smul_smul, show κ * √β * (s * R) * s⁻¹ = κ * √β * R by field_simp]
    exact smul_inv_smul₀ (by positivity : κ * √β * R ≠ 0) d
  have h := Wz_scaled m n χ hk hb (mul_pos hs hR) hw (s⁻¹ • y)
  rw [hz', hd, Real.mul_rpow hs.le hR.le, Real.mul_rpow hs.le hR.le] at h
  rw [h]
  ring

/-- The error is small in the same norm as the quadratic bond estimate.
The bound also applies outside the support of the cutoff. -/
theorem remainder_deriv (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ {κ β : ℝ}, 0 < κ → κ ≤ k → 0 < β →
      ∀ z d : Plane, z ≠ 0 → ∃ E : ℝ,
        HasDerivAt (fun s : ℝ => Wz m n χ κ β (s • z) d - Lz m n (s • z) d) E 1 ∧
        |E| ≤ ε * decay m n z * (‖d‖ / ‖z‖) ^ 2 := by
  have hn' : 0 < n := by linarith
  have hm' := hn'.trans hm
  have hmn := sub_pos.mpr hm
  let e := ε * (m-n) / m
  have he' : 0 < e := by unfold e; positivity
  obtain ⟨km, hkm, h₁⟩ := ray_small hχ hm' he'
  obtain ⟨kn, hkn, h₂⟩ := ray_small hχ hn' he'
  refine ⟨min km kn, lt_min hkm hkn, ?_⟩
  intro κ β hk hk' hb z d hz
  have hR := norm_pos_iff.mpr hz
  let w := ‖z‖⁻¹ • z
  let y := (κ * √β * ‖z‖)⁻¹ • d
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hR.ne']
  obtain ⟨u, hu, hu'⟩ := h₁ hk (hk'.trans (min_le_left _ _)) w hw y
  obtain ⟨v, hv, hv'⟩ := h₂ hk (hk'.trans (min_le_right _ _)) w hw y
  have hd := ((hu.const_mul (n * ‖z‖ ^ (-m))).fun_sub
    (hv.const_mul (m * ‖z‖ ^ (-n)))).const_mul (β / (m-n))
  refine ⟨_, hd.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs
    exact scaled_remainder m n χ hk hb z d hz hs
  have h : |n * ‖z‖ ^ (-m) * u - m * ‖z‖ ^ (-n) * v| ≤
      m * decay m n z * (e * κ ^ 2 * ‖y‖ ^ 2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < n * ‖z‖ ^ (-m)), abs_mul,
      abs_of_pos (by positivity : 0 < m * ‖z‖ ^ (-n))]
    have h' : n * ‖z‖ ^ (-m) ≤ m * ‖z‖ ^ (-m) := mul_le_mul_of_nonneg_right hm.le (by positivity)
    exact (add_le_add (mul_le_mul h' hu' (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ m * ‖z‖ ^ (-n)))).trans_eq
        (by unfold decay; ring)
  rw [abs_mul, abs_of_pos (by positivity : 0 < β / (m-n))]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ β / (m-n))).trans_eq ?_
  have hs := Real.sqrt_pos.mpr hb
  unfold e y
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp
  rw [Real.sq_sqrt hb.le, mul_comm β]

theorem bond_deriv (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (ha : 0 < a) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ {κ β ℓ : ℝ}, 0 < κ → κ ≤ k → 0 < β → a ≤ ℓ →
      ∀ v : NZ, ∀ d : Plane, ∃ E : ℝ,
        HasDerivAt (fun s : ℝ => Wz m n χ κ β (triPoint (s * ℓ) v.1) d -
          Q m n (s * ℓ) v d / 2) E 1 ∧ |E| ≤ ε * (wt n v * ‖d‖ ^ 2) := by
  let D := (a ^ (-m) + a ^ (-n)) / a ^ 2
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨k, hk, h⟩ := remainder_deriv hn hm hχ (div_pos he hD)
  refine ⟨k, hk, ?_⟩
  intro κ β ℓ hκ hκ' hb hl v d
  have hl' := ha.trans_le hl
  obtain ⟨E, hE, hE'⟩ := h hκ hκ' hb _ d (triPoint_ne_zero hl' v.2)
  refine ⟨E, hE.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs
    rw [← LJ.Low.triPoint_scale, Lz_eq _ _ (triPoint_ne_zero (mul_pos hs hl') v.2)]
    rfl
  rw [mul_assoc (ε / D)] at hE'
  refine hE'.trans ((mul_le_mul_of_nonneg_left (decay_scaled hn hm ha hl v d)
    (div_pos he hD).le).trans_eq ?_)
  rw [← mul_assoc, div_mul_cancel₀ _ hD.ne']

end LJ.Exp.Vibration.Stress
