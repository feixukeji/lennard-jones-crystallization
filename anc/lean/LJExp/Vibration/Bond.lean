import LJExp.Statements

/-! # The actual directional derivatives and the anharmonic remainder of `Wz`

The small parameter in the Taylor estimate is the *relative* displacement.
This allows displacements growing with the bond length.
-/

open Filter Topology

namespace LJ.Exp.Vibration

open LJ LJ.Low

variable {z d : Plane} {m n κ β : ℝ} {χ : ℝ → ℝ}

private lemma line (z d : Plane) (s : ℝ) :
    HasDerivAt (fun t : ℝ => z + t • d) d s := by
  simpa using ((hasDerivAt_id' s).smul_const d).const_add z

lemma pow_first (p : ℝ) (z d : Plane) {s : ℝ} (hs : z + s • d ≠ 0) :
    HasDerivAt (fun t : ℝ => (‖z + t • d‖ ^ 2) ^ (-p)) (pL p (z + s • d) d) s := by
  have h : ‖z + s • d‖ ^ 2 ≠ 0 := by positivity
  refine ((line z d s).norm_sq.rpow_const (p := -p) (Or.inl h)).congr_deriv ?_
  rw [Real.rpow_sub_one h, pL]
  ring

lemma pow_second (p : ℝ) (hz : z ≠ 0) (d : Plane) :
    HasDerivAt (fun t : ℝ => pL p (z + t • d) d) (bf (pH p z) d d) 0 := by
  have h : ‖z‖ ^ 2 ≠ 0 := by positivity
  have hz' : z + (0 : ℝ) • d ≠ 0 := by simpa using hz
  have hs : ‖z + (0 : ℝ) • d‖ ^ 2 ≠ 0 := by simpa using h
  have a := HasDerivAt.inner ℝ (line z d 0) (hasDerivAt_const (0 : ℝ) d)
  have b := (a.div (line z d 0).norm_sq hs).const_mul (-2 * p)
  refine ((pow_first p z d hz').mul b).congr_deriv ?_
  simp only [zero_smul, add_zero, inner_zero_right, zero_add, real_inner_self_eq_norm_sq,
    Pi.div_apply, pL, bf_pH]
  field_simp
  ring

lemma V_line (m n : ℝ) (z d : Plane) {s : ℝ} (hs : z + s • d ≠ 0) :
    HasDerivAt (fun t : ℝ => Gen.V m n ‖z + t • d‖) (LV m n (z + s • d) d) s := by
  refine ((((pow_first (m / 2) z d hs).const_mul n).sub
    ((pow_first (n / 2) z d hs).const_mul m)).div_const (m - n)).congr_of_eventuallyEq ?_
  filter_upwards [(line z d s).continuousAt.eventually_ne hs] with t ht
  exact V_pow ht m n

lemma deriv_V (m n : ℝ) (hz : z ≠ 0) (d : Plane) :
    deriv (fun s : ℝ => Gen.V m n ‖z + s • d‖) 0 = LV m n z d := by
  simpa using (V_line m n z d (s := 0) (by simpa using hz)).deriv

lemma Lz_eq (m n : ℝ) (hz : z ≠ 0) (d : Plane) :
    Lz m n z d = bf (HV m n z) d d / 2 := by
  have h : HasDerivAt (deriv (fun s : ℝ => Gen.V m n ‖z + s • d‖)) (bf (HV m n z) d d) 0 := by
    rw [bf_HV]
    refine ((((pow_second (m / 2) hz d).const_mul n).sub
      ((pow_second (n / 2) hz d).const_mul m)).div_const (m - n)).congr_of_eventuallyEq ?_
    filter_upwards [(line z d 0).continuousAt.eventually_ne
      (show z + (0 : ℝ) • d ≠ 0 by simpa using hz)] with s hs
    exact (V_line m n z d hs).deriv
  rw [Lz, iteratedDeriv_succ, iteratedDeriv_one, h.deriv]
  ring

noncomputable def decay (m n : ℝ) (z : Plane) : ℝ := ‖z‖ ^ (-m) + ‖z‖ ^ (-n)

lemma decay_nonneg (m n : ℝ) (z : Plane) : 0 ≤ decay m n z := by unfold decay; positivity

/-- Taylor remainder with the decay of the third derivative. -/
theorem relative_taylor (hn : 2 < n) (hm : n < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ z d : Plane, z ≠ 0 → ‖d‖ ≤ ‖z‖ / 4 →
      |Gen.V m n ‖z + d‖ - Gen.V m n ‖z‖ - LV m n z d - bf (HV m n z) d d / 2| ≤
        C * decay m n z * (‖d‖ / ‖z‖) ^ 3 := by
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have hmn : 0 < m - n := sub_pos.mpr hm
  obtain ⟨A, hA, ha⟩ := pow_expand (half_pos hm0)
  obtain ⟨B, hB, hb⟩ := pow_expand (half_pos hn0)
  refine ⟨(n * A + m * B + 1) / (m - n), by positivity, fun z d hz hd => ?_⟩
  have hz0 := norm_pos_iff.mpr hz
  have hzd : z + d ≠ 0 := by
    intro he
    have he' : ‖z‖ = ‖d‖ := by rw [eq_neg_of_add_eq_zero_left he, norm_neg]
    linarith
  have h1 := ha z d hz hd
  have h2 := hb z d hz hd
  have e (p : ℝ) : (‖z‖ ^ 2) ^ (-(p / 2)) = ‖z‖ ^ (-p) := by
    rw [sq_rpow _ hz0, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [e, abs_le] at h1 h2
  have hm' : 0 ≤ ‖z‖ ^ (-m) := by positivity
  have hn' : 0 ≤ ‖z‖ ^ (-n) := by positivity
  have hu : 0 ≤ (‖d‖ / ‖z‖) ^ 3 := by positivity
  have h3 : n * (A * ‖z‖ ^ (-m) * (‖d‖ / ‖z‖) ^ 3) +
      m * (B * ‖z‖ ^ (-n) * (‖d‖ / ‖z‖) ^ 3) ≤
      (n * A + m * B + 1) * decay m n z * (‖d‖ / ‖z‖) ^ 3 := by
    unfold decay
    linarith only [show 0 ≤ (n * A * ‖z‖ ^ (-n) + m * B * ‖z‖ ^ (-m) +
      ‖z‖ ^ (-n) + ‖z‖ ^ (-m)) * (‖d‖ / ‖z‖) ^ 3 by positivity]
  rw [V_pow hzd, V_pow hz, e, e, LV, bf_HV, abs_le]
  obtain ⟨a, a'⟩ := h1
  obtain ⟨b, b'⟩ := h2
  generalize ‖d‖ / ‖z‖ = t at a a' b b' h3 ⊢
  constructor <;> field_simp <;>
    linarith only [h3, mul_le_mul_of_nonneg_left a hn0.le, mul_le_mul_of_nonneg_left a' hn0.le,
      mul_le_mul_of_nonneg_left b hm0.le, mul_le_mul_of_nonneg_left b' hm0.le]

/-- The cubic gain at small displacements and the uniform `O(κ)` relative error
both hold for the cutoff energy, even where the uncut potential is singular. -/
theorem Wz_remainder (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ β : ℝ}, 0 < κ → κ ≤ 1 / 8 → 0 < β →
      ∀ z d : Plane, z ≠ 0 →
      |Wz m n χ κ β z d - Lz m n z d| ≤
        C * decay m n z * (‖d‖ / ‖z‖) ^ 2 * min (2 * κ) (‖d‖ / (√β * ‖z‖)) := by
  obtain ⟨C, hC, h⟩ := relative_taylor hn hm
  refine ⟨C, hC, ?_⟩
  intro κ β hk hk' hb z d hz
  have hz0 := norm_pos_iff.mpr hz
  have hs := Real.sqrt_pos.mpr hb
  have hnz := decay_nonneg m n z
  rw [Wz, add_sub_cancel_left, abs_mul, abs_of_nonneg (hχ.nonneg _)]
  by_cases hx : 2 ≤ ‖d‖ / (κ * √β * ‖z‖)
  · rw [hχ.zero _ hx, zero_mul]; positivity
  have hd := not_le.mp hx
  rw [div_lt_iff₀ (by positivity)] at hd
  have hr : ‖d‖ / (√β * ‖z‖) ≤ 2 * κ := by rw [div_le_iff₀ (by positivity)]; linarith
  have he : ‖(√β)⁻¹ • d‖ / ‖z‖ = ‖d‖ / (√β * ‖z‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hh : ‖(√β)⁻¹ • d‖ ≤ ‖z‖ / 4 := by
    rw [← he, div_le_iff₀ hz0] at hr
    linarith [mul_le_mul_of_nonneg_right hk' hz0.le]
  rw [deriv_V _ _ hz, Lz_eq _ _ hz, min_eq_right hr]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hχ.le_one _)).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (h _ _ hz hh) hb.le
  rw [LV_smul, bf_smul, he, ← abs_of_pos hb, ← abs_mul] at h1
  have e1 : β * (√β)⁻¹ = √β := by
    rw [← div_eq_mul_inv, div_eq_iff hs.ne', Real.mul_self_sqrt hb.le]
  have e2 : β * (√β)⁻¹ ^ 2 = 1 := by rw [inv_pow, Real.sq_sqrt hb.le, mul_inv_cancel₀ hb.ne']
  rw [abs_of_pos hb] at h1
  convert h1 using 1
  · congr 1
    linarith only [congrArg (· * LV m n z d) e1, congrArg (· * bf (HV m n z) d d) e2]
  · field_simp
    rw [Real.sq_sqrt hb.le]

end LJ.Exp.Vibration
