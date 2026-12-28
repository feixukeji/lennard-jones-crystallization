import LJExp.ExcessDensity

/-!
# A density estimate from the static excess

The two test spacings have zero-temperature chemical potentials
`μ ± √T`. This estimate needs no information about the maximizer of
the anharmonic reference pressure.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace LJ.Exp
open LJ LJ.Low LJ.Local LJ.LowStatement

variable {m n t s β μ : ℝ} {P : Measure Config}

theorem grand_nonneg (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (hP : IsGibbs m n β μ P) (ht : 1 ≤ t) :
    0 ≤ energyDensity m n P - muT m n t * (density P).toReal + pT m n t := by
  obtain ⟨_, hC, h⟩ := defect_le_excess hn hm one_pos one_pos
  exact nonneg_of_mul_nonneg_right (ENNReal.toReal_nonneg.trans (h t ht hb hP)) hC

/-- The support inequality in either order of the two compressions. -/
theorem crystal_support (hn : 2 < n) (hm : n < m) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    pT m n s + rT m n s * (muT m n t - muT m n s) ≤ pT m n t := by
  have eq : pT m n s + rT m n s * (muT m n t - muT m n s) =
      rT m n s * (muT m n t - eT m n s) := by unfold pT muT; ring
  rw [eq]
  rcases le_total s t with h | h
  · exact pT_max hn hm hs h
  have hn0 : 0 < n := by linarith
  let f := fun x : ℝ => x ^ (2 / n) * (muT m n t - eT m n x)
  have hd : ∀ x ∈ Icc t s, HasDerivAt f
      (2 / n * x ^ (2 / n - 1) * (muT m n t - muT m n x)) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    refine ((Real.hasDerivAt_rpow_const (p := 2 / n) (Or.inl hx0.ne')).mul
      ((hasDerivAt_eT hn hm hx0).const_sub (muT m n t))).congr_deriv ?_
    conv_rhs =>
      arg 2; arg 2; rw [muT, gT, (hasDerivAt_eT hn hm hx0).deriv]
    rw [Real.rpow_sub_one hx0.ne' (2 / n)]
    field_simp
    ring
  have hmono : AntitoneOn f (Icc t s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun x hx =>
      (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have htx := (interior_subset hx).1
    have hx0 : 0 < x := by linarith
    rw [(hd x (interior_subset hx)).deriv]
    have hm' := muT_rate hn hm ht htx
    have h0 : 0 ≤ |Gen.e m n| * (m / 2) * (x - t) :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) (sub_nonneg.mpr htx)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left
    (hmono (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h) (rT_pos hn hm one_pos).le
  unfold f at h1
  rw [← mul_assoc, ← mul_assoc, ← rT_eq (by linarith), ← rT_eq (by linarith)] at h1
  refine h1.trans (le_of_eq ?_)
  unfold pT muT
  ring

theorem density_rate (hn : 2 < n) (hm : n < m) {μ₁ μ₂ : ℝ}
    (hμ : Gen.e m n < μ₁) (hi : μ₁ ≤ μ₂) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ β : ℝ, b ≤ β → ∀ t : ℝ, 1 < t →
    muT m n t ∈ Icc μ₁ μ₂ → ∀ P : Measure Config, IsGibbs m n β (muT m n t) P →
      |(density P).toReal - rT m n t| ≤ C * √(1 / β) := by
  obtain ⟨u, ⟨hu, hu'⟩, -⟩ := exists_unique_t hn hm hμ
  obtain ⟨v, ⟨hv, hv'⟩, -⟩ := exists_unique_t hn hm (hμ.trans_le hi)
  obtain ⟨b, hb, he⟩ := grand_excess_le hn hm hu hv
  have hlim : Tendsto (fun β : ℝ => √(1 / β)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).sqrt
  obtain ⟨b', hb'⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (sub_pos.mpr hμ)))
  let c := |Gen.e m n| * (m / 2)
  have hc : 0 < c := mul_pos (abs_e hn hm).2 (by linarith)
  let D := rT m n 1 / c
  have hD := div_pos (rT_pos hn hm one_pos) hc
  let A := 2 * (2 + rT m n v * Real.log 2)
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hrv := rT_pos hn hm (zero_lt_one.trans hv)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A + D, max b b', add_pos hA hD, hb.trans_le (le_max_left _ _), ?_⟩
  intro β hβ t ht htμ P hP
  have hβ₁ := (le_max_left _ _).trans hβ
  have hβ₀ := hb.trans_le hβ₁
  let k := √(1 / β)
  have hk : 0 < k := by unfold k; positivity
  have hk' : k < μ₁ - Gen.e m n := hb' β ((le_max_right _ _).trans hβ)
  have htt : t ∈ Icc u v := ⟨Rescale.mu_strict hn hm hu ht (hu'.le.trans htμ.1),
    Rescale.mu_strict hn hm ht hv (htμ.2.trans hv'.ge)⟩
  have hrt : rT m n t ≤ rT m n v := by
    rw [rT_eq (zero_lt_one.trans ht), rT_eq (zero_lt_one.trans hv)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) htt.2 (by positivity))
      (rT_pos hn hm one_pos).le
  have hex : energyDensity m n P - muT m n t * (density P).toReal + pT m n t ≤ A * k ^ 2 := by
    rw [show k ^ 2 = 1 / β from Real.sq_sqrt (by positivity), ← mul_div_assoc, mul_one]
    refine (he β hβ₁ t htt P hP).trans ?_
    unfold A
    gcongr
  have hrate (x y : ℝ) (hx : 1 < x) (hy : 1 < y)
      (heq : muT m n y - muT m n x = k) : rT m n y - rT m n x ≤ D * k := by
    have hxy := Rescale.mu_strict hn hm hx hy (by linarith)
    have h1 : c * (y - x) ≤ k := (muT_rate hn hm hx.le hxy).trans_eq heq
    refine (rT_rate hn hm hx.le hxy).trans ?_
    rw [show D * k = rT m n 1 * (k / c) by unfold D; ring]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hc).mpr (by linarith)) (rT_pos hn hm one_pos).le
  obtain ⟨l, ⟨hl, hml⟩, -⟩ := exists_unique_t hn hm
    (show Gen.e m n < muT m n t - k by linarith [htμ.1])
  obtain ⟨r, ⟨hr, hmr⟩, -⟩ := exists_unique_t hn hm
    (show Gen.e m n < muT m n t + k by linarith [htμ.1])
  have step (x : ℝ) (hx : 1 < x) :
      (muT m n x - muT m n t) * ((density P).toReal - rT m n x) ≤ A * k ^ 2 := by
    linarith only [hex, grand_nonneg hn hm hβ₀ hP hx.le, crystal_support hn hm hx.le ht.le]
  have h1 := step l hl
  have h2 := step r hr
  rw [hml] at h1
  rw [hmr] at h2
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hk
    linarith only [h1, mul_le_mul_of_nonneg_left (hrate l t hl ht (by linarith)) hk.le]
  · apply le_of_mul_le_mul_left _ hk
    linarith only [h2, mul_le_mul_of_nonneg_left (hrate t r ht hr (by linarith)) hk.le]

end LJ.Exp
