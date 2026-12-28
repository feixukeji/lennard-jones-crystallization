import LJExp.Vibration.Main

/-!
# Uniform boundedness of the thermodynamic vibrational integral

The convergence estimate has a constant independent of `β`. Consequently
one fixed large period suffices. At this period compare with two fixed
Gaussian densities, keeping the mass in both integrals.
-/

open Filter Set MeasureTheory
noncomputable section
namespace LJ.Exp.Reference
open LJ Vibration

variable {m n κ β ℓ tp C : ℝ} {χ : ℝ → ℝ} {M : ℕ} [NeZero M]

lemma grad_le (u : Tor M → Plane) : gradSq u ≤ 8 * massSq u := by
  have h (a : Low.Site) : ∑ i, ‖diff u a i‖ ^ 2 ≤ 4 * massSq u := by
    refine (Finset.sum_le_sum (fun i _ => norm_sq_sub_le (u (i + offset M a)) (u i))).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h₁ : ∑ i, ‖u (i + offset M a)‖ ^ 2 = massSq u :=
      Equiv.sum_comp (Equiv.addRight (offset M a)) (fun i => ‖u i‖ ^ 2)
    rw [h₁, massSq]; ring
  exact (add_le_add (h (1,0)) (h (0,1))).trans_eq (by ring)

def gauss (M : ℕ) [NeZero M] (b : ℝ) (u : Tor M → Plane) :=
  Real.exp (-(b * massSq u / 2))

lemma gauss_pos {b : ℝ} (hb : 0 < b) (M : ℕ) [NeZero M] :
    0 < ∫ u, gauss M b u := by
  have h : Continuous (gauss M b) := by unfold gauss massSq; fun_prop
  exact integral_pos_of_integrable_nonneg_nonzero h (integrable_mass hb)
    (fun _ => (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'

def gaussFree (M : ℕ) [NeZero M] (b : ℝ) := Real.log (∫ u, gauss M b u) / (M : ℝ) ^ 2

lemma sandwich (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1 / 8) (hb : 0 < β)
    (hl : 0 < ℓ) (hC : 0 < C)
    (h : ∀ u, 0 ≤ Kper m n χ κ β ℓ M u ∧ Kper m n χ κ β ℓ M u ≤ C * gradSq u) :
    gaussFree M (mass M + 16 * C) ≤ free m n χ κ β ℓ M ∧
    free m n χ κ β ℓ M ≤ gaussFree M (mass M) := by
  have hp := mass_pos M
  have hp' : 0 < mass M + 16 * C := by positivity
  obtain ⟨hi, hz⟩ := integral_finite m n hχ hk hk' hb hl hp M (fun u => (h u).1)
  rw [← weight_eq] at hi hz
  constructor
  · refine div_le_div_of_nonneg_right (Real.log_le_log (gauss_pos hp' M)
      (integral_mono (integrable_mass hp') hi (fun u => ?_))) (sq_nonneg _)
    change gauss M _ u ≤ Vibration.weight _ _ _ _ _ _ _ u
    rw [gauss, Vibration.weight, Real.exp_le_exp, Vibration.energy]
    linarith only [(h u).2, mul_le_mul_of_nonneg_left (grad_le u) hC.le]
  · refine div_le_div_of_nonneg_right (Real.log_le_log hz
      (integral_mono hi (integrable_mass hp) (fun u => ?_))) (sq_nonneg _)
    change Vibration.weight _ _ _ _ _ _ _ u ≤ gauss M _ u
    rw [gauss, Vibration.weight, Real.exp_le_exp, Vibration.energy]
    linarith only [(h u).1]

/-- The entire spacing interval and all positive inverse temperatures. -/
theorem bounded (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η₀ A : ℝ, 0 < κ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ 0 < A ∧
    ∀ {κ β t : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < β → t ∈ Icc (1 - η₀) tp →
      |fBeta m n χ κ β (ell m n t)| ≤ A := by
  obtain ⟨k₁, e₁, c, C, hk₁, hk', he₁, he', hc, hC, h₁⟩ := torus_coercive hn hm hχ htp
  obtain ⟨k₂, e₂, D, hk₂, he₂, -, hD, b, h₂⟩ := fB_limit hn hm hχ htp
  obtain ⟨k, h, hkb⟩ := ((period_tendsto.eventually h₁).and (eventually_ge_atTop b)).exists
  let M := 100 * (k + 1)
  have hp := Vibration.rate_pos k
  have he := lt_min he₁ he₂
  refine ⟨min k₁ k₂, min e₁ e₂, |gaussFree M (mass M + 16 * C)| +
    |gaussFree M (mass M)| + D * Vibration.rate k, lt_min hk₁ hk₂, he,
    (min_le_left _ _).trans he', by positivity, ?_⟩
  intro κ β t hk hk₀ hb ht
  obtain ⟨hk₁', hk₂'⟩ := le_min_iff.mp hk₀
  have ht₁ : t ∈ Icc (1 - e₁) tp := ⟨(sub_le_sub_left (min_le_left _ _) 1).trans ht.1, ht.2⟩
  have hL := ell_pos hn hm (show 0 < t by linarith [ht₁.1])
  have hf := sandwich (M := M) hχ hk (hk₁'.trans hk') hb hL hC (fun u =>
    ⟨(mul_nonneg hc.le (gradSq_nonneg u)).trans (h hk hk₁' hb ht₁ u).1,
      (h hk hk₁' hb ht₁ u).2⟩)
  have hg := (h₂ hk hk₂' he (min_le_right _ _) hb).2 k hkb t ht
  rw [fB_eq] at hg
  have hf' : |free m n χ κ β (ell m n t) M| ≤
      |gaussFree M (mass M + 16 * C)| + |gaussFree M (mass M)| := by
    rw [abs_le]
    exact ⟨le_trans (neg_le_neg (le_add_of_nonneg_right (abs_nonneg _)))
      ((neg_abs_le _).trans hf.1), hf.2.trans ((le_abs_self _).trans
        (le_add_of_nonneg_left (abs_nonneg _)))⟩
  rw [abs_sub_comm] at hg
  exact (abs_sub_abs_le_abs_sub _ _ |>.trans hg |> sub_le_iff_le_add.mp).trans
    ((add_le_add_right hf' _).trans_eq (add_comm _ _))

end LJ.Exp.Reference
