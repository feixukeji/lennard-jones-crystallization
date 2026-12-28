import LJExp.Vibration.Ensemble

/-! # Point moments under the nonlinear torus law

Apply the midpoint integral inequality to opposite linear tilts. Central inversion
about the observation site equates the two integrals without an extra mean assumption.
-/

open MeasureTheory Filter Topology

namespace LJ.Exp.Vibration
open LJ LJ.Low

noncomputable section

variable {M : ℕ} [NeZero M] {m n κ β ℓ c : ℝ} {χ : ℝ → ℝ}

private lemma exp_square (x : ℝ) : x ^ 2 ≤ 4 * (Real.exp x + Real.exp (-x)) := by
  have h := Real.add_one_le_exp (|x| / 2)
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ |x| / 2) (show |x| / 2 ≤ _ by
    exact le_trans (by linarith : |x| / 2 ≤ |x| / 2 + 1) h) 2
  rw [div_pow, sq_abs, pow_two (Real.exp _), ← Real.exp_add, add_halves] at h₁
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h₁
    linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos hx] at h₁
    linarith [Real.exp_pos x]

private lemma coord_le (u : Tor M → Plane) (i : Tor M) (j : Fin 2) :
    (u i j) ^ 2 ≤ massSq u := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (u i) j) 2
  rw [Real.norm_eq_abs, sq_abs] at h
  exact h.trans (Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private lemma tilted_integrable
    (hh : Continuous (energy m n χ κ β ℓ M)) (hn : ∀ u, 0 ≤ Kper m n χ κ β ℓ M u)
    (i : Tor M) (j : Fin 2) (t : ℝ) :
    Integrable (fun u => Real.exp (t * u i j - energy m n χ κ β ℓ M u)) := by
  have hp := mass_pos M
  have hg := (integrable_mass (ι := Tor M) (half_pos hp)).const_mul (Real.exp (t ^ 2 / mass M))
  refine hg.mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp, energy]
  have h₁ : t * u i j ≤ t ^ 2 / mass M + mass M * (u i j) ^ 2 / 4 := by
    field_simp
    nlinarith [sq_nonneg (2 * t - mass M * u i j)]
  change _ ≤ t ^ 2 / mass M + -(mass M / 2 * massSq u / 2)
  linarith only [h₁, hn u, mul_le_mul_of_nonneg_left (coord_le u i j) hp.le]

private lemma tilted_bound (hc : 0 < c)
    (hh : Continuous (energy m n χ κ β ℓ M)) (hn : ∀ u, 0 ≤ Kper m n χ κ β ℓ M u)
    (hi : Integrable (weight m n χ κ β ℓ M))
    (hs : ∀ u v : Tor M → Plane, c * gradSq v ≤
      Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u)
    (i : Tor M) (j : Fin 2) (t : ℝ) (ht : t ^ 2 = pen c M) :
    ∫ u, Real.exp (t * u i j - energy m n χ κ β ℓ M u) ≤
      Real.exp 1 * Z m n χ κ β ℓ M := by
  let H := energy m n χ κ β ℓ M
  let f := fun s : ℝ => fun u : Tor M → Plane => Real.exp (s * u i j - H u)
  let g := fun u => Real.exp 1 * weight m n χ κ β ℓ M u
  have cf (s : ℝ) : Continuous (f s) := by unfold f H; fun_prop
  have cg : Continuous g := by unfold g weight; fun_prop
  have hmid (x y : Tor M → Plane) :
      f t x * f (-t) y ≤ g ((2 : ℝ)⁻¹ • (x + y)) ^ 2 := by
    unfold f H g weight
    rw [← Real.exp_add, ← Real.exp_add, pow_two, ← Real.exp_add, Real.exp_le_exp]
    have h := energy_mid hc hs i j x y
    rw [← ht] at h
    linarith only [h, sq_nonneg (t * (x i j - y i j) - 1 / 2)]
  have h := Transport.midpoint_haar (cf t) (cf (-t)) cg
    (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    (fun _ => mul_pos (Real.exp_pos _) (Real.exp_pos _))
    (tilted_integrable hh hn i j t) (tilted_integrable hh hn i j (-t))
    (hi.const_mul (Real.exp 1)) le_rfl le_rfl (fun _ => (Real.exp_pos _).le) hmid
  have he : ∫ u, f (-t) u = ∫ u, f t u := by
    rw [← integral_reflect i (f t)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [f, H]
    rw [energy_reflect]
    simp [reflect]
  have hg : ∫ u, g u = Real.exp 1 * Z m n χ κ β ℓ M := integral_const_mul _ _
  change (∫ u, f t u) * (∫ u, f (-t) u) ≤ (∫ u, g u) ^ 2 at h
  rw [he, ← pow_two, hg] at h
  exact (pow_le_pow_iff_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le)
    (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)) two_ne_zero).mp h

/-- Pointwise second moments in unnormalised form, uniform in the site. -/
theorem point_moment (hc : 0 < c)
    (hh : Continuous (energy m n χ κ β ℓ M)) (hn : ∀ u, 0 ≤ Kper m n χ κ β ℓ M u)
    (hi : Integrable (weight m n χ κ β ℓ M))
    (hs : ∀ u v : Tor M → Plane, c * gradSq v ≤
      Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u)
    (i : Tor M) :
    Integrable (fun u => weight m n χ κ β ℓ M u * ‖u i‖ ^ 2) ∧
    (∫ u, weight m n χ κ β ℓ M u * ‖u i‖ ^ 2) ≤
      (512 * Real.exp 1 / min c 1) * (M : ℝ) ^ (2 / 3 : ℝ) * Z m n χ κ β ℓ M := by
  let W := weight m n χ κ β ℓ M
  let t := √(pen c M)
  have hp := pen_pos hc M
  have t2 : t ^ 2 = pen c M := Real.sq_sqrt hp.le
  have coord (j : Fin 2) : Integrable (fun u => W u * (u i j) ^ 2) ∧
      (∫ u, W u * (u i j) ^ 2) ≤ (8 * Real.exp 1 / pen c M) * Z m n χ κ β ℓ M := by
    let f := fun s : ℝ => fun u : Tor M → Plane => Real.exp (s * u i j - energy m n χ κ β ℓ M u)
    have h (u) : ‖W u * (u i j) ^ 2‖ ≤ 4 / pen c M * (f t u + f (-t) u) := by
      have h₁ := mul_le_mul_of_nonneg_left (exp_square (t * u i j))
        (show 0 ≤ W u from (Real.exp_pos _).le)
      rw [mul_pow, t2] at h₁
      have h₂ (s : ℝ) : f s u = W u * Real.exp (s * u i j) := by
        unfold W f
        rw [weight, ← Real.exp_add]; congr 1; ring
      rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ W u from (Real.exp_pos _).le)
        (sq_nonneg _)), h₂, h₂,
        neg_mul, div_mul_eq_mul_div, le_div_iff₀ hp]
      linarith only [h₁]
    have h₁ := tilted_integrable hh hn i j t
    have h₂ := tilted_integrable hh hn i j (-t)
    have ig := (h₁.fun_add h₂).const_mul (4 / pen c M)
    have iw : Integrable (fun u => W u * (u i j) ^ 2) :=
      ig.mono' (by unfold W weight; fun_prop) (Eventually.of_forall h)
    refine ⟨iw, (integral_mono iw ig (fun u => (le_abs_self _).trans (h u))).trans ?_⟩
    rw [integral_const_mul, integral_add h₁ h₂]
    refine (mul_le_mul_of_nonneg_left (add_le_add (tilted_bound hc hh hn hi hs i j t t2)
      (tilted_bound hc hh hn hi hs i j (-t) (by rw [neg_sq, t2]))) (by positivity)).trans_eq ?_
    ring
  obtain ⟨i₀, h₀⟩ := coord 0
  obtain ⟨i₁, h₁⟩ := coord 1
  have e (u : Tor M → Plane) : weight m n χ κ β ℓ M u * ‖u i‖ ^ 2 =
      W u * (u i 0) ^ 2 + W u * (u i 1) ^ 2 := by rw [norm_two, mul_add]
  simp only [e]
  refine ⟨i₀.fun_add i₁, ?_⟩
  rw [integral_add i₀ i₁]
  refine (add_le_add h₀ h₁).trans_eq ?_
  rw [pen, div_div_eq_mul_div]
  ring

end
end LJ.Exp.Vibration
