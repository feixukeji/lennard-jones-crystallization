import LJExp.Vibration.Stress.ResponseBound

/-! # Differentiating the massive partition function in the lattice spacing -/

open Filter Set Topology MeasureTheory
namespace LJ.Exp.Vibration.Stress
open LJ

variable {M : ℕ} [NeZero M] {m n κ β ℓ B : ℝ} {χ : ℝ → ℝ}

private lemma majorant {x y g a b : ℝ} (hB : 0 < B) (hb : 0 < b) (ha : b ≤ a)
    (hg : 0 ≤ g) (h : g ≤ B * x) :
    ‖Real.exp (-(x+y)) * g / a‖ ≤ B / b * Real.exp (-y) := by
  have ha' := hb.trans_le ha
  have hx : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have he := h.trans (mul_le_mul_of_nonneg_left hx hB.le)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    hb ha).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, show -(x+y)+x = -y by ring]
  ring

private lemma partition_deriv (hχ : IsCutoff χ) (hl : 0 < ℓ) (hB : 0 < B)
    (hi : Integrable (weight m n χ κ β ℓ M))
    (h : ∀ᶠ a in 𝓝 ℓ, ∀ u : Tor M → Plane,
      DifferentiableAt ℝ (fun r => Kper m n χ κ β r M u) a ∧
      0 ≤ compression m n χ κ β a u ∧
      compression m n χ κ β a u ≤ B * Kper m n χ κ β a M u) :
    let G := fun u : Tor M → Plane => weight m n χ κ β ℓ M u * compression m n χ κ β ℓ u
    Integrable G ∧ HasDerivAt (fun a => Z m n χ κ β a M) ((∫ u, G u) / ℓ) ℓ := by
  intro G
  let F := fun a => weight m n χ κ β a M
  let D := fun a u => F a u * compression m n χ κ β a u / a
  let S := {a : ℝ | ℓ / 2 < a ∧ ∀ u : Tor M → Plane,
      DifferentiableAt ℝ (fun r => Kper m n χ κ β r M u) a ∧
      0 ≤ compression m n χ κ β a u ∧
      compression m n χ κ β a u ≤ B * Kper m n χ κ β a M u}
  have hs : S ∈ 𝓝 ℓ := (eventually_gt_nhds (half_lt_self hl)).and h
  have hd (a : ℝ) (ha : a ∈ S) (u : Tor M → Plane) :
      HasDerivAt (fun r => F r u) (D a u) a := by
    have ha' := (half_pos hl).trans ha.1
    have hd' := (((ha.2 u).1.hasDerivAt.add_const (mass M * massSq u / 2)).neg).exp
    refine hd'.congr_deriv ?_
    unfold D F weight energy compression
    rw [mul_div_assoc _ _ a, neg_div, mul_div_cancel_left₀ _ ha'.ne']
    rfl
  have hm (a : ℝ) : Measurable (F a) := by
    have hK := measurable_Kper m n κ β a hχ M
    unfold F weight energy massSq
    fun_prop
  have hm' : AEStronglyMeasurable (D ℓ) volume := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] ℓ)
      (f := fun a u => slope (fun r => F r u) ℓ a) (fun a => ?_)
      (ae_of_all _ fun u => (hd ℓ (mem_of_mem_nhds hs) u).tendsto_slope)
    simp only [slope_def_field]
    exact (((hm a).sub (hm ℓ)).div_const _).aestronglyMeasurable
  have hbound (u : Tor M → Plane) (a : ℝ) (ha : a ∈ S) :
      ‖D a u‖ ≤ B / (ℓ/2) * Real.exp (-(mass M * massSq u / 2)) :=
    majorant hB (half_pos hl) ha.1.le (ha.2 u).2.1 (ha.2 u).2.2
  obtain ⟨hi', hd'⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    hs (Eventually.of_forall fun a => (hm a).aestronglyMeasurable) hi hm'
    (ae_of_all _ hbound) ((integrable_mass (mass_pos M)).const_mul (B / (ℓ/2)))
    (ae_of_all _ fun u a ha => hd a ha u)
  have e : D ℓ = fun u => G u / ℓ := rfl
  rw [e, integral_div] at hd'
  refine ⟨(hi'.mul_const ℓ).congr (ae_of_all _ fun u => ?_), hd'⟩
  exact div_mul_cancel₀ _ hl.ne'

/-- An identity and bound at any spacing having a common relative energy
bound on the compression throughout a neighbourhood. -/
theorem local_response (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1 / 8)
    (hb : 0 < β) (hl : 0 < ℓ) (hB : 0 < B)
    (h : ∀ᶠ a in 𝓝 ℓ, ∀ u : Tor M → Plane,
      DifferentiableAt ℝ (fun r => Kper m n χ κ β r M u) a ∧
      0 ≤ compression m n χ κ β a u ∧
      compression m n χ κ β a u ≤ B * Kper m n χ κ β a M u)
    (hh : ∀ u : Tor M → Plane, 2 * energy m n χ κ β ℓ M ((2 : ℝ)⁻¹ • u) ≤
      energy m n χ κ β ℓ M u) :
    let T := energy m n χ κ β ℓ M
    Integrable (compression m n χ κ β ℓ) (Pinned.density T) ∧
    DifferentiableAt ℝ (fun a => free m n χ κ β a M) ℓ ∧
    ℓ * deriv (fun a => free m n χ κ β a M) ℓ =
      Pinned.average T (compression m n χ κ β ℓ) / (M:ℝ)^2 ∧
    ℓ * deriv (fun a => free m n χ κ β a M) ℓ ∈ Icc 0 (4 * B * Real.log 2) := by
  intro T
  have hc (u) := (h.self_of_nhds u).2
  have h₀ (u) : 0 ≤ Kper m n χ κ β ℓ M u :=
    nonneg_of_mul_nonneg_right ((hc u).1.trans (hc u).2) hB
  have hZ := integral_finite m n hχ hk hk' hb hl (mass_pos M) M h₀
  rw [← weight_eq] at hZ
  have hz : 0 < Z m n χ κ β ℓ M := hZ.2
  obtain ⟨hi, hd⟩ := partition_deriv hχ hl hB hZ.1 h
  have hw : Measurable (weight m n χ κ β ℓ M) := by
    rw [weight_eq]
    exact (continuous_integrand m n hχ hk hk' hb hl _ _).measurable
  obtain ⟨hint, he⟩ := law_calc hw (fun u => Real.exp_pos _) hi
  have hf := (hd.log hz.ne').div_const ((M:ℝ)^2)
  have heq : ℓ * deriv (fun a => free m n χ κ β a M) ℓ =
      (∫ u, weight m n χ κ β ℓ M u * compression m n χ κ β ℓ u) / Z m n χ κ β ℓ M /
        (M:ℝ)^2 := by
    unfold free
    rw [hf.deriv]
    field_simp
  refine ⟨hint, hf.differentiableAt, ?_, ?_⟩
  · rw [heq, Pinned.average, ← he]
    rfl
  · rw [heq]
    refine mean_bound (T := T) (g := compression m n χ κ β ℓ) hB hZ.1 hz hi
      (fun u => ⟨(hc u).1, (hc u).2.trans (mul_le_mul_of_nonneg_left ?_ hB.le)⟩) hh
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (mass_pos M).le (massSq_nonneg u))
      (by norm_num))

end LJ.Exp.Vibration.Stress
