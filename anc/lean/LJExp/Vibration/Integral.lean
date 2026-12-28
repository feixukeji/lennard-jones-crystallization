import LJExp.Vibration.Coercive

/-! # The finite-volume vibrational integral

The apparent collision singularity in the exact energy lies in the open region
where the cutoff is zero. The mass term is an integrable majorant, independent of
the spacing throughout the interval of uniform coercivity.
-/

open Filter Set Topology MeasureTheory

namespace LJ.Exp.Vibration
open LJ LJ.Low

variable {m n κ β ℓ η tp : ℝ} {χ : ℝ → ℝ} {M : ℕ} [NeZero M]

section
variable {X : Type*} [TopologicalSpace X] {a : X} {z d : X → Plane}

lemma cont_V (m n : ℝ) (hz : ContinuousAt z a) (h : z a ≠ 0) :
    ContinuousAt (fun b => Gen.V m n ‖z b‖) a := by
  have h₀ := norm_ne_zero_iff.mpr h
  exact (((hz.norm.rpow_const (Or.inl h₀)).const_mul n).sub
    ((hz.norm.rpow_const (Or.inl h₀)).const_mul m)).div_const _

lemma cont_LV (m n : ℝ) (hz : ContinuousAt z a) (hd : ContinuousAt d a) (h : z a ≠ 0) :
    ContinuousAt (fun b => LV m n (z b) (d b)) a := by
  have h₀ : ‖z a‖ ^ 2 ≠ 0 := by positivity
  have hp (p : ℝ) : ContinuousAt (fun b => pL p (z b) (d b)) a :=
    ((hz.norm.pow 2).rpow_const (Or.inl h₀)).mul
      (((hz.inner (𝕜 := ℝ) hd).div (hz.norm.pow 2) h₀).const_mul _)
  exact (((hp _).const_mul n).sub ((hp _).const_mul m)).div_const _

lemma cont_Lz (m n : ℝ) (hz : ContinuousAt z a) (hd : ContinuousAt d a) (h : z a ≠ 0) :
    ContinuousAt (fun b => Lz m n (z b) (d b)) a := by
  have h₁ : ContinuousAt (fun b => bf (HV m n (z b)) (d b) (d b) / 2) a := by
    apply ContinuousAt.div_const
    unfold bf
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    have he (i) : ContinuousAt (fun b => d b i) a :=
      (PiLp.continuous_apply _ _ i).continuousAt.comp hd
    exact ((he i).mul (he j)).mul ((continuousAt_HV m n h i j).comp hz)
  exact h₁.congr ((hz.eventually_ne h).mono fun b hb => (Lz_eq m n hb _).symm)

lemma cont_Wz (m n : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1 / 8)
    (hb : 0 < β) (hz : ContinuousAt z a) (hd : ContinuousAt d a) (h : z a ≠ 0) :
    ContinuousAt (fun b => Wz m n χ κ β (z b) (d b)) a := by
  have hs := Real.sqrt_pos.mpr hb
  have h₀ := norm_pos_iff.mpr h
  let r := fun b => ‖d b‖ / (κ * √β * ‖z b‖)
  have hr : ContinuousAt r a := hd.norm.div (hz.norm.const_mul _) (by positivity)
  have hL := cont_Lz m n hz hd h
  by_cases h₂ : 2 < r a
  · refine hL.congr ?_
    filter_upwards [hr.eventually (lt_mem_nhds h₂)] with b hbr
    rw [Wz, hχ.zero _ hbr.le, zero_mul, add_zero]
  have h₃ : z a + (√β)⁻¹ • d a ≠ 0 := by
    intro he
    have h₄ : ‖z a‖ = (√β)⁻¹ * ‖d a‖ := by
      rw [eq_neg_of_add_eq_zero_left he, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    apply h₂
    unfold r
    rw [lt_div_iff₀ (by positivity)]
    rw [inv_mul_eq_div, eq_div_iff hs.ne'] at h₄
    nlinarith [mul_le_mul_of_nonneg_right hk' (show 0 ≤ √β * ‖z a‖ by positivity), mul_pos hs h₀]
  have hv := cont_V m n (hz.add (hd.const_smul (√β)⁻¹)) h₃
  have hlin := cont_LV m n hz hd h
  have hc := hχ.smooth.continuous.continuousAt.comp hr
  refine (hL.add (hc.mul ((((hv.sub (cont_V m n hz h)).const_mul β).sub
    (hlin.const_mul √β)).sub hL))).congr ?_
  filter_upwards [hz.eventually_ne h] with b hb'
  simp only [Wz, deriv_V _ _ hb', Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply,
    Function.comp_apply, r]

lemma cont_Kper (m n : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1 / 8) (hb : 0 < β)
    {l : X → ℝ} {u : X → Tor M → Plane} (hl : ContinuousAt l a) (hu : ContinuousAt u a)
    (h : 0 < l a) : ContinuousAt (fun b => Kper m n χ κ β (l b) M (u b)) a := by
  simp only [Kper_eq]
  apply ContinuousAt.const_mul
  refine tendsto_finsetSum _ fun v _ => tendsto_finsetSum _ fun i _ => ?_
  refine cont_Wz m n hχ hk hk' hb (z := fun b => triPoint (l b) v.1)
    (d := fun b => diff (u b) v.1 i) ?_ ?_ (triPoint_ne_zero h v.2)
  · simp_rw [Local.triPoint_smul (l _)]
    exact hl.smul continuousAt_const
  · exact ((continuousAt_apply _ _).comp hu).sub ((continuousAt_apply _ _).comp hu)

end

lemma integrable_plane {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : Plane => Real.exp (-b * ‖z‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (b : ℂ)) (by simpa using hb) 0 (0 : Plane)).norm
  simpa only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.norm_exp, Complex.ofReal_re] using h

lemma integrable_mass {ι : Type} [Fintype ι] {b : ℝ} (hb : 0 < b) :
    Integrable (fun u : ι → Plane => Real.exp (-(b * (∑ i, ‖u i‖ ^ 2) / 2))) := by
  have h := Integrable.fintype_prod (μ := fun _ : ι => volume)
    (f := fun _ z => Real.exp (-(b / 2) * ‖z‖ ^ 2)) fun _ => integrable_plane (half_pos hb)
  refine h.congr (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← Real.exp_sum, ← Finset.mul_sum]
  congr 1; ring

noncomputable def integrand (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ b : ℝ) (M : ℕ) [NeZero M]
    (u : Tor M → Plane) :=
  Real.exp (-Kper m n χ κ β ℓ M u - b * (∑ i, ‖u i‖ ^ 2) / 2)

lemma continuous_integrand (m n : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1 / 8)
    (hb : 0 < β) (hl : 0 < ℓ) (b : ℝ) (M : ℕ) [NeZero M] :
    Continuous (integrand m n χ κ β ℓ b M) := by
  have hK : Continuous (Kper m n χ κ β ℓ M) := continuous_iff_continuousAt.mpr fun _ =>
    cont_Kper m n hχ hk hk' hb continuousAt_const continuousAt_id hl
  unfold integrand
  fun_prop

lemma integrand_bound {b : ℝ} {u : Tor M → Plane} (h : 0 ≤ Kper m n χ κ β ℓ M u) :
    ‖integrand m n χ κ β ℓ b M u‖ ≤ Real.exp (-(b * (∑ i, ‖u i‖ ^ 2) / 2)) := by
  rw [integrand, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  linarith

theorem integral_finite (m n : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1 / 8)
    (hb : 0 < β) (hl : 0 < ℓ) {b : ℝ} (hp : 0 < b) (M : ℕ) [NeZero M]
    (h : ∀ u, 0 ≤ Kper m n χ κ β ℓ M u) :
    Integrable (integrand m n χ κ β ℓ b M) ∧ 0 < ∫ u, integrand m n χ κ β ℓ b M u := by
  have hc := continuous_integrand m n hχ hk hk' hb hl b M
  have hi := (integrable_mass hp).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun u => integrand_bound (h u))
  exact ⟨hi, integral_pos_of_integrable_nonneg_nonzero hc hi (fun _ => (Real.exp_pos _).le)
    (x := 0) (Real.exp_pos _).ne'⟩

lemma fB_continuous (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ)
    (hk : 0 < κ) (hk' : κ ≤ 1 / 8) (hb : 0 < β) (k : ℕ) {s : Set ℝ}
    (hs : ∀ t ∈ s, 0 < t)
    (h : ∀ t ∈ s, ∀ u, 0 ≤ Kper m n χ κ β (ell m n t) (100 * (k + 1)) u) :
    ContinuousOn (fun t => fB m n χ κ β k (ell m n t)) s := by
  let N := 100 * (k + 1)
  let b := ((k : ℝ) + 1)⁻¹ ^ 2
  have hp : 0 < b := by unfold b; positivity
  let F := fun t => integrand m n χ κ β (ell m n t) b N
  have hi (t) (ht : t ∈ s) := integral_finite m n hχ hk hk' hb
    (ell_pos hn hm (hs t ht)) hp N (h t ht)
  have hc : ContinuousOn (fun t => ∫ u, F t u) s := by
    refine continuousOn_of_dominated (fun t ht => (hi t ht).1.aestronglyMeasurable)
      (fun t ht => Eventually.of_forall fun u => integrand_bound (h t ht u))
      (integrable_mass hp) (Eventually.of_forall fun u t ht => ?_)
    exact (((cont_Kper m n hχ hk hk' hb (ell_cont m n (hs t ht)) (u := fun _ => u)
      continuousAt_const (ell_pos hn hm (hs t ht))).neg.sub continuousAt_const).rexp).continuousWithinAt
  exact (hc.log (fun t ht => (hi t ht).2.ne')).const_mul _

lemma period_tendsto : Tendsto (fun k : ℕ => 100 * (k + 1)) atTop atTop :=
  tendsto_atTop_mono (fun k => by omega) (tendsto_add_atTop_nat 1)

/-- Continuity and hence existence of a maximum for each sufficiently large finite
vibrational integral, with the precise mass and period of `fB`. -/
theorem finite_continuity (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∀ᶠ k : ℕ in atTop, ∀ β : ℝ, 0 < β →
          ContinuousOn (fun t => fB m n χ κ β k (ell m n t)) (Icc (1 - η) tp) := by
  obtain ⟨κ₀, η₀, c, C, hk₀, hk', he, he', hc, -, h⟩ := torus_coercive hn hm hχ htp
  refine ⟨κ₀, hk₀, fun κ hk hk₁ => ⟨η₀, he, fun η _ hη => ?_⟩⟩
  filter_upwards [period_tendsto.eventually h] with k hM β hb
  refine fB_continuous hn hm hχ hk (hk₁.trans hk') hb k
    (fun t ht => by linarith [ht.1]) fun t ht u => ?_
  exact (mul_nonneg hc.le (gradSq_nonneg u)).trans (hM hk hk₁ hb ⟨by linarith [ht.1], ht.2⟩ u).1

end LJ.Exp.Vibration
