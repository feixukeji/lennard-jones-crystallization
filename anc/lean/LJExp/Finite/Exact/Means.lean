import LJExp.Finite.Exact.Product

/-! # Averaging under the original canonical law -/

open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site im Ens)
open LowStatement (confs partition)
open Pinned (ee ee_mono)

variable {N : ℕ} {m n β c u θ ℓ a k : ℝ} {S : Finset Site} {Λ : Set Plane}
  {U H : (Fin N → Plane) → ℝ}

lemma grid_integrable (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hu : 1 ≤ u)
    (he : Ens Λ U c) :
    IntegrableOn (fun x => gridLoss m n u x * Real.exp (-β*U x)) (confs Λ N) := by
  obtain ⟨D,hD,h⟩ := Low.V_ge_dcy hn hm
  have h₁ (v : Plane) : attraction m n v ≤ D := by
    have h₂ := mul_le_of_le_one_right hD (Low.dcy_le_one (by linarith : 0 ≤ n) v)
    exact max_le hD (by linarith [h v])
  have h₂ (x : Fin N → Plane) : gridLoss m n u x ≤ N * (N*D) := by
    refine (gridLoss_le_penalty m n hu x).trans ?_
    have h₃ (i j) : attraction m n (x i-x j) * min 1 (2*‖x i-x j‖/u) ≤ D :=
      (mul_le_of_le_one_right (le_max_left _ _) (min_le_left _ _)).trans (h₁ _)
    have h₄ := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => h₃ i j
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₄
    exact h₄
  have hi := he.integrable_exp hb.le
  refine (hi.const_mul (N*(N*D))).mono' ((gridLoss_measurable _ _ _).aestronglyMeasurable.mul
    hi.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (gridLoss_nonneg _ _ _ _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (h₂ x) (Real.exp_pos _).le

private lemma tangent (he : Ens Λ U c) (hb : 0 < β) {G : (Fin N → Plane) → ℝ}
    (hi : IntegrableOn (fun x => G x * Real.exp (-β*U x)) (confs Λ N))
    (d : ℝ) (hd : (∫ x in confs Λ N, G x * Real.exp (-β*U x)) =
      d * ∫ x in confs Λ N, Real.exp (-β*U x)) :
    ee (Real.log (partition β Λ U) + d) ≤
      (N.factorial:ℝ≥0∞)⁻¹ * ∫⁻ x in confs Λ N, ee (-β*U x + G x) := by
  let W := fun x => Real.exp (-β*U x)
  let f := fun x => Real.exp d * ((1-d)*W x + G x * W x)
  have hW : IntegrableOn W (confs Λ N) := he.integrable_exp hb.le
  have hf : IntegrableOn f (confs Λ N) := ((hW.const_mul _).fun_add hi).const_mul _
  have hp : IntegrableOn (fun x => max (f x) 0) (confs Λ N) := hf.pos_part
  have h₁ : Real.exp (Real.log (partition β Λ U) + d) =
      (N.factorial:ℝ)⁻¹ * ∫ x in confs Λ N, f x := by
    unfold f W
    rw [Real.exp_add,Real.exp_log (he.partition_pos hb.le),integral_const_mul,
      integral_add (hW.const_mul _) hi,integral_const_mul,hd]
    unfold partition; ring
  rw [ee,h₁,ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast]
  refine mul_le_mul_right ((ENNReal.ofReal_le_ofReal
    (integral_mono hf hp (fun _ => le_max_left _ _))).trans ?_) _
  rw [ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun _ => le_max_right _ _)]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal (max_le ?_ (Real.exp_pos _).le)
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (G x-d))
    (Real.exp_pos (-β*U x + d)).le
  rw [← Real.exp_add, show -β*U x+d+(G x-d) = -β*U x+G x by ring,Real.exp_add (-β*U x) d] at h₂
  unfold f W; linarith only [h₂]

/-- The loss is averaged with the unmodified Boltzmann weights. In contrast
to the band bound this controls the canonical expectation itself. -/
theorem mean_product (hn : 2 < n) (hm : n < m) (he : Ens Λ U c)
    (hH : Measurable H) (hh : ∀ x, 0 ≤ H x ∧ H x ≤ N)
    (hb : 0 < β) (ht : 0 ≤ θ) (hl : 0 < ℓ) (hu : 1 ≤ u)
    (τ μ : ℝ) (Y : Set Plane) (V : Plane → ℝ) (hV : ∃ A : ℝ, ∀ x, -A ≤ V x)
    (hscore : ∀ᵐ x ∂volume.restrict (confs Λ N),
      μ*N + (-β*U x + θ*β*H x) ≤ score m n β ℓ τ θ μ Y V (im x)) :
    ee (Real.log (partition β Λ U) + (μ*N + θ*β*canonMean β Λ U H -
      β*(canonMean β Λ U (gridLoss m n u) + θ*N*(16*ℓ/u)))) ≤
        cutProduct Λ u (localWeight m n β ℓ τ θ μ Y V) := by
  let W := fun x => Real.exp (-β*U x)
  let ν := (volume : Measure (Fin N → Plane)).restrict (confs Λ N)
  let G := fun x => μ*N + θ*β*H x - β*(gridLoss m n u x + θ*N*(16*ℓ/u))
  have hW : Integrable W ν := he.integrable_exp hb.le
  have hp : 0 < ∫ x, W x ∂ν := he.integral_pos hb.le
  have hi : Integrable (fun x => H x * W x) ν := by
    refine (hW.const_mul (N:ℝ)).mono' (hH.aestronglyMeasurable.mul hW.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hh x).1 (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (hh x).2 (Real.exp_pos _).le
  have hj := grid_integrable hn hm hb hu he
  have eq : (fun x => G x * W x) = fun x =>
      (μ*N-β*(θ*N*(16*ℓ/u))) * W x + θ*β*(H x * W x) - β*(gridLoss m n u x * W x) := by
    funext x; unfold G; ring
  refine le_trans (tangent he hb (G := G) ?_ _ ?_) (le_trans ?_
    (averaged_cut hn hm he.meas he.fin he.mU hH hb ht hl hu τ μ Y V hV hscore))
  · rw [eq]
    exact ((hW.const_mul _).fun_add (hi.const_mul _)).sub' (hj.const_mul _)
  · change ∫ x, G x * W x ∂ν = _
    rw [eq,integral_sub ((hW.const_mul _).fun_add (hi.const_mul _)) (hj.const_mul _),
      integral_add (hW.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul]
    have alg (z a b r t y v : ℝ) (hz : 0 < z) :
        (r-v*t)*z + y*a - v*b = (r+y*(a/z)-v*(b/z+t))*z := by
      field_simp; ring
    exact alg _ (∫ x, H x * W x ∂ν) (∫ x, gridLoss m n u x * W x ∂ν)
      (μ*N) (θ*N*(16*ℓ/u)) (θ*β) β hp
  · refine mul_le_mul_right (lintegral_mono fun x => le_of_eq ?_) _
    congr 1; unfold G; ring

theorem hard_mean_product (hn : 2 < n) (hm : n < m) (hk : 0 < k) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ β : ℝ, β₀ ≤ β → ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 →
    ∀ Λ : Set Plane, Local.HardBox ρ k N Λ → ∀ u : ℝ, 1 ≤ u →
    ∀ ℓ θ τ μ : ℝ, 0 < ℓ → 0 ≤ θ →
      let U := Gen.energy m n (N := N)
      ee (Real.log (partition β Λ U) + μ*N + θ*β*canonMean β Λ U (failures ℓ τ) -
        (C+16*θ*ℓ)*β*N*bn n u) ≤ cutProduct Λ u (localWeight m n β ℓ τ θ μ ∅ 0) := by
  obtain ⟨C,b,hC,hb,h⟩ := hard_cut hn hm hk
  refine ⟨C,b,hC,hb,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with N h₀ hN β hβ ρ hρ hρ' Λ hΛ u hu ℓ θ τ μ hl ht U
  have hh := Low.hard_ens hn hm hρ hN hΛ 0
  have hβ' := zero_lt_one.trans_le (hb.trans hβ)
  have hH : Measurable (failures ℓ τ (N := N)) :=
    measurable_hexCount _ (fun x => Gen.resc ℓ x) (fun i => by unfold Gen.resc; fun_prop) id
  refine le_trans (ee_mono ?_) (mean_product hn hm hh hH
    (fun _ => ⟨hexCount_nonneg _ _ _,hexCount_le _ _ _⟩) hβ' ht hl hu τ μ ∅ 0
    ⟨0,fun _ => by simp⟩ ?_)
  · unfold U
    rw [show 16*ℓ/u = 16*ℓ*(1/u) by ring]
    linarith only [mul_le_mul_of_nonneg_left (h₀ β hβ ρ hρ hρ' Λ hΛ u hu) hβ'.le,
      mul_le_mul_of_nonneg_left (inv_le_bn n hu) (show 0 ≤ β*θ*N*(16*ℓ) by positivity)]
  · filter_upwards [ae_restrict_of_ae Low.ae_injective] with x hx
    exact (free_score hn hm hl hx).symm.le

theorem frozen_mean_product (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ ℓ : ℝ, a ≤ ℓ → ℓ ≤ Gen.spacing m n → ∀ S : Finset Site, S.Nonempty →
    ∀ Λ : Set Plane, MeasurableSet Λ → Local.FrozenBox ℓ S Λ →
    ∀ u : ℝ, 1 ≤ u → ∀ θ τ μ : ℝ, 0 ≤ θ →
      let U := frozenE m n ℓ S (N := S.card)
      ee (Real.log (partition β Λ U) + μ*S.card + θ*β*canonMean β Λ U (frozenHex ℓ τ S) -
        (C+16*θ*ℓ)*β*S.card*bn n u) ≤
        cutProduct Λ u (localWeight m n β ℓ τ θ μ (frozenSites ℓ S) (frozenPotential m n ℓ S)) := by
  obtain ⟨C,b,hC,hb,h⟩ := frozen_cut hn hm ha
  refine ⟨C,b,hC,hb,?_⟩
  intro β hβ ℓ hℓ hle S hS Λ hΛm hΛ u hu θ τ μ ht U
  have hl := ha.trans_le hℓ
  have hβ' := zero_lt_one.trans_le (hb.trans hβ)
  have he : Ens Λ U (frozenRef m n ℓ S) := by
    rw [show U = Low.HB m n ℓ S by funext x; unfold U; rw [frozenE,← Low.HF_energy hn hm]; rfl]
    exact (frozen_ensemble hn hm hl hle hS hΛm hΛ).1
  have hH : Measurable (frozenHex ℓ τ S (N := S.card)) :=
    measurable_hexCount τ (fun x => Gen.resc ℓ (Local.withFrozen ℓ S x)) (fun i => by
      rcases i with j|j <;> simp only [Gen.resc,Local.withFrozen,Sum.elim_inl,Sum.elim_inr] <;>
        fun_prop) Sum.inl
  refine le_trans (ee_mono ?_) (mean_product hn hm he hH
    (fun _ => ⟨hexCount_nonneg _ _ _,hexCount_le _ _ _⟩) hβ' ht hl hu τ μ _
    _ (potential_lb hn hm hl S) ?_)
  · unfold U
    rw [show 16*ℓ/u = 16*ℓ*(1/u) by ring]
    linarith only [mul_le_mul_of_nonneg_left (h β hβ ℓ hℓ hle S hS Λ hΛm hΛ u hu) hβ'.le,
      mul_le_mul_of_nonneg_left (inv_le_bn n hu) (show 0 ≤ β*θ*S.card*(16*ℓ) by positivity)]
  · filter_upwards [ae_restrict_of_ae Low.ae_injective, frozen_ae hl hΛm hΛ] with x hx hy
    exact (frozen_score hn hm hl hx hy).symm.le

end LJ.Exp.Finite.Exact
