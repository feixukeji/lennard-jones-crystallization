import LJExp.Finite.Exact.Reward
import LJExp.Vibration.Main

/-!
# The zero-pressure endpoint of the local reward

Scale all coordinates along with the test spacing. This preserves the
hexagon predicate even at equality in its distance thresholds. Fatou's
lemma applies separately to each integral and to the particle-count sum.
-/

open MeasureTheory Filter Set Topology
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open LowStatement (confs)
open Pinned (ee ee_mono)

variable {N : ℕ} {m n β t tp L τ θ μ κ σ J B α : ℝ} {χ : ℝ → ℝ}

private def term (m n β : ℝ) (Q : Set Plane) (τ θ t μ : ℝ) (N : ℕ) :=
  ee (μ*N) * rewarded β θ Q (N := N)
    (Gen.energy m n) (failures (ell m n t) τ)

private def pulled (m n β τ θ t μ r : ℝ) (x : Fin N → Plane) :=
  (N.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal
    (r^(2*N) * Real.exp (μ*N + (-β*Gen.energy m n (r • x) + θ*β*failures (ell m n t) τ x)))

private lemma pull_meas (hn : 2 < n) (hm : n < m) (β τ θ t μ r : ℝ) :
    Measurable (pulled m n β τ θ t μ r (N := N)) := by
  have h : Measurable (Gen.energy m n (N := N)) := by
    rw [← funext (Low.HF_energy hn hm)]; exact Low.measurable_HF _ _
  have hh : Measurable (failures (ell m n t) τ (N := N)) :=
    measurable_hexCount _ (fun x => Gen.resc (ell m n t) x) (fun _ => by unfold Gen.resc; fun_prop) id
  unfold pulled; fun_prop

variable {Q : Set Plane}

private lemma pull_scale (hn : 2 < n) (hm : n < m) (ht : 0 < t) {v : ℝ} (hv : t ≤ v)
    (hQ : Convex ℝ Q) (hQm : MeasurableSet Q) (β τ θ μ : ℝ) (N : ℕ) :
    (∫⁻ x in confs Q N, pulled m n β τ θ t μ (ell m n v / ell m n t) x)
      ≤ term m n β Q τ θ v μ N := by
  let r := ell m n v / ell m n t
  let D := confs Q N
  let W := fun x : Fin N → Plane => ee (-β*Gen.energy m n x + θ*β*failures (ell m n v) τ x)
  have h₁ := ell_pos hn hm ht
  have h₂ := ell_pos hn hm (ht.trans_le hv)
  have hr : 0 < r := div_pos h₂ h₁
  have hr' : r ≤ 1 := (div_le_one h₁).mpr (Vibration.ell_lower hn hm ht hv)
  have hD : MeasurableSet D := Low.measurableSet_pi hQm
  have hq : ∃ q, ∀ x ∈ Q, r • x + q ∈ Q := by
    by_cases h : Q.Nonempty
    · obtain ⟨z,hz⟩ := h
      exact ⟨(1-r) • z,fun _ hx => hQ hx hz hr.le (sub_nonneg.mpr hr') (by ring)⟩
    exact ⟨0,fun x hx => (h ⟨x,hx⟩).elim⟩
  obtain ⟨q,hq⟩ := hq
  let b : Fin N → Plane := fun _ => q
  have hE : Measurable (Gen.energy m n (N := N)) := by
    rw [← funext (Low.HF_energy hn hm)]; exact Low.measurable_HF _ _
  have hH : Measurable (failures (ell m n v) τ (N := N)) :=
    measurable_hexCount _ (fun x => Gen.resc (ell m n v) x) (fun _ => by unfold Gen.resc; fun_prop) id
  have hW : Measurable W := ((hE.const_mul _).add (hH.const_mul _)).exp.ennreal_ofReal
  let A := (N.factorial:ℝ≥0∞)⁻¹ * (ENNReal.ofReal (r^(2*N)) * ee (μ*N))
  have he (x : Fin N → Plane) (hx : x ∈ D) :
      pulled m n β τ θ t μ r x ≤ A * D.indicator W (r • x + b) := by
    have h : r • x + b ∈ D := fun i => hq _ (hx i)
    have he : Gen.energy m n (r • x + b) = Gen.energy m n (r • x) := by
      simp only [Gen.energy,Pi.add_apply,b,dist_add_right]
    have hh : failures (ell m n v) τ (r • x + b) = failures (ell m n v) τ (r • x) := by
      let y := Gen.resc (ell m n v) (r • x + b)
      let z := Gen.resc (ell m n v) (r • x)
      have e (i j) : y i - y j = z i - z j := by
        simp only [y,z,Gen.resc,Pi.add_apply,b,← smul_sub,add_sub_add_right_eq_sub]
      have h' (i) : Local.Hexagonal τ y i ↔ Local.Hexagonal τ z i :=
        ⟨fun hi => hi.map id Function.bijective_id (fun i j => (e i j).symm),
          fun hi => hi.map id Function.bijective_id e⟩
      exact congrArg Nat.cast (Nat.card_congr (Equiv.refl (Fin N) |>.subtypeEquiv
        (fun i => not_congr (h' i))))
    have hy : Gen.resc (ell m n v) (r • x) = Gen.resc (ell m n t) x := by
      funext i
      rw [Gen.resc,Pi.smul_apply,smul_smul,Gen.resc,show aLJ/ell m n v*r = aLJ/ell m n t by
        unfold r; field_simp]
    rw [indicator_of_mem h]
    unfold W A pulled
    rw [he,hh]
    unfold failures
    rw [hy,Real.exp_add,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
    simp only [ee,mul_assoc,le_refl]
  refine (setLIntegral_mono' hD he).trans ((setLIntegral_le_lintegral _ _).trans_eq ?_)
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast N.factorial_ne_zero))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  rw [lintegral_const_mul' _ _ hA, Low.lint_smul (f := fun x => D.indicator W (x + b)) volume
    ((hW.indicator hD).comp (measurable_id.add_const b)) hr,
    lintegral_add_right_eq_self (D.indicator W) b,
    Low.finrank_conf,Fintype.card_fin,lintegral_indicator hD]
  have h : ENNReal.ofReal (r^(2*N)) * ENNReal.ofReal ((r^(2*N))⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one]
  change A * (_ * ∫⁻ x in D, W x) = ee (μ*N) * ((N.factorial:ℝ≥0∞)⁻¹ * ∫⁻ x in D, W x)
  unfold A
  conv_rhs => lhs; rw [← one_mul (ee _),← h]
  ac_rfl

private lemma term_lsc (hn : 2 < n) (hm : n < m) (ht : 0 < t) {v w : ℕ → ℝ}
    (hv : ∀ i, t ≤ v i) (htv : Tendsto v atTop (𝓝 t)) (hw : Tendsto w atTop (𝓝 μ))
    (hQ : Convex ℝ Q) (hQm : MeasurableSet Q) (β τ θ : ℝ) (N : ℕ) :
    term m n β Q τ θ t μ N ≤ liminf (fun i => term m n β Q τ θ (v i) (w i) N) atTop := by
  let D := confs Q N
  let r := fun i => ell m n (v i)/ell m n t
  let f := fun i => pulled m n β τ θ t (w i) (r i) (N := N)
  have h : term m n β Q τ θ t μ N = ∫⁻ x in D, pulled m n β τ θ t μ 1 x := by
    unfold term rewarded pulled
    simp only [one_smul,one_pow,one_mul,Real.exp_add (μ * _),ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast N.factorial_ne_zero)),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_left_comm]; rfl
  rw [h]
  refine le_trans (lintegral_mono_ae ?_) (le_trans
    (lintegral_liminf_le (u := atTop) (f := f) (fun _ => pull_meas hn hm _ _ _ _ _ _))
    (liminf_le_liminf (Eventually.of_forall fun i => pull_scale hn hm ht (hv i) hQ hQm β τ θ (w i) N)))
  filter_upwards [ae_restrict_of_ae Low.ae_injective] with x hx
  have hr : Tendsto r atTop (𝓝 1) := by
    have h₁ := ((Vibration.ell_cont m n ht).tendsto.comp htv).div_const (ell m n t)
    rwa [div_self (ell_pos hn hm ht).ne'] at h₁
  have hc : ContinuousAt (Gen.energy m n (N := N)) x := by
    unfold ContinuousAt Gen.energy Gen.V
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j hj => ?_
    have he := dist_ne_zero.mpr (hx.ne (Finset.mem_Ioi.mp hj).ne)
    have hd : ContinuousAt (fun y : Fin N → Plane => dist (y i) (y j)) x := by fun_prop
    exact ((continuousAt_const.mul (hd.rpow_const (Or.inl he))).sub
      (continuousAt_const.mul (hd.rpow_const (Or.inl he)))).div_const _
  have hE := hc.tendsto.comp (show Tendsto (fun i => r i • x) atTop (𝓝 x) by
    simpa using hr.smul (tendsto_const_nhds (x := x)))
  refine le_of_eq (Tendsto.liminf_eq ?_).symm
  simp only [f,pulled,one_smul]
  exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal ((hr.pow _).mul
    (Real.continuous_exp.continuousAt.tendsto.comp ((hw.mul_const (N:ℝ)).add
      ((hE.const_mul (-β)).add_const (θ*β*failures (ell m n t) τ x)))))) (.inr
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast N.factorial_ne_zero)))

theorem clipped_lsc (hn : 2 < n) (hm : n < m) (ht : 0 < t) {v w : ℕ → ℝ}
    (hv : ∀ i, t ≤ v i) (htv : Tendsto v atTop (𝓝 t)) (hw : Tendsto w atTop (𝓝 μ))
    (hQ : Convex ℝ Q) (hQm : MeasurableSet Q) (β L τ θ : ℝ) :
    clippedSum (canonical m n β t L) τ θ μ Q ≤
      liminf (fun i => clippedSum (canonical m n β (v i) L) τ θ (w i) Q) atTop := by
  let f := fun i => term m n β Q τ θ (v i) (w i)
  have h := lintegral_liminf_le (μ := Measure.count) (u := atTop) (f := f)
    (fun i => measurable_of_countable _)
  simp only [lintegral_count] at h
  exact (ENNReal.tsum_le_tsum (term_lsc hn hm ht hv htv hw hQ hQm β τ θ)).trans h

end LJ.Exp.Finite.Exact
