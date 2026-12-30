import LJExp.Euclidean.Trace

/-! # Normalising the trace integral at infinite mass -/

open MeasureTheory Filter Topology Real Set
noncomputable section
namespace LJ.Exp.Euclidean
open LJ Pinned

variable {I J : Type} [Fintype I] [Fintype J] {K : (I → Plane) → ℝ}
  {H : (J → Plane) → ℝ} {t s c : ℝ}

def gauss (t : ℝ) (x : I → Plane) := exp (-(t*squares x))

lemma gauss_integrable (ht : 0 < t) : Integrable (gauss (I := I) t) := by
  refine (Vibration.integrable_mass (ι := I) (show 0 < 2*t by positivity)).congr
    (.of_forall fun x => ?_)
  unfold gauss squares; ring_nf

lemma log_gauss (I : Type) [Fintype I] (ht : 0 < t) :
    log (∫ x : I → Plane, gauss t x) = Fintype.card I*log (π/t) := by
  have h := volume_part (fun x : I → Plane => t*squares x)
  simp only [lift,Function.comp_apply,squares,unpack_sq,part] at h
  change log (∫ x : I → Plane, exp (-(t*(∑ i, ‖x i‖^2)))) = _
  rw [← h]
  simp only [← neg_mul]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ht,log_rpow (by positivity),
    finrank_euclideanSpace_fin,dim,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma gauss_lower (hc : Continuous K) (hk : ∀ x, 0 ≤ K x) (hu : ∀ x, K x ≤ c*squares x)
    (h : 0 ≤ c) (ht : 0 < t) (B : (I → Plane) →L[ℝ] ℝ) :
    (∫ x : I → Plane, gauss (c+t) x) ≤ ∫ x, tilt (massive K t) B x := by
  let g := tilt (massive K t) B
  have hi : Integrable g := tilt_int (massive_cont hc t) ht (massive_ge hk t) _
  have hn : MeasurePreserving (fun x : I → Plane => -x) :=
    volume_preserving_pi fun _ => Measure.measurePreserving_neg (volume : Measure Plane)
  let _ : (volume : Measure (I → Plane)).IsNegInvariant := ⟨hn.map_eq⟩
  have hi' := hn.integrable_comp_of_integrable hi
  have h₁ := integral_mono ((gauss_integrable (I := I) (show 0 < c+t by positivity)).const_mul 2)
    (hi.fun_add hi') (fun x => by
      change 2 * gauss (c+t) x ≤ g x + g (-x)
      have e : squares (-x) = squares x := by simp [squares]
      have h₂ := hu (-x)
      rw [e] at h₂
      have h₃ : 2 ≤ exp (-B x)+exp (B x) := by
        linarith [Real.add_one_le_exp (B x), Real.add_one_le_exp (-B x)]
      refine (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos (-( (c+t)*squares x))).le).trans ?_
      rw [add_mul,← exp_add,← exp_add]
      simp only [g,tilt,massive,map_neg,e]
      exact add_le_add (exp_le_exp.mpr (by linarith [hu x])) (exp_le_exp.mpr (by linarith)))
  rw [integral_const_mul,integral_add hi hi',Function.comp_def,integral_neg_eq_self] at h₁
  change _ ≤ ∫ x, g x
  linarith only [h₁]

theorem value_bounds (hc : Continuous K) (hk : ∀ x, 0 ≤ K x) (hu : ∀ x, K x ≤ c*squares x)
    (h : 0 ≤ c) (ht : 0 < t) :
    Fintype.card I*log (π/(c+t)) ≤ value K t ∧ value K t ≤ Fintype.card I*log (π/t) := by
  have hg (r : ℝ) (hr : 0 < r) : 0 < ∫ x : I → Plane, gauss r x :=
    integral_pos_of_integrable_nonneg_nonzero
      (by have := squares_cont (I := I); unfold gauss; fun_prop)
      (gauss_integrable hr) (fun _ => (exp_pos _).le) (x := 0) (exp_pos _).ne'
  have hr := add_pos_of_nonneg_of_pos h ht
  have h₀ := hg _ hr
  have h₁ := gauss_lower hc hk hu h ht (best K t)
  have h₂ := integral_mono (tilt_int (massive_cont hc t) ht (massive_ge hk t) 0)
    (gauss_integrable ht) (fun x => by
      rw [tilt,zero_apply,add_zero,gauss,exp_le_exp,neg_le_neg_iff]
      exact massive_ge hk t x)
  rw [← log_gauss I hr,← log_gauss I ht]
  exact ⟨log_le_log h₀ h₁,log_le_log (h₀.trans_le h₁) ((best_min hc hk ht 0).trans h₂)⟩

theorem value_large (hc : Continuous K) (hk : ∀ x, 0 ≤ K x) (hu : ∀ x, K x ≤ c*squares x)
    (h : 0 ≤ c) :
    Tendsto (fun t => value K t - Fintype.card I*log (π/t)) atTop (𝓝 0) := by
  have lo : Tendsto (fun t : ℝ => -(Fintype.card I : ℝ)*(c/t)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (c:ℝ))).div_atTop
      (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id) |>.const_mul (-(Fintype.card I : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have h₁ := (value_bounds hc hk hu h ht).1
    have h₂ : log (π/t) - log (π/(c+t)) ≤ c/t := by
      rw [← log_div (by positivity) (by positivity),show π/t/(π/(c+t)) = c/t+1 by field_simp]
      exact (log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact sub_nonpos.mpr (value_bounds hc hk hu h ht).2

/-- The discrepancy of two centred free energies is exactly the
large-mass limit of the integral of the discrepancy of their traces. -/
theorem mass_identity {d : ℝ} (hc : Continuous K) (hk : ∀ x, 0 ≤ K x)
    (hu : ∀ x, K x ≤ c*squares x) (h : 0 ≤ c)
    (h₁ : ∀ x y, 0 ≤ K (x+y)+K (x-y)-2*K x)
    (hc' : Continuous H) (hk' : ∀ x, 0 ≤ H x)
    (hu' : ∀ x, H x ≤ d*squares x) (h' : 0 ≤ d)
    (h₂ : ∀ x y, 0 ≤ H (x+y)+H (x-y)-2*H x)
    (hs : 0 < s) (ρ : ℝ) (hr : ρ * Fintype.card J = Fintype.card I) :
    Tendsto (fun t => ∫ u in s..t, trace K u - ρ*trace H u) atTop
      (𝓝 (value K s - ρ*value H s)) := by
  have hv := ((value_large hc hk hu h).sub ((value_large hc' hk' hu' h').const_mul ρ))
  have ht := hv.const_sub (value K s-ρ*value H s)
  rw [mul_zero,sub_zero,sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop s] with t he
  have ht' := hs.trans_le he
  have a := value_supports hc hk h₁
  have b := value_supports hc' hk' h₂
  rw [intervalIntegral.integral_sub (a.integrable hs ht') ((b.integrable hs ht').const_mul ρ),
    intervalIntegral.integral_const_mul,← a.identity hs he,← b.identity hs he,← hr]
  ring

end LJ.Exp.Euclidean
