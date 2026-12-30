import LJExp.Atlas.Pressure.High

/-! # A summable gain over inverse mass for the gradient -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation
open LJ.Low (Site)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → Site → Plane}
  {d : ℕ} {t C σ δ : ℝ}

lemma small_pow {Q : ℝ} (hQ : 1 ≤ Q) (hδ : 4*δ ≤ 1) :
    (Q^δ)^4 ≤ Q := by
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hQ)]
  push_cast
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hQ (by linarith : δ*4 ≤ 1)

private lemma compensate (hd : 1 ≤ d) (ht : 0 < t) (hδ : 0 < δ)
    (h₁ : 4*δ ≤ 1) (h₂ : 4*δ ≤ σ) :
    ((t*(d:ℝ)^2)^δ)^4 ≤ (1+t)*((d:ℝ)^σ)^2 := by
  have ha : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  rw [Real.mul_rpow ht.le (sq_nonneg _),mul_pow,← Real.rpow_two (d:ℝ),← Real.rpow_mul (by positivity),
    show (((d:ℝ)^(2*δ))^4) = ((d:ℝ)^(δ*4))^2 by
      rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast (by positivity)]
      push_cast; ring_nf]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow_of_exponent_le ha (by linarith)) 2) (by positivity) (by positivity)
  exact (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow ht.le
    (le_add_of_nonneg_left zero_le_one) hδ.le) 4).trans (small_pow (by linarith) h₁)

lemma av_meas (hm : ∀ i, Measurable (fun x => W x i)) (s : Finset Site) :
    Measurable (fun x => av s (W x)) := by unfold av; fun_prop

lemma high_decay (hd : 1 ≤ d) (ht : 0 < t) (hQ : 1 ≤ t*(d:ℝ)^2)
    (hδ : 0 < δ) (h₁ : 4*δ ≤ 1) (h₂ : 4*δ ≤ σ) (hc : 0 < C)
    (hm : ∀ i, Measurable (fun x => W x i))
    (hs : Mean μ (fun x => stage (4*d) t (W x))
      (C * (1/(t*(d:ℝ)^2)^2 + 1/(t*(d:ℝ)^2*((d:ℝ)^σ)^2)))) :
    let Q := t*(d:ℝ)^2
    Mean μ (fun x => G (tile 0 d) (W x)) (18*C/(Q*(Q^δ)^4)) ∧
    Mean μ (fun x => ‖av (tile 0 d) (W x)‖^2) (2*C/Q^2) := by
  intro Q
  let z := ((d:ℝ)^σ)^2
  have hz : 1 ≤ z := one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast hd) (by linarith))
  have hz' := one_pos.trans_le hz
  have hq : 0 < Q := one_pos.trans_le hQ
  have hi : tile 0 d ⊆ Gap.box d := by
    simpa using tile_box (d := d) (o := 0) (U := 0) (by simp [Gap.mem_box])
  have hi' := hi.trans (mono_box (by omega : d ≤ 4*d))
  have e : 1/Q^2 + 1/(Q*z) ≤ 2/Q := by
    have hl := one_div_le_one_div_of_le hq (show Q ≤ Q^2 by nlinarith [show 1 ≤ Q from hQ])
    have hr := one_div_le_one_div_of_le hq (le_mul_of_one_le_right hq.le hz)
    exact (add_le_add hl hr).trans_eq (by ring)
  constructor
  · have h (x : Ω) : (1+t)*G (tile 0 d) (W x) ≤ 9*stage (4*d) t (W x) := by
      have h₁' := G_mono hi' (W x)
      have h₂' := (G_mono hi (W x)).trans ((G_sq d (W x)).trans
        (mul_le_mul_of_nonneg_left (sq_mono (mono_box (by omega : d+1 ≤ 4*d)) _) (by norm_num)))
      unfold stage
      linarith only [h₁',mul_le_mul_of_nonneg_left h₂' ht.le,G_nn (Gap.box (4*d)) (W x),
        mul_nonneg ht.le (sq_nn (Gap.box (4*d)) (W x))]
    have ht' : 0 < 1+t := by positivity
    refine (mean_scale (mean_le (hs.mul (by norm_num : (0:ℝ) ≤ 9))
      (measurable_const.mul (G_meas hm _)).aestronglyMeasurable
      (fun _ => mul_nonneg ht'.le (G_nn _ _)) h) ht').mono ?_
    have ha : (Q^δ)^4 ≤ (1+t)*Q := (small_pow hQ h₁).trans
      (le_mul_of_one_le_left hq.le (by linarith))
    have hb : (Q^δ)^4 ≤ (1+t)*z := compensate hd ht hδ h₁ h₂
    change 9*(C*(1/Q^2 + 1/(Q*z)))/(1+t) ≤ _
    have h₃ : 1/Q^2 + 1/(Q*z) ≤ 2*(1+t)/(Q*(Q^δ)^4) := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_right ha hz'.le,mul_le_mul_of_nonneg_right hb hq.le]
    field_simp at h₃ ⊢
    linarith only [h₃]
  have h (x : Ω) : Q*‖av (tile 0 d) (W x)‖^2 ≤ stage (4*d) t (W x) := by
    have hv := av_bound (s := tile 0 d) (card_pos.mp (by rw [tile_card]; positivity)) (W x) 0
    simp only [tile_card,Nat.cast_pow,sub_zero] at hv
    unfold Q stage
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hv.trans (sq_mono hi' _)) ht.le).trans
      (le_add_of_nonneg_left (G_nn _ _))
  refine (mean_scale (mean_le hs (measurable_const.mul ((av_meas hm _).norm.pow_const 2)).aestronglyMeasurable
    (fun _ => mul_nonneg hq.le (sq_nonneg _)) h) hq).mono ?_
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e hc.le) hq.le).trans_eq (by ring)

end LJ.Exp.Atlas.Pressure
