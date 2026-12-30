import LJExp.Atlas.Pressure.Coupling

/-! # Iterating the uncentered estimate at high mass -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation
open LJ.Low (Site)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → Site → Plane}
  {A d : ℕ} {B C P t σ δ : ℝ}

lemma mean_scale {f : Ω → ℝ} (h : Mean μ (fun x => t*f x) C) (ht : 0 < t) :
    Mean μ f (C/t) := by
  have h' := h.mul (inv_pos.mpr ht).le
  simpa only [inv_mul_cancel_left₀ ht.ne',inv_mul_eq_div] using h'

lemma G_sq (A : ℕ) (Z : Site → Plane) :
    G (Gap.box A) Z ≤ 8*sq (Gap.box (A+1)) Z := by
  let S := Gap.box (A+1)
  have h (v : Site) (hv : v ∈ Gap.box 1) :
      ∑ i ∈ Gap.box A, ‖Z (i+v)-Z i‖^2 ≤ 4 * sq S Z := by
    have hu : ∑ i ∈ Gap.box A, ‖Z (i+v)‖^2 ≤ sq S Z := by
      refine sum_le_sum_of_injOn _ (add_left_injective v).injOn ?_
        (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
      rintro _ hi
      obtain ⟨i,hj,rfl⟩ := mem_image.mp hi
      exact add_box hj hv
    refine (sum_le_sum fun i _ => norm_sq_sub_le (Z (i+v)) (Z i)).trans ?_
    rw [← mul_sum,sum_add_distrib]
    have he : ∑ i ∈ Gap.box A, ‖Z i‖^2 ≤ sq S Z := sq_mono (mono_box (Nat.le_succ A)) Z
    linarith only [hu,he]
  unfold G gRow
  rw [sum_add_distrib]
  exact (add_le_add (h _ (Gap.box_unit le_rfl 0)) (h _ (Gap.box_unit le_rfl 1))).trans_eq
    (by unfold S; ring)

lemma initial_mass (hd : 1 ≤ d)
    (hm : ∀ i, Measurable (fun x => W x i))
    (hg : Mean μ (fun x => G (Gap.box (16*d)) (W x)) P)
    (ha : Mean μ (fun x => ‖av (Gap.box (16*d)) (W x)‖^2) C)
    (hp : 0 < P) (hc : 0 < C) :
    Mean μ (fun x => sq (Gap.box (16*d)) (W x)) (10000*(P+C)*(d:ℝ)^2) := by
  let S := Gap.box (16*d)
  have h (x : Ω) : sq S (W x) ≤
      8*(S.card:ℝ)*G S (W x) + 2*S.card*‖av S (W x)‖^2 := by
    have hs : ∑ i ∈ S, ‖W x i-av S (W x)‖^2 ≤ 4*(S.card:ℝ)*G S (W x) := by
      unfold S
      rw [box_card,Nat.cast_pow,box_tile]
      exact tile_variance _ _ (by omega)
    have h₁ (i) : ‖W x i‖^2 ≤ 2*(‖W x i-av S (W x)‖^2+‖av S (W x)‖^2) := by
      simpa using norm_sq_sum_le (W x i-av S (W x)) (av S (W x))
    refine (sum_le_sum fun i _ => h₁ i).trans ?_
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
    linarith only [hs]
  have hS : (S.card:ℝ) ≤ 1100*(d:ℝ)^2 := by
    unfold S; rw [box_card]; push_cast
    have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    nlinarith
  refine (mean_le ((hg.mul (by positivity : 0 ≤ 8*(S.card:ℝ))).add
    (ha.mul (by positivity : 0 ≤ 2*(S.card:ℝ)))) (sq_meas hm _).aestronglyMeasurable
    (fun x => sq_nn _ _) h).mono ?_
  linarith only [mul_le_mul_of_nonneg_right hS hp.le,mul_le_mul_of_nonneg_right hS hc.le,
    mul_nonneg hp.le (sq_nonneg (d:ℝ)),mul_nonneg hc.le (sq_nonneg (d:ℝ))]

def stage (A : ℕ) (t : ℝ) (Z : Site → Plane) := G (Gap.box A) Z + t*sq (Gap.box A) Z

lemma stage_meas (hm : ∀ i, Measurable (fun x => W x i)) (A : ℕ) (t : ℝ) :
    Measurable (fun x => stage A t (W x)) :=
  (G_meas hm _).add (measurable_const.mul (sq_meas hm _))

lemma stage_nn (ht : 0 < t) (A : ℕ) (Z : Site → Plane) : 0 ≤ stage A t Z :=
  add_nonneg (G_nn _ _) (mul_nonneg ht.le (sq_nn _ _))

lemma stage_mass (ht : 0 < t) (hm : ∀ i, Measurable (fun x => W x i))
    (h : Mean μ (fun x => stage A t (W x)) B) :
    Mean μ (fun x => sq (Gap.box A) (W x)) (B/t) :=
  mean_scale (mean_le h (measurable_const.mul (sq_meas hm _)).aestronglyMeasurable
    (fun _ => mul_nonneg ht.le (sq_nn _ _)) (fun _ => le_add_of_nonneg_left (G_nn _ _))) ht

private lemma chain_bound {Q z R : ℝ} (hq : 1 ≤ Q) (hz : 1 ≤ z) (hr : 0 < R) (hb : 0 < B) :
    1024*B/(Q*z) + B/Q*(1024*B/(Q*z) + B/Q*(1024*B/(Q*z) + B*R)) ≤
      (1024*B*(1+B+B^2)+B^3*R)*(1/Q^2 + 1/(Q*z)) := by
  have hq' : 0 < Q := by linarith
  have hz' : 0 < z := by linarith
  field_simp
  have hq₂ := pow_le_pow_right₀ hq (by decide : 1 ≤ 2)
  rw [pow_one] at hq₂
  have hq₃ : 1 ≤ Q^2 := hq.trans hq₂
  nlinarith only [mul_le_mul_of_nonneg_left hq₂ hb.le,mul_le_mul_of_nonneg_left hq₃ (sq_nonneg B),
    show 0 ≤ B^2*R*Q^2 by positivity,show 0 ≤ Q*z by positivity,
    show 0 ≤ B*Q*z by positivity,show 0 ≤ B^2*Q*z by positivity]

def highCost (B R : ℝ) := 1024*B*(1+B+B^2)+B^3*R

lemma highCost_pos (hb : 0 < B) (hr : 0 < C) : 0 < highCost B C := by
  unfold highCost; positivity

theorem high_stage (hd : 1 ≤ d) (ht : 0 < t) (hx : 1 ≤ t*(d:ℝ)^2)
    (hs : 0 < σ) (hb : 0 < B) (hc : 0 < C)
    (hm : ∀ i, Measurable (fun x => W x i))
    (hf : Mean μ (fun x => sq (Gap.box (16*d)) (W x)) (C*(d:ℝ)^2))
    (hi : ∀ A : ℕ, A+1+2*d ≤ 32*d →
      ∃ Y, Mean μ Y (B*((32*d:ℕ):ℝ)^2/(t*((d:ℝ)^2*(d:ℝ)^σ)^2)) ∧
        ∀ x, stage A t (W x) ≤ Y x + B/(d:ℝ)^2 * sq (Gap.box (A+1+2*d)) (W x)) :
    let Q := t*(d:ℝ)^2
    Mean μ (fun x => stage (4*d) t (W x)) (highCost B C * (1/Q^2 + 1/(Q*((d:ℝ)^σ)^2))) := by
  intro Q
  let z := ((d:ℝ)^σ)^2
  let P := 1024*B/(Q*z)
  have h (A : ℕ) (ha : A+4*d ≤ 32*d) {R : ℝ}
      (hR : Mean μ (fun x => sq (Gap.box (A+4*d)) (W x)) R) :
      Mean μ (fun x => stage A t (W x)) (P + B/(d:ℝ)^2*R) := by
    obtain ⟨Y,hY,h⟩ := hi A (by omega)
    refine (mean_le (hY.add (hR.mul (by positivity : 0 ≤ B/(d:ℝ)^2)))
      (stage_meas hm _ _).aestronglyMeasurable (fun x => stage_nn ht _ _) (fun x =>
        (h x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (sq_mono (mono_box (by omega)) _) (by positivity))))).mono ?_
    unfold P Q z
    push_cast
    exact le_of_eq (by field_simp; ring)
  have h₁ := h (12*d) (by omega) (by rw [show 12*d+4*d = 16*d by omega]; exact hf :
    Mean μ (fun x => sq (Gap.box (12*d+4*d)) (W x)) (C*(d:ℝ)^2))
  have h₂ := stage_mass ht hm h₁
  rw [show 12*d = 8*d+4*d by omega] at h₂
  have h₃ := stage_mass ht hm (h (8*d) (by omega) h₂)
  rw [show 8*d = 4*d+4*d by omega] at h₃
  refine (h (4*d) (by omega) h₃).mono ?_
  have hz : 1 ≤ z := one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast hd) hs.le)
  refine le_trans (le_of_eq ?_) (chain_bound hx hz hc hb)
  unfold P Q z
  field_simp

end LJ.Exp.Atlas.Pressure
