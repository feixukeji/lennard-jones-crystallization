import LJExp.Atlas.Variation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Force and mixed Hessian estimates from second differences -/

open Set Filter Topology
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Vibration

variable {B C : ℝ} {f : Plane → ℝ}

lemma mixed (sm : ContDiff ℝ 2 f) (hb : 0 ≤ B)
    (hd : ∀ x y, |f (x+y)+f (x-y)-2*f x| ≤ B*‖y‖^2) (x : Plane) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 2*B := by
  let H := fderiv ℝ (fderiv ℝ f) x
  have diag (y : Plane) : |H y y| ≤ B * ‖y‖^2 := by
    rw [abs_le]
    constructor
    · apply Euclidean.hessian_lower sm
      intro t
      have h := (abs_le.mp (hd x (t • y))).1
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h
      linarith only [h]
    apply Euclidean.hessian_upper sm
    intro t
    have h := (abs_le.mp (hd x (t • y))).2
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h
    linarith only [h]
  have unit (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : |H u v| ≤ 2*B := by
    have he : H v u = H u v := sm.contDiffAt.isSymmSndFDerivAt (by simp) v u
    have eq : H (u+v) (u+v)-H (u-v) (u-v) = 4*H u v := by
      simp only [map_add,map_sub,add_apply,sub_apply,he]; ring
    have hm : ‖u+v‖ ≤ 2 := (norm_add_le _ _).trans (by rw [hu,hv]; norm_num)
    have hn : ‖u-v‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hu,hv]; norm_num)
    have a := (abs_sub _ _).trans (add_le_add (diag (u+v)) (diag (u-v)))
    rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at a
    linarith only [a,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm 2) hb,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hb]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖H u v‖ ≤ _
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have h := unit (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) (norm_smul_inv_norm hu) (norm_smul_inv_norm hv)
  have h₁ := norm_pos_iff.mpr hu
  have h₂ := norm_pos_iff.mpr hv
  rw [map_smul H,smul_apply,map_smul,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,
    abs_of_pos (inv_pos.mpr h₁),abs_of_pos (inv_pos.mpr h₂),inv_mul_le_iff₀ h₁,
    inv_mul_le_iff₀ h₂] at h
  rw [Real.norm_eq_abs]
  exact h.trans_eq (by ring)

lemma deriv_zero (sm : DifferentiableAt ℝ f 0) (h : ∀ y, |f y| ≤ C*‖y‖^2) :
    fderiv ℝ f 0 = 0 := by
  have h₀ : f 0 = 0 := abs_nonpos_iff.mp (by simpa using h 0)
  ext v
  have he : HasDerivAt (fun t : ℝ => f (t • v)) 0 0 := by
    refine quadratic_deriv (c := C*‖v‖^2) (Eventually.of_forall fun t => ?_)
    rw [zero_smul,h₀,sub_zero,mul_zero,sub_zero]
    exact (h _).trans_eq (by rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]; ring)
  have ht : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  exact (HasFDerivAt.comp_hasDerivAt (l := f) (0:ℝ) (by simpa using sm.hasFDerivAt) ht).unique he

lemma force_change {x : Plane} (sm : DifferentiableAt ℝ f x) (h : Control f B) (v : Plane) :
    |fderiv ℝ f x v| ≤ B * ‖x‖ * ‖v‖ := by
  have e : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have d := HasFDerivAt.comp_hasDerivAt (l := f) (0:ℝ) (by simpa using sm.hasFDerivAt) e
  have ht : Tendsto (fun t : ℝ => B*(‖x‖+‖t • v‖)*‖v‖) (𝓝[≠] 0) (𝓝 (B*‖x‖*‖v‖)) := by
    have hc : Continuous (fun t : ℝ => B*(‖x‖+‖t • v‖)*‖v‖) := by fun_prop
    simpa only [ContinuousWithinAt,zero_smul,norm_zero,add_zero] using
      hc.continuousWithinAt (x := 0) (s := {(0:ℝ)}ᶜ)
  refine le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp d).abs ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hp := abs_pos.mpr (show t ≠ 0 from ht')
  simp only [Function.comp_apply,zero_add,zero_smul,add_zero,smul_eq_mul,abs_mul,abs_inv]
  rw [inv_mul_le_iff₀ hp,abs_sub_comm]
  refine (h.2.2 x (x+t • v)).trans_eq ?_
  rw [sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs]; ring

lemma force_lip (sm : ContDiff ℝ 2 f) (_hb : 0 ≤ B)
    (h : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B) (x y : Plane) :
    ‖fderiv ℝ f y-fderiv ℝ f x‖ ≤ B*‖y-x‖ :=
  (convex_univ : Convex ℝ (Set.univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (sm.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero z)
    (fun z _ => h z) (mem_univ x) (mem_univ y)

lemma force_taylor (sm : ContDiff ℝ 2 f) (hb : 0 ≤ B)
    (h : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B) (x y : Plane) :
    |f y-f x-fderiv ℝ f x (y-x)| ≤ B*‖y-x‖^2 := by
  have h' (z : Plane) (hz : z ∈ Metric.closedBall x ‖y-x‖) :=
    (force_lip sm hb h x z).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) hb)
  simpa only [Real.norm_eq_abs,pow_two,← mul_assoc] using
    (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => sm.differentiable (by norm_num) z) h' (Metric.mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_iff_norm.mpr (le_refl ‖y-x‖))

def Forces (F : Plane → Plane → ℝ) (n ℓ B : ℝ) :=
  ∀ v : NZ,
    let f := F (triPoint ℓ v.1)
    ContDiff ℝ 2 f ∧ fderiv ℝ f 0 = 0 ∧
    ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B * Vibration.wt n v

variable {m n κ β ℓ : ℝ} {χ : ℝ → ℝ}

theorem forces {a : ℝ} (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (ha : 0 < a) :
    ∃ k B : ℝ, 0 < k ∧ k ≤ 1/8 ∧ 0 < B ∧ ∀ {κ β ℓ : ℝ}, 0 < κ → κ ≤ k →
    0 < β → a ≤ ℓ → Forces (Wz m n χ κ β) n ℓ B := by
  obtain ⟨k,D,hk,hD,hd⟩ := Pinned.uniform_second hn hm hχ ha
  obtain ⟨C,_,hc⟩ := bond_upper hn hm hχ ha
  refine ⟨min k (1/8),2*D,by positivity,min_le_right _ _,by positivity,?_⟩
  intro κ β ℓ hκ hκ' hb hl v f
  have he := hκ'.trans (min_le_right _ _)
  have hl' := ha.trans_le hl
  have hw := wt_pos n v
  have sm : ContDiff ℝ 2 f := Euclidean.smooth_bond m n hχ hκ he hb
    (norm_pos_iff.mp (by rw [norm_scaled hl']; exact mul_pos hl' (rad_pos _)))
  refine ⟨sm,deriv_zero (sm.differentiable (by norm_num) _) (hc hκ he hb hl v),fun x => ?_⟩
  rw [mul_assoc]
  exact mixed sm (by positivity) (hd hκ (hκ'.trans (min_le_left _ _)) hb hl v) x

lemma Forces.growth {F : Plane → Plane → ℝ} (h : Forces F n ℓ B) (hb : 0 ≤ B)
    (v : NZ) (x : Plane) : ‖fderiv ℝ (F (triPoint ℓ v.1)) x‖ ≤ B*Vibration.wt n v*‖x‖ := by
  obtain ⟨sm,h₀,h₁⟩ := h v
  simpa only [h₀,sub_zero] using force_lip sm (mul_nonneg hb (wt_pos _ _).le) h₁ 0 x

end LJ.Exp.Atlas
