import LJExp.Euclidean.Coordinates
import LJExp.Euclidean.Couple.Stationary
import LJExp.Euclidean.Couple.Variance
import LJExp.Deformation.Profile

/-! # Passing from second differences to Hessians

The direction can be held fixed as the step tends to zero. This lets
the lower form be a gradient energy or a single observation.
-/

open Filter Topology Set
noncomputable section
namespace LJ.Exp.Euclidean
open LJ Couple Deformation

variable {d : ℕ} {K : Vec d → ℝ} {x v : Vec d} {a b : ℝ}

theorem hessian_lower (hk : ContDiff ℝ 2 K)
    (h : ∀ t : ℝ, a*t^2 ≤ K (x+t • v)+K (x-t • v)-2*K x) :
    a ≤ Hess K x v := by
  by_contra! he
  let c := (a+Hess K x v)/2
  have hc : Hess K x v < c := by unfold c; linarith
  have hc' : c < a := by unfold c; linarith
  have hcont : Continuous fun t : ℝ => Hess K (x+t • v) v := by
    have := cont_hess hk
    unfold Hess
    fun_prop
  obtain ⟨r,hr,he'⟩ := Metric.mem_nhds_iff.mp
    ((hcont.continuousAt (x := 0)).eventually (gt_mem_nhds (a := c) (by simpa using hc)))
  let t := r/2
  have ht : 0 < t := half_pos hr
  let X := x+t • v
  let Y := x-t • v
  have e : X-Y = (2*t) • v := by unfold X Y; module
  have h₁ : -c*(2*t)^2/4 ≤ gap (fun z => -K z) X Y := by
    apply gap_lower hk.neg
    intro s hs
    have e' : chord X Y s = x + ((2*s-1)*t) • v := by rw [chord,e]; unfold Y; module
    have hu : (2*s-1)*t ∈ Metric.ball (0:ℝ) r := by
      rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_lt]
      unfold t; constructor <;> nlinarith [hs.1,hs.2]
    have h₂ : Hess K (x+((2*s-1)*t) • v) v ≤ c := (he' hu).le
    have fd : fderiv ℝ (fun z => -K z) = fun z => -fderiv ℝ K z := by ext; simp
    simp only [Hess,fd,e',e,fderiv_fun_neg,neg_apply,map_smul,smul_apply,smul_eq_mul]
    unfold Hess at h₂
    linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (2*t))]
  rw [gap,show (2:ℝ)⁻¹ • (X+Y) = x by unfold X Y; module] at h₁
  unfold X Y at h₁
  linarith only [h₁,h t,mul_lt_mul_of_pos_right hc' (sq_pos_of_pos ht)]

theorem hessian_upper (hk : ContDiff ℝ 2 K)
    (h : ∀ t : ℝ, K (x+t • v)+K (x-t • v)-2*K x ≤ b*t^2) :
    Hess K x v ≤ b := by
  have d := hessian_lower (x := x) (v := v) (a := -b) hk.neg
    (fun t => by linarith only [h t])
  have fd : fderiv ℝ (fun z => -K z) = fun z => -fderiv ℝ K z := by ext; simp
  simpa [Hess,fd] using d

lemma smooth_of_gap (hk : ContDiff ℝ 2 K) (ha : 0 < a)
    (h : ∀ x v, a*‖v‖^2 ≤ K (x+v)+K (x-v)-2*K x ∧
      K (x+v)+K (x-v)-2*K x ≤ b*‖v‖^2) : SmoothEnergy K := by
  refine ⟨hk,a,b,ha,fun x v => ⟨hessian_lower hk (fun t => ?_),hessian_upper hk (fun t => ?_)⟩⟩
  · refine le_trans (le_of_eq ?_) (h x (t • v)).1
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]; ring
  · refine (h x (t • v)).2.trans_eq ?_
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]; ring

lemma smooth_tilt (hk : SmoothEnergy K) (L : Vec d →L[ℝ] ℝ) :
    SmoothEnergy (fun x => K x+L x) := by
  obtain ⟨sm,a,b,ha,hb⟩ := hk
  have e : fderiv ℝ (fun x => K x + L x) = fun x => fderiv ℝ K x+L := by
    funext x
    rw [fderiv_fun_add (sm.differentiable (by norm_num) _) L.differentiableAt,L.fderiv]
  refine ⟨sm.add L.contDiff,a,b,ha,fun x v => ?_⟩
  rw [e,fderiv_add_const]
  exact hb x v

variable {I : Type} [Fintype I] {F : (I → Plane) → ℝ}

theorem lift_smooth (hf : ContDiff ℝ 2 F) (ha : 0 < a)
    (h : ∀ x v, a*(∑ i, ‖v i‖^2) ≤ F (x+v)+F (x-v)-2*F x ∧
      F (x+v)+F (x-v)-2*F x ≤ b*(∑ i, ‖v i‖^2)) :
    SmoothEnergy (lift F) := by
  refine smooth_of_gap (b := b) (hf.comp (pack I).symm.contDiff) ha (fun x v => ?_)
  simpa only [lift,Function.comp_apply,map_add,map_sub,unpack_sq] using h ((pack I).symm x) ((pack I).symm v)

variable {m n κ β ℓ : ℝ} {χ : ℝ → ℝ}

set_option maxHeartbeats 800000 in
theorem smooth_bond (m n : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ)
    (hk' : κ ≤ 1/8) (hb : 0 < β) {z : Plane} (hz : z ≠ 0) :
    ContDiff ℝ 2 (Wz m n χ κ β z) := by
  have hs := Real.sqrt_pos.mpr hb
  have e : Wz m n χ κ β z = fun x =>
      β * ((n * profile χ κ m z ((√β)⁻¹ • x) - m * profile χ κ n z ((√β)⁻¹ • x)) / (m-n)) := by
    funext x
    simpa only [one_smul,mul_one,Real.one_rpow,smul_inv_smul₀ hs.ne'] using
      bond_scale m n χ hk hb one_pos hz ((√β)⁻¹ • x)
  have h (p : ℝ) : ContDiff ℝ 2 (profile χ κ p z) :=
    contDiff_iff_contDiffAt.mpr fun x => ((smooth_profile hχ hk hk' p hz x).comp
      (f := fun y => (z,y)) x (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num)
  rw [e]
  have sm : ContDiff ℝ 2 (fun x : Plane => (√β)⁻¹ • x) := by fun_prop
  exact contDiff_const.mul (((contDiff_const.mul ((h m).comp sm)).sub
    (contDiff_const.mul ((h n).comp sm))).div_const _)

theorem smooth_vibration {N : ℕ} (m n : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ)
    (hk' : κ ≤ 1/8) (hb : 0 < β) {Y : Fin N → Plane} (hy : Function.Injective Y)
    (T : (I → Plane) →L[ℝ] (Fin N → Plane)) :
    ContDiff ℝ 2 (fun x => Comparison.vibrationEnergy m n χ κ β Y (T x)) := by
  unfold Comparison.vibrationEnergy
  exact ContDiff.sum fun i _ => ContDiff.sum fun j hj =>
    (smooth_bond m n hχ hk hk' hb (sub_ne_zero.mpr (hy.ne (Finset.mem_Ioi.mp hj).ne))).comp
      (show ContDiff ℝ 2 (fun x => T x i-T x j) by fun_prop)

end LJ.Exp.Euclidean
