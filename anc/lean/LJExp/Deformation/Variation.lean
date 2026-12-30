import LJExp.Deformation.Hessian

/-! # Finite differences of a normalized bond

The first variation in the base vector is signed. To estimate its error,
take a secant in that vector and estimate the displacement Hessian of the
secant error before passing to the limit. This avoids interchanging two
mixed derivatives.
-/

open Filter Topology Set
noncomputable section
namespace LJ.Exp.Deformation
open LJ

def Control (f : Plane → ℝ) (B : ℝ) : Prop :=
  (∀ x, |f x| ≤ B*‖x‖^2) ∧
  (∀ x y, |f (x+y) + f (x-y) - 2 * f x| ≤ 2*B*‖y‖^2) ∧
  (∀ x y, |f x - f y| ≤ B * (‖x‖+‖x-y‖)*‖x-y‖)

variable {f g : Plane → ℝ} {B D : ℝ}

lemma control_of_hessian (sm : ContDiff ℝ 2 f) (h0 : f 0 = 0) (hd : fderiv ℝ f 0 = 0)
    (hb : 0 ≤ B) (h : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B) : Control f B := by
  have d := sm.differentiable (by norm_num)
  have d' := (sm.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have lip (x y : Plane) : ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B*‖y-x‖ :=
    (convex_univ : Convex ℝ (Set.univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => d' z) (fun z _ => h z) (mem_univ x) (mem_univ y)
  have l (x : Plane) : ‖fderiv ℝ f x‖ ≤ B*‖x‖ := by simpa only [hd,sub_zero] using lip 0 x
  have est (x y : Plane) : |f y - f x - fderiv ℝ f x (y-x)| ≤ B*‖y-x‖^2 := by
    have h' (z : Plane) (hz : z ∈ Metric.closedBall x ‖y-x‖) :=
      (lip x z).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) hb)
    simpa only [Real.norm_eq_abs,pow_two,← mul_assoc] using
      (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
        (fun z _ => d z) h' (Metric.mem_closedBall_self (norm_nonneg _))
        (mem_closedBall_iff_norm.mpr (le_refl ‖y-x‖))
  refine ⟨fun x => ?_,fun x y => ?_,fun x y => ?_⟩
  · simpa [h0,hd] using est 0 x
  · have a := est x (x+y)
    have b := est x (x-y)
    simp only [add_sub_cancel_left,sub_sub_cancel_left,map_neg,norm_neg,abs_le] at a b
    rw [abs_le]
    constructor <;> linarith only [a.1,a.2,b.1,b.2]
  · rw [abs_sub_comm, norm_sub_rev]
    have h1 := ((fderiv ℝ f x).le_of_opNorm_le (l x) (y-x))
    rw [Real.norm_eq_abs] at h1
    have h2 := abs_add_le (f y - f x - fderiv ℝ f x (y-x)) (fderiv ℝ f x (y-x))
    rw [sub_add_cancel] at h2
    exact h2.trans ((add_le_add (est x y) h1).trans_eq (by ring))

lemma Control.smul (h : Control f B) (r : ℝ) : Control (r • f) (|r| * B) := by
  refine ⟨fun x => ?_,fun x y => ?_,fun x y => ?_⟩
  · simpa only [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc] using
      mul_le_mul_of_nonneg_left (h.1 x) (abs_nonneg r)
  · simp only [Pi.smul_apply,smul_eq_mul]
    rw [← mul_add,mul_left_comm 2 r,← mul_sub,abs_mul]
    exact (mul_le_mul_of_nonneg_left (h.2.1 x y) (abs_nonneg r)).trans_eq (by ring)
  · simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul]
    exact (mul_le_mul_of_nonneg_left (h.2.2 x y) (abs_nonneg r)).trans_eq (by ring)

lemma Control.sub (h : Control f B) (k : Control g D) : Control (f - g) (B+D) := by
  refine ⟨fun x => ?_,fun x y => ?_,fun x y => ?_⟩
  · exact (abs_sub _ _).trans ((add_le_add (h.1 x) (k.1 x)).trans_eq (by ring))
  · simp only [Pi.sub_apply]
    rw [show f (x+y) - g (x+y) + (f (x-y)-g (x-y)) - 2*(f x-g x) =
      (f (x+y)+f (x-y)-2*f x) - (g (x+y)+g (x-y)-2*g x) by ring]
    exact (abs_sub _ _).trans ((add_le_add (h.2.1 x y) (k.2.1 x y)).trans_eq (by ring))
  · simp only [Pi.sub_apply]
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (h.2.2 x y) (k.2.2 x y)).trans_eq (by ring))

lemma Control.scale (h : Control f B) (r : ℝ) : Control (fun x => f (r • x)) (B * r^2) := by
  refine ⟨fun x => ?_,fun x y => ?_,fun x y => ?_⟩
  · simpa only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_assoc] using h.1 (r • x)
  · dsimp only
    rw [smul_add,smul_sub]
    exact (h.2.1 _ _).trans_eq (by rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]; ring)
  · refine (h.2.2 _ _).trans_eq ?_
    rw [← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,← mul_add,
      show B*(|r| * (‖x‖+‖x-y‖))*(|r| * ‖x-y‖) = B*|r|^2*(‖x‖+‖x-y‖)*‖x-y‖ by ring,sq_abs]

lemma Control.mono (h : Control f B) (hb : B ≤ D) : Control f D :=
  ⟨fun x => (h.1 x).trans (by gcongr),fun x y => (h.2.1 x y).trans (by gcongr),
    fun x y => (h.2.2 x y).trans (by gcongr)⟩

private lemma H_sub (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Plane) :
    fderiv ℝ (fderiv ℝ (f-g)) x = fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
  have he : fderiv ℝ (f-g) = fderiv ℝ f - fderiv ℝ g :=
    funext fun y => fderiv_sub (hf.differentiable (by norm_num) y)
      (hg.differentiable (by norm_num) y)
  rw [he,fderiv_sub ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x)
    ((hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x)]

variable {χ : ℝ → ℝ} {κ p C : ℝ} {a z : Plane}

def shift (F : Plane → Plane → ℝ) (z a : Plane) := F (z+a) - F z

lemma add_ne (hz : ‖z‖ = 1) (ha : ‖a‖ ≤ 1/2) : z+a ≠ 0 :=
  annulus_ne (annulus_ball hz (by simpa [Metric.mem_closedBall] using ha))

private lemma cancel_linear {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (u v w : G) {t : ℝ} (ht : 0 < t) {A : ℝ}
    (h : ‖u-w‖ ≤ A) (h' : ‖v-t • w‖ ≤ t*A) : ‖u - t⁻¹ • v‖ ≤ 2*A := by
  have eq : u - t⁻¹ • v = u-w-t⁻¹ • (v-t • w) := by
    rw [smul_sub,inv_smul_smul₀ ht.ne']; abel
  rw [eq,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add h ?_)
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ t⁻¹), inv_mul_le_iff₀ ht]
  exact h'

set_option maxHeartbeats 600000 in
theorem profile_control (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8) (p : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Plane, ‖z‖ = 1 → ∀ a : Plane, ‖a‖ ≤ 1/2 →
      let F := profile χ κ p
      Control (shift F z a) (C * ‖a‖) ∧
      ∀ x : Plane, |shift F z a x - fderiv ℝ (fun w => F w x) z a| ≤
        2*C*‖a‖^2*‖x‖^2 := by
  obtain ⟨A,hA,h⟩ := Hx_bounds hχ hk hk' p
  refine ⟨A,hA,?_⟩
  intro z hz a ha F
  have hz' := norm_ne_zero_iff.mp (by rw [hz]; norm_num : ‖z‖ ≠ 0)
  have smooth (w) (hw : w ≠ (0:Plane)) : ContDiff ℝ 2 (F w) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      ((smooth_profile hχ hk hk' p hw x).comp (f := fun y => (w,y)) x
        (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num)
  have sm (b) (hb : ‖b‖ ≤ 1/2) : ContDiff ℝ 2 (shift F z b) :=
    (smooth _ (add_ne hz hb)).sub (smooth _ hz')
  have zer (b) : shift F z b 0 = 0 := by simp [shift,F,profile_zero]
  have d0 (b) (hb : ‖b‖ ≤ 1/2) : fderiv ℝ (shift F z b) 0 = 0 := by
    have hw := add_ne hz hb
    rw [shift,fderiv_sub ((smooth _ hw).differentiable (by norm_num) _)
      ((smooth _ hz').differentiable (by norm_num) _)]
    exact (congrArg₂ (· - ·) (profile_deriv_zero hχ hk hk' p hw)
      (profile_deriv_zero hχ hk hk' p hz')).trans (sub_zero _)
  have H (b) (hb : ‖b‖ ≤ 1/2) (x) :
      fderiv ℝ (fderiv ℝ (shift F z b)) x = Hx χ κ p x (z+b) - Hx χ κ p x z :=
    H_sub (smooth _ (add_ne hz hb)) (smooth _ hz') x
  refine ⟨control_of_hessian (sm a ha) (zer a) (d0 a ha) (by positivity)
    (fun x => by rw [H a ha]; exact (h x z hz a ha).1),fun x => ?_⟩
  let f := fun t : ℝ => F (z + t • a) x
  have hh : DifferentiableAt ℝ (fun w => F w x) z :=
    ((smooth_profile hχ hk hk' p hz' x).comp (f := fun w => (w,x)) z
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have hd : HasDerivAt f (fderiv ℝ (fun w => F w x) z a) 0 := by
    have e : HasDerivAt (fun t : ℝ => z + t • a) a 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add z
    exact HasFDerivAt.comp_hasDerivAt (l := fun w => F w x) (0:ℝ)
      (by simpa using hh.hasFDerivAt) e
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  apply le_of_tendsto ((tendsto_const_nhds (x := shift F z a x)).sub ht).abs
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t _ hs
  obtain ⟨ht0,ht1⟩ := hs
  let b := t • a
  have htb : ‖b‖ = t * ‖a‖ := by rw [show b = _ from rfl,norm_smul,Real.norm_of_nonneg ht0.le]
  have hb : ‖b‖ ≤ 1/2 := htb.le.trans ((mul_le_of_le_one_left (norm_nonneg _) ht1).trans ha)
  let g := shift F z a - t⁻¹ • shift F z b
  have sm' : ContDiff ℝ 2 (t⁻¹ • shift F z b) := (sm b hb).const_smul (t⁻¹)
  have dg : fderiv ℝ g 0 = 0 := by
    rw [show g = _ from rfl,fderiv_sub ((sm a ha).differentiable (by norm_num) _)
      (sm'.differentiable (by norm_num) _),fderiv_const_smul_field,d0 a ha,Pi.smul_apply,d0 b hb,
      smul_zero,sub_zero]
  have hbound (y) : ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ 2*A*‖a‖^2 := by
    rw [show g = _ from rfl,H_sub (sm a ha) sm',fderiv_const_smul_field]
    erw [fderiv_const_smul_field (f := fderiv ℝ (shift F z b)) (t⁻¹)]
    rw [Pi.smul_apply,H a ha,H b hb]
    let u := Hx χ κ p y
    let L := fderiv ℝ u z
    rw [mul_assoc 2]
    refine cancel_linear (G := Hess) (u (z+a)-u z) (u (z+b)-u z) (L a) ht0
      (h y z hz a ha).2 ?_
    have eb : L b = t • L a := map_smul L t a
    rw [← eb]
    refine (h y z hz b hb).2.trans ?_
    rw [htb,show A*(t*‖a‖)^2 = t * (t * (A*‖a‖^2)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) ht1) ht0.le
  have hval := (control_of_hessian ((sm a ha).sub sm') (by simp [zer]) dg
    (by positivity) hbound).1 x
  simpa only [slope_def_field,f,zero_smul,add_zero,sub_zero,div_eq_inv_mul,g,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,shift,b] using hval

end LJ.Exp.Deformation
