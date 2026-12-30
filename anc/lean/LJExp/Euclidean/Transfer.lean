import LJExp.Euclidean.Comparison
import LJExp.Euclidean.Torus

/-! # The entropy estimate with different quadratic forms

Only the form of the target energy enters the error term. Both the
mass and the optimal tilts disappear from the first variation.
-/

open MeasureTheory
noncomputable section
namespace LJ.Exp.Euclidean
open LJ Pinned Couple

variable {d : ℕ} {K : Vec d → ℝ}

theorem directional_lower (hk : ContDiff ℝ 2 K) (x v : Vec d) {a : ℝ}
    (ha : ∀ y, a ≤ Hess K y v) :
    K x + fderiv ℝ K x v + a/2 ≤ K (x+v) := by
  let X := fun t : ℝ => x + t • v
  let F := fun t => K (X t) - a/2 * t^2
  let D := fun t => fderiv ℝ K (X t) v - a * t
  have hX (t : ℝ) : HasDerivAt X v t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const v).const_add x
  have hD (t : ℝ) : HasDerivAt F (D t) t := by
    have h₁ := (hk.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hX t)
    convert! h₁.sub (((hasDerivAt_id' t).pow 2).const_mul (a/2)) using 1
    norm_num [D]
    ring
  have hH (t : ℝ) : HasDerivAt D (Hess K (X t) v - a) t := by
    have h₁ := (((hk.fderiv_right (m := 1) (by norm_num)).differentiable_one
      (X t)).hasFDerivAt.comp_hasDerivAt t (hX t))
    simpa only [map_zero,add_zero,zero_add,mul_one] using!
      (h₁.clm_apply (hasDerivAt_const t v)).sub ((hasDerivAt_id' t).const_mul a)
  have hm : Monotone D := monotone_of_deriv_nonneg
    (fun t => (hH t).differentiableAt) (fun t => by rw [(hH t).deriv]; exact sub_nonneg.mpr (ha _))
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F D zero_lt_one
    (fun t _ => (hD t).continuousAt.continuousWithinAt) (fun t _ => hD t)
  have hl := hm ht.1.le
  rw [he] at hl
  simp [F,D,X] at hl
  linarith

variable {I : Type} [Fintype I] {F G : (I → Plane) → ℝ} {t a b c : ℝ}

lemma potential_hess (sm : SmoothEnergy (lift (potential F t))) (ht : 0 < t)
    {v : Vec (dim I)}
    (ha : ∀ y r, a*r^2 ≤ lift F (y+r • v)+lift F (y-r • v)-2*lift F y)
    (y : Vec (dim I)) : a ≤ Hess (lift (potential F t)) y v := by
  refine hessian_lower sm.1 fun r => (ha y r).trans ?_
  simp only [lift,Function.comp_apply,map_add,map_sub,potential]
  have e := massive_second F t ((pack I).symm y) ((pack I).symm (r • v))
  linarith only [e,mul_nonneg ht.le (squares_nn ((pack I).symm (r • v)))]

def linearPart (F : (I → Plane) → ℝ) (t : ℝ) :=
  (best F t).comp (pack I).symm.toContinuousLinearMap

lemma derivative_potential (h : ContDiff ℝ 2 F) (t : ℝ) (x v : Vec (dim I)) :
    fderiv ℝ (lift (potential F t)) x v = fderiv ℝ (lift F) x v +
      fderiv ℝ (fun z => t * ‖z‖^2) x v + linearPart F t v := by
  have e : lift (potential F t) =
      fun z => lift F z + t*‖z‖^2 + linearPart F t z := by
    funext z
    rw [lift,Function.comp_apply,potential,massive,squares,unpack_sq]; rfl
  have h₁ : DifferentiableAt ℝ (lift F) x :=
    (h.comp (pack I).symm.contDiff).differentiable (by norm_num) x
  have h₂ : DifferentiableAt ℝ (fun z : Vec (dim I) => t * ‖z‖^2) x :=
    (differentiableAt_const t).mul (differentiableAt_id.norm_sq ℝ)
  rw [e,fderiv_fun_add (h₁.fun_add h₂) (linearPart F t).differentiableAt,
    fderiv_fun_add h₁ h₂,ContinuousLinearMap.fderiv,add_apply,add_apply]

theorem transfer (hc : ContDiff ℝ 2 F) (hp : ∀ x, 0 ≤ F x)
    (hc' : ContDiff ℝ 2 G) (hp' : ∀ x, 0 ≤ G x) (ht : 0 < t)
    (hm : Moments (potential F t) a) (hm' : Moments (potential G t) b)
    (hk : SmoothEnergy (lift (potential F t))) (hh : SmoothEnergy (lift (potential G t)))
    (A : Vec (dim I) → ℝ)
    (hlo : ∀ y v r, A v*r^2 ≤ lift G (y+r • v)+lift G (y-r • v)-2*lift G y)
    (L : Vec (dim I) →L[ℝ] ℝ) {Y : Vec (dim I) → ℝ}
    (hi : Integrable Y (prob (potential F t)))
    (hy : ∀ x v, fderiv ℝ (lift F) x v-fderiv ℝ (lift G) x v + L v ≤ A v/2 + Y x) :
    value G t ≤ value F t +
      (∫ x, lift F x - lift G x ∂prob (potential F t)) + ∫ x, Y x ∂prob (potential F t) := by
  refine compare_values hc.continuous hp hc'.continuous hp' ht hm hm' hk hh
    (L + linearPart G t - linearPart F t) hi ?_
  intro x y
  have e := directional_lower hh.1 x (y-x) (a := A (y-x))
    (potential_hess hh ht (fun u => hlo u (y-x)))
  rw [add_sub_cancel,derivative_potential hc'] at e
  rw [derivative_potential hc,sub_apply,add_apply]
  linarith only [e,hy x (y-x)]

end LJ.Exp.Euclidean
