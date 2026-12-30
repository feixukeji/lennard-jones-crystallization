import LJExp.Atlas.Integrated

/-! # Free energy comparison with the intrinsic field

This estimate uses the full physical energy. No tail was removed
before varying the free energy. The only remaining signed observable
is the work of the change of coordinates in the intrinsic law.
-/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap Vibration
open Labels (Stars Locked)
open LJ.Exp.Euclidean (Vec pack dim potential prob SmoothEnergy value)

variable {I J : Type} [Fintype I] [Fintype J] {P K : I → Prop} {y : I → Plane}
  {q n ℓ m κ β t c b R B D A ε : ℝ} {M : ℕ} (s : Stars P q y)
  {T : (J → Plane) →L[ℝ] (I → Plane)} {χ : ℝ → ℝ}
  {F G : (J → Plane) → ℝ} {L : Response}

lemma metric_scale {N : ℕ} {y : Fin N → Plane} {P : Fin N → Prop} (s : Stars P q y)
    (T : Vec (dim J) →L[ℝ] (Fin N → Plane)) (w : Vec (dim J)) (r : ℝ) :
    physicalMetric s T (r • w) = r^2 * physicalMetric s T w := by
  change shortSq y (place s (T (r • w))) = _
  rw [map_smul,map_smul,short_scale]; rfl

lemma first_integrable {W : Plane → Plane → ℝ} {μ : Measure (Vec (dim J))}
    (hl : 0 < ℓ) (hx : Expansion W n ℓ A L) (h : Forces W n ℓ B) (M : ℕ)
    (hm : ∀ i, Mean μ (fun x => ‖pulled T x i‖^2) R) :
    Integrable (fun x => first s W ℓ L M (pulled T x)) μ := by
  refine Integrable.const_mul (integrable_finsetSum _ fun z _ =>
    integrable_finsetSum _ fun v _ => ?_) _
  let w := move s v.1 z
  let r := delta s ℓ z v
  let a := Vibration.wt n v
  have hc := (view s z).continuous.prodMk (view s w).continuous
  have hd : Continuous (fun x => linear s W ℓ L z v (pulled T x)) := by
    simpa only [Function.comp_def,Function.uncurry,view_eq] using!
      ((work_cont s hx hl h z v).comp hc).comp (pulled T).continuous
  let θ := angle s z v
  have ht : 0 ≤ θ := norm_nonneg _
  have ha : 0 ≤ a := (wt_pos _ _).le
  have hr : 0 ≤ r := delta_nn _ _ _ _
  let C := 2*|A| *a*r + 2*|B| *a*θ
  refine (((hm z.1).add (hm w.1)).int.const_mul C).mono' hd.aestronglyMeasurable ?_
  refine .of_forall fun x => ?_
  let u := pulled T x
  let d := Intrinsic.step s u z v.1
  let f := W (triPoint ℓ v.1)
  have h₁ : |L v d (changeBase s ℓ z v)| ≤ |A| *a*r*‖d‖^2 :=
    (hx.bound hl v _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) ha) hr) (sq_nonneg _))
  obtain ⟨sm,zero,hh⟩ := h v
  have ht' (x) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ |B| *a :=
    (hh x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) ha)
  have hg : ‖fderiv ℝ f d‖ ≤ |B| *a*‖d‖ := by
    have he := force_lip sm (by positivity : 0 ≤ |B| *a) ht' 0 d
    simpa only [zero,sub_zero] using he
  have h₂ := (fderiv ℝ f d).le_of_opNorm_le hg (twist s z v (Intrinsic.read u w))
  rw [Real.norm_eq_abs,twist_norm,read_norm] at h₂
  have h₃ : ‖d‖^2 ≤ 2*(‖u z.1‖^2+‖u w.1‖^2) := step_sq s z v u
  have h₄ : ‖d‖*‖u w.1‖ ≤ 2*(‖u z.1‖^2+‖u w.1‖^2) := by
    linarith only [h₃,sq_nonneg (‖d‖-‖u w.1‖),sq_nonneg ‖u w.1‖,sq_nonneg ‖u z.1‖]
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  change _ + _*(θ*_) ≤ C*(‖u z.1‖^2+‖u w.1‖^2)
  unfold C
  linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ |A| *a*r by positivity),
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ |B| *a*θ by positivity)]

lemma integrate_transfer {a : ℝ} (hc : ContDiff ℝ 2 F) (hp : ∀ x, 0 ≤ F x)
    (hc' : ContDiff ℝ 2 G) (hp' : ∀ x, 0 ≤ G x) (ht : 0 < t)
    (hm : Pinned.Moments (potential F t) a) (hm' : Pinned.Moments (potential G t) b)
    (hk : SmoothEnergy (Euclidean.lift (potential F t))) (hh : SmoothEnergy (Euclidean.lift (potential G t)))
    (Q : Vec (dim J) → ℝ)
    (hlo : ∀ y v r, Q v*r^2 ≤ Euclidean.lift G (y+r • v)+Euclidean.lift G (y-r • v)-2*Euclidean.lift G y)
    (U : Vec (dim J) →L[ℝ] ℝ) {X Z : Vec (dim J) → ℝ}
    (hi : Integrable X (prob (potential F t))) (hz : Integrable Z (prob (potential F t)))
    (hy : ∀ x v, tangent (Euclidean.lift F) x v - tangent (Euclidean.lift G) x v +
      X x + U v ≤ Q v/2 + Z x) :
    value G t ≤ value F t - (∫ x, X x ∂prob (potential F t)) + ∫ x, Z x ∂prob (potential F t) := by
  have := (Euclidean.gibbs hm).1
  have hp₀ := Euclidean.center_prob hc.continuous hp ht hm
  have hs := Euclidean.gibbs_second hk (Euclidean.gibbs hm)
  have hj : Integrable (fun x => Euclidean.lift F x - Euclidean.lift G x) (prob (potential F t)) := by
    let V := Euclidean.linearPart F t - Euclidean.linearPart G t
    have e : (fun x => Euclidean.lift F x-Euclidean.lift G x) =
        fun x => (Euclidean.lift (potential F t) x-Euclidean.lift (potential G t) x)-V x := by
      funext x
      simp only [Euclidean.lift,Function.comp_apply,potential,Euclidean.massive,V,
        Euclidean.linearPart,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,sub_apply]
      ring
    rw [e]
    exact ((Euclidean.integrable_energy hk hs).sub'
      (Euclidean.integrable_energy hh hs)).sub' (Euclidean.zero_test hp₀ hs V).1
  have h := Euclidean.transfer hc hp hc' hp' ht hm hm' hk hh Q hlo U ((hz.sub' hi).sub' hj)
    (fun x v => by
      have he := hy x v
      unfold tangent at he
      linarith only [he])
  rw [integral_sub (hz.sub' hi) hj,integral_sub hz hi] at h
  exact h.trans_eq (by ring)

variable {N : ℕ} {Y : Fin N → Plane}

def stepPrice (c n : ℝ) := c/(4*multiplier n*(formCost n+1))

lemma stepPrice_pos (hc : 0 < c) (n : ℝ) : 0 < stepPrice c n := by
  have := formCost_nn n
  unfold stepPrice multiplier; positivity

lemma stepPrice_le (hc : 0 < c) (n : ℝ) :
    stepPrice c n*multiplier n/2*formCost n ≤ c/4 := by
  have := formCost_nn n
  have h : 0 < multiplier n := by unfold multiplier; positivity
  unfold stepPrice
  field_simp
  linarith

def transferCost [DecidableEq I] (K : I → Prop) (n ℓ B D c b R : ℝ) (M : ℕ) :=
  let ε := stepPrice c n
  (price D ε ℓ/12 * totalWeight s K n ℓ M + (D+D^2/ε)*missWeight K y n) *
    (2*Deformation.variance b (2*R)) +
  (B^2*(weightSum n/b)*(4*R)*totalWeight s K n ℓ M/(2*c))/12

end LJ.Exp.Atlas
