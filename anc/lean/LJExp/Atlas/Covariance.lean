import LJExp.Atlas.Force
import LJExp.Euclidean.Scatter

/-! # Covariance of a sum of bond forces

The displacement map and the test map may be different. We apply
Brascamp--Lieb once to their sum for each deterministic test field.
-/

open Finset MeasureTheory
noncomputable section
namespace LJ.Exp.Atlas
open LJ Vibration LJ.Exp.Euclidean

variable {S : Type} {t : Finset S} {d : ℕ} {B A : ℝ} {w : S → ℝ}

lemma weighted_cs (a b : S → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i) :
    (∑ i ∈ t, w i*a i*b i)^2 ≤ (∑ i ∈ t, w i*(a i)^2)*(∑ i ∈ t, w i*(b i)^2) := by
  have h (f g : S → ℝ) : ∑ i ∈ t, w i*f i*g i =
      ∑ i ∈ t, (√(w i)*f i)*(√(w i)*g i) := by
    refine sum_congr rfl fun i hi => ?_
    linear_combination -f i * g i * Real.sq_sqrt (hw i hi)
  have e (f : S → ℝ) : ∑ i ∈ t, w i*f i^2 = ∑ i ∈ t, (√(w i)*f i)^2 :=
    sum_congr rfl fun i hi => by rw [mul_pow,Real.sq_sqrt (hw i hi)]
  rw [h,e,e]
  exact sum_mul_sq_le_sq_mul_sq ..

variable {ψ : S → Plane → ℝ} {D : S → Vec d →L[ℝ] Plane}
  {K : Vec d → ℝ} {P : Measure (Vec d)}

def projected (f : Plane → ℝ) (M : Vec d →L[ℝ] Plane) (a : Plane) (x : Vec d) :=
  fderiv ℝ f (M x) a

lemma projected_smooth {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (M : Vec d →L[ℝ] Plane)
    (a : Plane) : ContDiff ℝ 1 (projected f M a) :=
  ((hf.fderiv_right (m := 1) le_rfl).comp M.contDiff).clm_apply contDiff_const

lemma projected_deriv {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (M : Vec d →L[ℝ] Plane)
    (a : Plane) (x v : Vec d) : fderiv ℝ (projected f M a) x v =
      fderiv ℝ (fderiv ℝ f) (M x) (M v) a := by
  have h₁ := ((hf.fderiv_right (m := 1) le_rfl).differentiable_one (M x)).hasFDerivAt.comp x
    M.hasFDerivAt
  have h₂ := (h₁.clm_apply (hasFDerivAt_const a x)).fderiv
  unfold projected
  simp only [Function.comp_def] at h₂
  rw [h₂]; simp

def forceSum (t : Finset S) (ψ : S → Plane → ℝ) (D : S → Vec d →L[ℝ] Plane)
    (a : S → Plane) (x : Vec d) := ∑ i ∈ t, projected (ψ i) (D i) (a i) x

lemma projected_lp {f : Plane → ℝ} (hf : ContDiff ℝ 2 f)
    (M : Vec d →L[ℝ] Plane) (a : Plane)
    (hb : 0 ≤ B) (he : ∀ x, ‖fderiv ℝ f x‖ ≤ B*‖x‖) (hp : MemLp id 2 P) :
    MemLp (projected f M a) 2 P := by
  refine (hp.norm.const_mul (B*‖M‖*‖a‖)).mono'
    (projected_smooth hf M a).continuous.aestronglyMeasurable ?_
  refine .of_forall fun x => ?_
  exact ((fderiv ℝ f (M x)).le_of_opNorm_le (he _) a).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (M.le_opNorm x) hb)
      (norm_nonneg _)).trans_eq (by rw [id_eq]; ring))

theorem force_covariance (hk : SmoothEnergy K) (hp : Boltzmann K P)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hb : 0 ≤ B)
    (hs : ∀ i ∈ t, ContDiff ℝ 2 (ψ i) ∧ fderiv ℝ (ψ i) 0 = 0 ∧
        ∀ x, ‖fderiv ℝ (fderiv ℝ (ψ i)) x‖ ≤ B*w i)
    (ha : 0 ≤ A) (hd : ∀ x v, ∑ i ∈ t, w i*‖D i v‖^2 ≤ A * Couple.Hess K x v)
    (a : S → Plane) :
    MemLp (forceSum t ψ D a) 2 P ∧
    scatter P (forceSum t ψ D a) ≤ ∑ i ∈ t, (B^2*A*w i)*‖a i‖^2 := by
  have := hp.1
  have hi : MemLp (forceSum t ψ D a) 2 P := by
    apply memLp_finsetSum
    intro i h
    obtain ⟨sm,h₀,h₁⟩ := hs i h
    have hn := mul_nonneg hb (hw i h)
    refine projected_lp sm _ _ hn (fun x => ?_) (gibbs_second hk hp)
    simpa only [h₀,sub_zero] using force_lip sm hn h₁ 0 x
  refine ⟨hi,?_⟩
  have sm : ContDiff ℝ 1 (forceSum t ψ D a) := ContDiff.sum fun i h =>
    projected_smooth (hs i h).1 _ _
  let c := ∑ i ∈ t, B^2*A*w i*‖a i‖^2
  have hc : 0 ≤ c := sum_nonneg fun i h =>
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) ha) (hw i h)) (sq_nonneg _)
  have h (x v : Vec d) : (fderiv ℝ (forceSum t ψ D a) x v)^2 ≤ c*Couple.Hess K x v := by
    have he : |fderiv ℝ (forceSum t ψ D a) x v| ≤
        B*∑ i ∈ t, w i*‖a i‖*‖D i v‖ := by
      unfold forceSum
      rw [fderiv_fun_sum (fun i h => (projected_smooth (hs i h).1
        (D i) (a i)).differentiable_one x),_root_.sum_apply,mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i h => ?_)
      rw [projected_deriv (hs i h).1,← Real.norm_eq_abs]
      exact ((fderiv ℝ (fderiv ℝ (ψ i)) (D i x) (D i v)).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ (ψ i)) (D i x)).le_of_opNorm_le
          ((hs i h).2.2 _) _) (norm_nonneg _)).trans_eq (by ring))
    have e : c = B^2*A*∑ i ∈ t, w i*‖a i‖^2 := by simp only [c,mul_sum,mul_assoc]
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) he 2).trans ?_
    rw [mul_pow,e]
    refine (mul_le_mul_of_nonneg_left ((weighted_cs (fun i => ‖a i‖) (fun i => ‖D i v‖) hw).trans
      (mul_le_mul_of_nonneg_left (hd x v)
        (sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)))) (sq_nonneg B)).trans_eq ?_
    ring
  exact (Couple.variance_bound hk hp sm hi (integrable_const c) h (fun _ => hc)).trans_eq
    (by simp [c])

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def stressMap (t : Finset S) (ψ : S → Plane → ℝ) (D : S → Vec d →L[ℝ] Plane)
    (R : S → V →L[ℝ] Plane) (x : Vec d) : V →L[ℝ] ℝ :=
  ∑ i ∈ t, (fderiv ℝ (ψ i) (D i x)).comp (R i)

omit [FiniteDimensional ℝ V] in
lemma stressMap_apply (R : S → V →L[ℝ] Plane) (x : Vec d) (v : V) :
    stressMap t ψ D R x v = forceSum t ψ D (fun i => R i v) x := by
  rw [stressMap,_root_.sum_apply]; rfl

theorem force_trace (hk : SmoothEnergy K) (hp : Boltzmann K P)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hb : 0 ≤ B)
    (hs : ∀ i ∈ t, ContDiff ℝ 2 (ψ i) ∧ fderiv ℝ (ψ i) 0 = 0 ∧
        ∀ x, ‖fderiv ℝ (fderiv ℝ (ψ i)) x‖ ≤ B*w i)
    (ha : 0 ≤ A) (hd : ∀ x v, ∑ i ∈ t, w i*‖D i v‖^2 ≤ A * Couple.Hess K x v)
    {n : ℕ} (E : V ≃ₗ[ℝ] Vec n) (R : S → V →L[ℝ] Plane)
    (b : S → ℝ) (h₀ : ∀ i ∈ t, 0 ≤ b i) (hR : ∀ i ∈ t, ∀ v, ‖R i v‖^2 ≤ b i*‖E v‖^2)
    {c : ℝ} (hc : 0 < c) :
    ∃ (L : V →L[ℝ] ℝ) (Y : Vec d → ℝ), Integrable Y P ∧
      (∫ x, Y x ∂P) ≤ B^2*A*(∑ i ∈ t, w i*b i)/(2*c) ∧
      ∀ x v, |stressMap t ψ D R x v-L v| ≤ c*‖E v‖^2 + Y x := by
  have := hp.1
  have hh (i) (hi : i ∈ t) := mul_nonneg (mul_nonneg (sq_nonneg B) ha) (hw i hi)
  obtain ⟨L,Y,hi,hy,he⟩ := covariance_trace (P := P) E hc (stressMap t ψ D R) R
    (fun i => B^2*A*w i) hh h₀ hR (fun v => by
      simp only [stressMap_apply]
      exact force_covariance hk hp hw hb hs ha hd (fun i => R i v))
  exact ⟨L,Y,hi,hy.trans_eq (by simp only [mul_sum,mul_assoc]),he⟩

end LJ.Exp.Atlas
