import LJExp.Euclidean.Comparison

/-! # Taking the trace of a covariance bound in the energy metric

The test space can be a full pinned field or a single coordinate patch.
Only a finite family of plane-valued observations is used. Its size need
not agree with the dimension of the test space.
-/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Euclidean
open LJ

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} (E : V ≃ₗ[ℝ] Vec n)

def axis (i : Fin n) := E.symm (EuclideanSpace.single i 1)
def component (i : Fin n) : V →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp E.toLinearMap.toContinuousLinearMap

lemma axis_norm (v : V) : ∑ i, component E i v ^ 2 = ‖E v‖^2 := by
  change (∑ i, (E v i)^2) = _
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

lemma axis_expand (f : V →L[ℝ] ℝ) (v : V) :
    ∑ i, f (axis E i) * component E i v = f v := by
  have he : ∑ i, component E i v • axis E i = v := by
    apply E.injective
    simp only [axis,map_sum,map_smul,LinearEquiv.apply_symm_apply]
    change (∑ i, E v i • EuclideanSpace.single i 1) = E v
    simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (E v)
  conv_rhs => rw [← he,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

lemma axis_trace (L : V →L[ℝ] Plane)
    {K : ℝ} (hk : 0 ≤ K) (bound : ∀ v, ‖L v‖^2 ≤ K*‖E v‖^2) :
    ∑ i, ‖L (axis E i)‖^2 ≤ 2*K := by
  have row (j : Fin 2) : (∑ i, (L (axis E i) j)^2) ≤ K := by
    let f := (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).comp L
    let v := E.symm (WithLp.toLp 2 fun i => f (axis E i))
    let S := ∑ i, f (axis E i)^2
    have coord (i : Fin n) : component E i v = f (axis E i) := by
      change E v i = _
      unfold v
      rw [LinearEquiv.apply_symm_apply]
    have value : f v = S := by
      rw [← axis_expand E f v]
      simp only [coord,S,pow_two]
    have mass : ‖E v‖^2 = S := by
      rw [← axis_norm]
      simp only [coord,S]
    have h : (f v)^2 ≤ K*‖E v‖^2 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (L v) j) 2).trans (bound v)
    rw [value,mass,pow_two] at h
    have nn : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
    rcases nn.eq_or_lt with zero|pos
    · exact zero.symm.trans_le hk
    exact le_of_mul_le_mul_right h pos
  simp only [Low.norm_two,sum_add_distrib]
  exact (add_le_add (row 0) (row 1)).trans_eq (two_mul _).symm

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Type} {t : Finset S} {B : S → ℝ} {c : ℝ}

def scatter (P : Measure Ω) (g : Ω → ℝ) := ∫ x, (g x-∫ z, g z ∂P)^2 ∂P

theorem covariance_trace (hc : 0 < c) (F : Ω → V →L[ℝ] ℝ) (R : S → V →L[ℝ] Plane)
    (hw : S → ℝ) (hw₀ : ∀ i ∈ t, 0 ≤ hw i)
    (hb : ∀ i ∈ t, 0 ≤ B i)
    (hd : ∀ i ∈ t, ∀ v, ‖R i v‖^2 ≤ B i * ‖E v‖^2)
    (hv : ∀ v, MemLp (fun x => F x v) 2 P ∧ scatter P (fun x => F x v) ≤
        ∑ i ∈ t, hw i*‖R i v‖^2) :
    ∃ (L : V →L[ℝ] ℝ) (D : Ω → ℝ), Integrable D P ∧
      (∫ x, D x ∂P) ≤ (∑ i ∈ t, hw i*B i)/(2*c) ∧
      ∀ x v, |F x v-L v| ≤ c*‖E v‖^2 + D x := by
  let a := fun i => ∫ x, F x (axis E i) ∂P
  let g := fun i x => F x (axis E i)-a i
  let L := ∑ i, a i • component E i
  let D := fun x => (∑ i, g i x^2)/(4*c)
  have hi (i) : Integrable (fun x => g i x^2) P :=
    ((hv (axis E i)).1.sub (memLp_const (a i))).integrable_sq
  refine ⟨L,D,(integrable_finsetSum _ fun i _ => hi i).div_const _,?_,?_⟩
  · unfold D
    rw [integral_div,integral_finsetSum _ fun i _ => hi i]
    have h (i) : (∫ x, g i x^2 ∂P) ≤ ∑ j ∈ t, hw j * ‖R j (axis E i)‖^2 :=
      (hv (axis E i)).2
    have e := sum_le_sum (s := univ) fun i _ => h i
    rw [sum_comm] at e
    have e' : ∑ j ∈ t, ∑ i, hw j * ‖R j (axis E i)‖^2 ≤
        2*∑ j ∈ t, hw j*B j := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (axis_trace E (R j) (hb j hj) (hd j hj))
        (hw₀ j hj)).trans_eq (by ring)
    exact (div_le_div_of_nonneg_right (e.trans e') (by positivity)).trans_eq (by field_simp; ring)
  intro x v
  have eq : F x v-L v = ∑ i, g i x*component E i v := by
    rw [← axis_expand E (F x) v]
    simp only [L,g,_root_.sum_apply,smul_apply,smul_eq_mul,sub_mul,sum_sub_distrib]
  unfold D
  rw [eq,← axis_norm,mul_sum,sum_div,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_le]
  constructor
  · field_simp
    linarith only [sq_nonneg (g i x+2*c*component E i v)]
  · field_simp
    linarith only [sq_nonneg (g i x-2*c*component E i v)]

lemma basis_for {J : Type} [Fintype J] (T : J → V →L[ℝ] Plane)
    (hi : ∀ x, (∀ i, T i x = 0) → x = 0) :
    ∃ (d : ℕ) (E : V ≃ₗ[ℝ] Vec d), ∀ x, ‖E x‖^2 = ∑ i, ‖T i x‖^2 := by
  let W := PiLp 2 (fun _ : J => Plane)
  let f : V →ₗ[ℝ] W :=
    { toFun := fun x => WithLp.toLp 2 fun i => T i x
      map_add' := fun x y => by ext1 i; exact map_add _ _ _
      map_smul' := fun r x => by ext1 i; exact map_smul _ _ _ }
  have hf : Function.Injective f := by
    intro x y e
    apply sub_eq_zero.mp
    refine hi _ fun i => ?_
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun u : W => u i) e
  let e := LinearEquiv.ofInjective f hf
  let b := stdOrthonormalBasis ℝ (LinearMap.range f)
  refine ⟨_,e.trans b.repr.toLinearEquiv,fun x => ?_⟩
  change ‖b.repr (e x)‖^2 = _
  rw [LinearIsometryEquiv.norm_map]
  change ‖f x‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2]; rfl

end LJ.Exp.Euclidean
