import LJExp.Pinned.Price

/-! # Existence and stationarity of the optimal tilt

Use the physical product space with its original volume measure. A
lower quadratic bound gives continuity of the normalising integral.
The integral over a translated ball bounds the norm of any field in
the sublevel set at zero, including in dimension zero.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Deformation
open LJ Vibration Pinned

variable {I : Type} [Fintype I] {K : (I → Plane) → ℝ} {b : ℝ}
  {B : (I → Plane) →L[ℝ] ℝ}

def minimum (K : (I → Plane) → ℝ) (B : (I → Plane) →L[ℝ] ℝ) :=
  ∀ D : (I → Plane) →L[ℝ] ℝ, (∫ x, tilt K B x) ≤ ∫ x, tilt K D x

private lemma partition_cont (hc : Continuous K) (hb : 0 < b)
    (h : ∀ x, b*(∑ i, ‖x i‖^2) ≤ K x) :
    Continuous (fun D => ∫ x, tilt K D x) := by
  apply continuous_iff_continuousAt.mpr
  intro D
  let r := ‖D‖+1
  have hr : 0 < r := by unfold r; positivity
  refine continuousAt_of_dominated (F := tilt K)
    (.of_forall fun L => (tilt_cont hc L).aestronglyMeasurable) ?_
    ((integrable_mass hb).const_mul (Real.exp (r^2/b))) (.of_forall fun x => ?_)
  · filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖D‖ < r by unfold r; linarith))] with L hl
    refine .of_forall fun x => ?_
    rw [tilt,Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add,Real.exp_le_exp]
    have h₁ : -L x ≤ r*‖x‖ := (neg_le_abs _).trans (L.le_of_opNorm_le (le_of_lt hl) _)
    have h₂ : r*‖x‖ ≤ r^2/b + b*‖x‖^2/2 := by
      field_simp
      nlinarith only [sq_nonneg (r-b*‖x‖),sq_nonneg r]
    linarith only [h x,h₁,h₂,mul_le_mul_of_nonneg_left (Pinned.norm_sq_le x) hb.le]
  · unfold tilt; fun_prop

private lemma unit_bound (hc : Continuous K) (hb : 0 < b)
    (h : ∀ x, b*(∑ i, ‖x i‖^2) ≤ K x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : (I → Plane) →L[ℝ] ℝ,
      (∫ x, tilt K L x) ≤ ∫ x, tilt K 0 x → ∀ x : I → Plane, ‖x‖ ≤ 1 →
      -L x ≤ C + ‖L‖/2 := by
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:I → Plane) 2).exists_bound_of_continuousOn
    hc.continuousOn
  let a := volume.real (Metric.ball (0:I → Plane) (1/2))
  have ha : 0 < a := ENNReal.toReal_pos
    (Metric.measure_ball_pos _ _ (by norm_num : (0:ℝ) < 1/2)).ne'
    measure_ball_lt_top.ne
  let Z := ∫ x, tilt K 0 x
  have hZ : 0 ≤ Z := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨|D|+Z/a,by positivity,fun L hL x hx => ?_⟩
  let t := -D-L x-‖L‖/2
  have h₁ : a*Real.exp t ≤ Z := by
    have hl := tilt_int hc hb h L
    let S := Metric.ball x (1/2)
    have h₂ : ∫ y in S, Real.exp t ≤ ∫ y in S, tilt K L y := by
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        hl.integrableOn measurableSet_ball fun y hy => Real.exp_le_exp.mpr ?_
      have he := (mem_ball_iff_norm.mp hy).le
      have hy' := norm_add_le (y-x) x
      rw [sub_add_cancel] at hy'
      have h₃ : K y ≤ D := (le_abs_self _).trans (hD y (mem_closedBall_zero_iff.mpr
        (by linarith only [hy',he,hx])))
      have h₄ := L.le_opNorm (y-x)
      rw [map_sub,Real.norm_eq_abs] at h₄
      unfold t
      linarith only [h₃,(abs_le.mp h₄).2,mul_le_mul_of_nonneg_left he (norm_nonneg L)]
    rw [setIntegral_const,smul_eq_mul,show volume.real S = a from
      Measure.addHaar_real_ball_center _ _ _] at h₂
    exact (h₂.trans (setIntegral_le_integral hl (ae_of_all _ fun _ => (Real.exp_pos _).le))).trans hL
  have h₂ := (le_div_iff₀' ha).mpr h₁
  have h₃ := Real.add_one_le_exp t
  unfold t at h₂ h₃
  linarith only [h₂,h₃,le_abs_self D]

theorem minimum_exists (hc : Continuous K) (hb : 0 < b)
    (h : ∀ x, b*(∑ i, ‖x i‖^2) ≤ K x) :
    ∃ B, minimum K B := by
  obtain ⟨C,hC,hbnd⟩ := unit_bound hc hb h
  apply (partition_cont hc hb h).exists_forall_le_of_isBounded 0
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2*C,fun L hL => ?_⟩
  have hh : ‖L‖ ≤ C + ‖L‖/2 := by
    refine L.opNorm_le_bound' (by positivity) fun x hx => ?_
    have hp := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    let y := ‖x‖⁻¹ • x
    have hy : ‖y‖ = 1 := by
      rw [show y = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx]
    have hl : ‖L y‖ ≤ C+‖L‖/2 := by
      rw [Real.norm_eq_abs,abs_le]
      have e := hbnd L hL (-y) (by rw [norm_neg,hy])
      rw [map_neg,neg_neg] at e
      exact ⟨by linarith only [hbnd L hL y hy.le],e⟩
    rw [show y = _ from rfl,map_smul,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hp,mul_comm] at hl
    exact hl
  linarith only [hh]

lemma tilt_derivative (hc : Continuous K) (hb : 0 < b)
    (h : ∀ x, b*(∑ i, ‖x i‖^2) ≤ K x) (L : (I → Plane) →L[ℝ] ℝ) :
    Integrable (fun x => tilt K B x * L x) ∧
      HasDerivAt (fun t : ℝ => ∫ x, tilt K (B-t • L) x)
        (∫ x, tilt K B x * L x) 0 := by
  let F := fun t : ℝ => tilt K (B-t • L)
  let G := fun t x => F t x * L x
  have hi (t) : Integrable (F t) := tilt_int hc hb h _
  have hs : Integrable (G 0) ∧ HasDerivAt (fun t => ∫ x, F t x) (∫ x, G 0 x) 0 := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
      (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))
      (.of_forall fun t => (hi t).aestronglyMeasurable) (hi 0)
      (((tilt_cont hc _).mul L.continuous).aestronglyMeasurable)
      (ae_of_all _ fun x t ht => ?_) ((hi 2).fun_add (hi (-2))) (ae_of_all _ fun x t _ => ?_)
    · change ‖F t x * L x‖ ≤ F 2 x + F (-2) x
      rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ F t x from (Real.exp_pos _).le),Real.norm_eq_abs]
      have e : |L x| ≤ Real.exp |L x| := by linarith [Real.add_one_le_exp |L x|]
      refine (mul_le_mul_of_nonneg_left e (show 0 ≤ F t x from (Real.exp_pos _).le)).trans ?_
      simp only [F,tilt,sub_apply,smul_apply,smul_eq_mul]
      rw [← Real.exp_add]
      rcases le_total 0 (L x) with hx|hx
      · rw [abs_of_nonneg hx]
        exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by nlinarith [ht.2])) (Real.exp_pos _).le
      rw [abs_of_nonpos hx]
      exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith [ht.1]))
    · simp only [G,F,tilt,sub_apply,smul_apply,smul_eq_mul]
      simpa using (((((hasDerivAt_id' t).mul_const (L x)).const_sub (B x)).const_add
        (K x)).neg.exp)
  simpa only [G,F,zero_smul,sub_zero] using hs

theorem minimum.centered (hB : minimum K B) (hc : Continuous K) (hb : 0 < b)
    (h : ∀ x, b*(∑ i, ‖x i‖^2) ≤ K x) (L : (I → Plane) →L[ℝ] ℝ) :
    Integrable L (Pinned.density (fun x => K x+B x)) ∧
    (∫ x, L x ∂Pinned.density (fun x => K x+B x)) = 0 := by
  obtain ⟨hi,hd⟩ := tilt_derivative (B := B) hc hb h L
  have hm : IsLocalMin (fun t : ℝ => ∫ x, tilt K (B-t • L) x) 0 := by
    refine .of_forall fun t => ?_
    simp only [zero_smul,sub_zero]
    exact hB _
  have he := hm.hasDerivAt_eq_zero hd
  have meas := (tilt_cont hc B).measurable.ennreal_ofReal
  have hn : ∀ᵐ x ∂volume, ENNReal.ofReal (tilt K B x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hp (x) : 0 ≤ tilt K B x := (Real.exp_pos _).le
  change Integrable L (volume.withDensity (fun x => ENNReal.ofReal (tilt K B x))) ∧
    (∫ x, L x ∂volume.withDensity (fun x => ENNReal.ofReal (tilt K B x))) = 0
  rw [integrable_withDensity_iff_integrable_smul' meas hn,
    integral_withDensity_eq_integral_toReal_smul meas hn]
  simpa only [ENNReal.toReal_ofReal (hp _),smul_eq_mul] using And.intro hi he

end LJ.Exp.Deformation
