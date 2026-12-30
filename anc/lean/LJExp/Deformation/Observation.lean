import LJExp.Deformation.Center

/-! # Second moments and comparison at an optimal linear field -/

open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Deformation
open LJ Vibration Pinned

variable {I : Type} [Fintype I] {K : (I → Plane) → ℝ} {b c D : ℝ}
  {B : (I → Plane) →L[ℝ] ℝ}

lemma minimum.observation (hB : minimum K B) (hc : Continuous K) (hb : 0 < b)
    (h : ∀ x, b*(∑ i, ‖x i‖^2) ≤ K x) (hD : 0 < D)
    (G : (I → Plane) →L[ℝ] Plane)
    (hg : ∀ x y, ‖G (x-y)‖^2 ≤ D * (K x + K y - 2*K ((2:ℝ)⁻¹ • (x+y)))) :
    let J := fun x => K x + B x
    Mean (Pinned.density J) (fun x => ‖G x‖^2) ((32*Real.exp 1^2*D)*part J) := by
  intro J
  let L (j : Fin 2) := (EuclideanSpace.proj j).comp G
  have ht (j : Fin 2) (t : ℝ) : (fun x => Real.exp (t * L j x - J x)) = tilt K (B - t • L j) := by
    funext x
    rw [tilt,sub_apply,smul_apply,smul_eq_mul]
    unfold J; congr 1; ring
  have hi : Integrable fun x => Real.exp (-J x) := tilt_int hc hb h B
  have hs (j : Fin 2) (x y : I → Plane) :
      D⁻¹ * (L j x - L j y)^2 ≤ J x + J y - 2 * J ((2:ℝ)⁻¹ • (x+y)) := by
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (G (x-y)) j) 2
    rw [Real.norm_eq_abs,sq_abs] at h₁
    unfold J
    rw [← map_sub,map_smul,map_add,smul_eq_mul,inv_mul_le_iff₀ hD]
    exact (h₁.trans (hg x y)).trans_eq (by ring)
  have aux (j : Fin 2) := scalar_moment (J := J) (hc.add B.continuous) (L j).continuous
    hi (inv_pos.mpr hD) (hs j)
    (fun t => by rw [ht j t]; exact tilt_int hc hb h _)
    (fun t => by
      rw [ht j t]
      exact (hB _).trans (le_mul_of_one_le_left
        (integral_nonneg fun _ => (Real.exp_pos _).le) (by norm_num)))
  obtain ⟨h₀,q₀⟩ := aux 0
  obtain ⟨h₁,q₁⟩ := aux 1
  have e (x : I → Plane) : (ENNReal.ofReal (Real.exp (-J x))).toReal • ‖G x‖^2 =
      Real.exp (-J x)*(L 0 x)^2 + Real.exp (-J x)*(L 1 x)^2 := by
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,Low.norm_two,mul_add]; rfl
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-J x))) :=
    (tilt_cont hc B).measurable.ennreal_ofReal
  have hn : ∀ᵐ x ∂volume, ENNReal.ofReal (Real.exp (-J x)) < ⊤ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  constructor
  · rw [Pinned.density,integrable_withDensity_iff_integrable_smul' hm hn]
    simp only [e]; exact h₀.fun_add h₁
  · rw [Pinned.density,integral_withDensity_eq_integral_toReal_smul hm hn]
    simp only [e]
    rw [integral_add h₀ h₁]
    exact (add_le_add q₀ q₁).trans_eq (by unfold part J; rw [div_inv_eq_mul]; ring)

lemma minimum.moments (hB : minimum K B) (hc : Continuous K) (hb : 0 < b)
    (h : ∀ x, b*(∑ i, ‖x i‖^2) ≤ K x) (hD : 0 < D)
    (hg : ∀ i x y, ‖(x-y) i‖^2 ≤ D * (K x + K y - 2*K ((2:ℝ)⁻¹ • (x+y)))) :
    Moments (fun x => K x+B x) (32*Real.exp 1^2*D) := by
  have hi := tilt_int hc hb h B
  exact ⟨hc.add B.continuous,hi,integral_pos_of_integrable_nonneg_nonzero
    (tilt_cont hc B) hi (fun _ => (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne',
    fun i => hB.observation hc hb h hD (ContinuousLinearMap.proj i) (hg i)⟩

/-- The field in the second integral is arbitrary. The comparison cost is
averaged against the first integral only. -/
lemma minimum.compare (hB : minimum K B) (hc : Continuous K) (hb : 0 < b)
    (h : ∀ x, b*(∑ i, ‖x i‖^2) ≤ K x)
    (hm : Moments (fun x => K x+B x) c) {f : (I → Plane) → ℝ}
    (hf : Mean (Pinned.density (fun x => K x+B x)) f (D*part (fun x => K x+B x)))
    (J : (I → Plane) → ℝ) (hj : ∀ x, J x ≤ K x + f x)
    (L : (I → Plane) →L[ℝ] ℝ) :
    (∫⁻ x, ee (-(K x+B x))) ≤ ee D * ∫⁻ x, ee (-(J x+L x)) := by
  have he := hB.centered hc hb h (L-B)
  have ht : Mean (Pinned.density (fun x => K x+B x)) (L-B) 0 := ⟨he.1,he.2.le⟩
  have h₁ := hm.test ((hf.add ht).mono (le_of_eq (add_zero _))) 0
    (g := fun x => ee (-(J x+L x))) (fun x => ee_mono (by
      rw [Pi.sub_apply]; linarith only [hj x]))
  rw [hm.integral]
  refine le_trans ?_ (mul_le_mul_right h₁ _)
  rw [ee,ee,ee,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  exact le_of_eq (by congr 2; ring)

end LJ.Exp.Deformation
