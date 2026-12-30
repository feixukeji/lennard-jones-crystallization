import LJExp.Pinned.Test

/-!
# Restricting a centred integral without estimating the optimal field

If a set retains three quarters of the mass for every tilt within a factor
four of the infimum, its integral at *every* tilt is at least half the
unrestricted infimum. To see this, start at a near minimiser and stop on
the segment to the desired tilt when the unrestricted integral has doubled.
The restricted integral is convex along this segment.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ Pinned

variable {I : Type} [Fintype I] {K : (I → Plane) → ℝ} {c r b X : ℝ}
  {B : (I → Plane) →L[ℝ] ℝ}

def Balanced (K : (I → Plane) → ℝ) (B : (I → Plane) →L[ℝ] ℝ) : Prop :=
  ∀ D : (I → Plane) →L[ℝ] ℝ, (∫ x, tilt K B x) ≤ 4 * ∫ x, tilt K D x

lemma balanced_tail (hK : Continuous K)
    (hi : ∀ D, Integrable (tilt K D)) (hb : Balanced K B)
    (L : (I → Plane) →L[ℝ] ℝ) (hc : 0 < c) (hr : 0 ≤ r)
    (hm : ∀ x y, c * (L x - L y)^2 ≤ K x + K y - 2*K ((2:ℝ)⁻¹ • (x+y))) :
    ∫ x in {x | r ≤ L x}, tilt K B x ≤ 4 * Real.exp (-c*r^2) * ∫ x, tilt K B x := by
  let t := 2*c*r
  let A := {x | r ≤ L x}
  have hA : MeasurableSet A := measurableSet_le measurable_const L.continuous.measurable
  let F := A.indicator (fun x => Real.exp (t*r) * tilt K B x)
  let g := fun x => Real.exp (c*r^2/2) * tilt K B x
  have hF : F ≤ tilt K (B - t • L) := by
    intro x
    by_cases hx : x ∈ A
    · rw [show F x = _ from indicator_of_mem hx _,tilt,tilt,← Real.exp_add,Real.exp_le_exp,
        sub_apply,smul_apply,smul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_left (show r ≤ L x from hx) (show 0 ≤ t by unfold t; positivity)]
    · rw [show F x = 0 from indicator_of_notMem hx _]; exact (Real.exp_pos _).le
  have h₀ : ∀ x, 0 ≤ F x := indicator_nonneg fun _ _ =>
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hp : 0 < ∫ x, tilt K B x := integral_pos_of_integrable_nonneg_nonzero
    (tilt_cont hK B) (hi B) (fun _ => (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
  have h₁ := Transport.midpoint_haar (tilt_cont hK (B - t • L)) (tilt_cont hK (B + t • L))
    ((continuous_const (y := Real.exp (c*r^2/2))).mul (tilt_cont hK B))
    (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    (fun _ => mul_pos (Real.exp_pos _) (Real.exp_pos _))
    (((hi B).const_mul (Real.exp (t*r))).indicator hA) (hi (B + t • L))
    ((hi B).const_mul _) hF le_rfl h₀ (fun x y => by
      simp only [Pi.mul_apply,tilt,sub_apply,add_apply,smul_apply,smul_eq_mul,map_smul,map_add,
        pow_two,← Real.exp_add,Real.exp_le_exp]
      unfold t
      linarith only [hm x y,mul_nonneg hc.le (sq_nonneg (L x - L y - r))])
  change (∫ x, F x) * (∫ x, tilt K (B+t • L) x) ≤ (∫ x, g x)^2 at h₁
  have h₂ := mul_le_mul_of_nonneg_left (hb (B+t • L)) (integral_nonneg (μ := volume) h₀)
  have h₃ : (∫ x, F x) * (∫ x, tilt K B x) ≤ 4 * (∫ x, g x)^2 := by
    linarith only [h₁,h₂]
  unfold g F at h₃
  rw [integral_indicator hA,integral_const_mul,integral_const_mul,mul_pow,
    pow_two (∫ x, tilt K B x),← mul_assoc,← mul_assoc] at h₃
  apply le_of_mul_le_mul_left _ (Real.exp_pos (t*r))
  refine (le_of_mul_le_mul_right h₃ hp).trans_eq ?_
  rw [pow_two,← Real.exp_add,← mul_assoc,mul_left_comm (Real.exp (t*r)) (4:ℝ),
    ← Real.exp_add,show t*r + -c*r^2 = c*r^2/2 + c*r^2/2 by unfold t; ring]

private lemma interpolate (hi : ∀ D, Integrable (tilt K D)) (A : Set (I → Plane))
    (B D : (I → Plane) →L[ℝ] ℝ) (t : ℝ) (ht : t ∈ Icc 0 1) :
    ∫ x in A, tilt K ((1-t) • B + t • D) x ≤
      (1-t) * (∫ x in A, tilt K B x) + t * ∫ x in A, tilt K D x := by
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((hi B).integrableOn.const_mul _) ((hi D).integrableOn.const_mul _)]
  refine integral_mono (hi _).integrableOn
    (((hi B).integrableOn.const_mul _).fun_add ((hi D).integrableOn.const_mul _)) fun x => ?_
  have h := convexOn_exp.2 (mem_univ (-(K x+B x))) (mem_univ (-(K x+D x)))
    (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simp only [smul_eq_mul] at h
  refine le_trans (le_of_eq ?_) h
  rw [tilt,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  congr 1; ring

private lemma through_level (hi : ∀ D, Integrable (tilt K D))
    (B D : (I → Plane) →L[ℝ] ℝ)
    (h₁ : (∫ x, tilt K B x) ≤ X) (h₂ : X ≤ ∫ x, tilt K D x) :
    ∃ t ∈ Icc (0:ℝ) 1, (∫ x, tilt K ((1-t) • B + t • D) x) = X := by
  let F := fun t : ℝ => tilt K ((1-t) • B + t • D)
  have hcont : ContinuousOn (fun t => ∫ x, F t x) (Icc 0 1) := by
    refine continuousOn_of_dominated (fun t _ => (hi _).aestronglyMeasurable)
      (fun t ht => ae_of_all _ fun x => ?_) ((hi B).fun_add (hi D))
      (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (show 0 ≤ F t x from (Real.exp_pos _).le)]
      simp only [F,tilt,add_apply,smul_apply,smul_eq_mul]
      rcases le_total (B x) (D x) with h | h
      · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by nlinarith [ht.1])) (Real.exp_pos _).le
      · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith [ht.2]))
    · simp only [F,tilt,add_apply,smul_apply,smul_eq_mul]
      fun_prop
  exact intermediate_value_Icc zero_le_one hcont (by simpa [F] using And.intro h₁ h₂)

/-- A uniform restriction principle. Only the tilts near the infimum need a tail bound. -/
theorem restrict_tilts (hK : Continuous K) (hb : 0 < b)
    (h : ∀ x, b * (∑ i, ‖x i‖ ^ 2) ≤ K x) {A : Set (I → Plane)} (hA : MeasurableSet A)
    (hl : ∀ D : (I → Plane) →L[ℝ] ℝ, ee X ≤ ∫⁻ x, ee (-(K x + D x)))
    (hg : ∀ D, Balanced K D → (∫ x in Aᶜ, tilt K D x) ≤ 1/4 * ∫ x, tilt K D x)
    (D : (I → Plane) →L[ℝ] ℝ) :
    ee (X-1) ≤ ∫⁻ x in A, ee (-(K x+D x)) := by
  have hi := tilt_int hK hb h
  have hp (B : (I → Plane) →L[ℝ] ℝ) (x) : 0 ≤ tilt K B x := (Real.exp_pos _).le
  let Z := fun B => ∫ x, tilt K B x
  have hZ (B) : Real.exp X ≤ Z B := by
    have h₀ := hl B
    change ENNReal.ofReal _ ≤ ∫⁻ x, ENNReal.ofReal (tilt K B x) at h₀
    rw [← ofReal_integral_eq_lintegral_ofReal (hi B) (ae_of_all _ (hp B))] at h₀
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (hp B))).mp h₀
  have retain (B) (hB : Balanced K B) : 3/4 * Z B ≤ ∫ x in A, tilt K B x := by
    have h₀ := hg B hB
    rw [setIntegral_compl hA (hi B)] at h₀
    unfold Z; linarith
  change ENNReal.ofReal _ ≤ ∫⁻ x in A, ENNReal.ofReal (tilt K D x)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi D).integrableOn (ae_of_all _ (hp D))]
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨B,hB⟩ := near_min hK hb h
  have hpos : 0 < Z B := (Real.exp_pos _).trans_le (hZ B)
  have hsmall (E) (he : Z E ≤ 2 * Z B) : Balanced K E := by
    intro L
    exact he.trans ((mul_le_mul_of_nonneg_left (hB L) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  have hx : Real.exp (X-1) ≤ 3/4 * Real.exp X := by
    rw [Real.exp_sub,div_le_iff₀ (Real.exp_pos _)]
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos X).le,Real.exp_pos X]
  rcases le_total (Z D) (2 * Z B) with he|he
  · exact hx.trans ((mul_le_mul_of_nonneg_left (hZ D) (by norm_num)).trans (retain _ (hsmall D he)))
  obtain ⟨t,ht,ht'⟩ := through_level hi B D (show Z B ≤ 2 * Z B by linarith) he
  let E := (1-t) • B + t • D
  have heq : Z E = 2 * Z B := ht'
  have h₁ := (retain E (hsmall E heq.le)).trans (interpolate hi A B D t ht)
  have h₂ : (∫ x in A, tilt K B x) ≤ Z B :=
    setIntegral_le_integral (hi B) (ae_of_all _ (hp B))
  by_contra! hd
  have h₃ : (∫ x in A, tilt K D x) ≤ Z B := hd.le.trans (hx.trans
    ((mul_le_of_le_one_left (Real.exp_pos _).le (by norm_num)).trans (hZ B)))
  linarith only [h₁,heq,hpos,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left h₃ ht.1]

end LJ.Exp.Finite.Exact
