import LJExp.Vibration.Main

/-! # A tilt with controlled point moments

For an upper estimate it suffices to choose a tilt within a factor two of
the infimum. Opposite exponential tilts then give second moments at the
scale of the point evaluation inequalities, without differentiating the
normalising integral. All factors here occur once per integral.
-/

open MeasureTheory Filter Set
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration

variable {I : Type} [Fintype I] {K : (I → Plane) → ℝ} {b c : ℝ}

def tilt (K : (I → Plane) → ℝ) (B : (I → Plane) →L[ℝ] ℝ) (x : I → Plane) :=
  Real.exp (-(K x + B x))

omit [Fintype I] in
lemma tilt_cont (hK : Continuous K) (B : (I → Plane) →L[ℝ] ℝ) :
    Continuous (tilt K B) := by unfold tilt; fun_prop

lemma norm_sq_le (x : I → Plane) : ‖x‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 := by
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity), pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  exact Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

lemma tilt_int (hK : Continuous K) (hb : 0 < b)
    (h : ∀ x, b * (∑ i, ‖x i‖ ^ 2) ≤ K x) (B : (I → Plane) →L[ℝ] ℝ) :
    Integrable (tilt K B) := by
  refine ((integrable_mass hb).const_mul (Real.exp (‖B‖ ^ 2 / b))).mono'
    (tilt_cont hK B).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [tilt, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
  have h₁ : -B x ≤ ‖B‖ * ‖x‖ := (neg_le_abs _).trans (B.le_opNorm x)
  have h₂ : ‖B‖ * ‖x‖ ≤ ‖B‖ ^ 2 / b + b * ‖x‖ ^ 2 / 2 := by
    field_simp
    nlinarith [sq_nonneg (‖B‖ - b*‖x‖)]
  linarith only [h x, h₁, h₂, mul_le_mul_of_nonneg_left (norm_sq_le x) hb.le]

lemma near_min (hK : Continuous K) (hb : 0 < b)
    (h : ∀ x, b * (∑ i, ‖x i‖ ^ 2) ≤ K x) :
    ∃ B : (I → Plane) →L[ℝ] ℝ, ∀ D : (I → Plane) →L[ℝ] ℝ,
      (∫ x, tilt K B x) ≤ 2 * ∫ x, tilt K D x := by
  let Z := fun B : (I → Plane) →L[ℝ] ℝ => ∫ x, tilt K B x
  let g := fun x => Real.exp (-(K x + K (-x)))
  have hn (x) : 0 ≤ K x := (by positivity : 0 ≤ b * ∑ i, ‖x i‖ ^ 2).trans (h x)
  have hg : Continuous g := by unfold g; fun_prop
  have hi : Integrable g := by
    refine (tilt_int hK hb h 0).mono' hg.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    unfold g
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, tilt,
      Real.exp_le_exp, zero_apply]
    linarith [hn (-x)]
  have hp : 0 < ∫ x, g x := integral_pos_of_integrable_nonneg_nonzero hg hi
    (fun _ => (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
  have hneg : MeasurePreserving (fun x : I → Plane => -x) :=
    volume_preserving_pi fun _ => Measure.measurePreserving_neg (volume : Measure Plane)
  let : (volume : Measure (I → Plane)).IsNegInvariant := ⟨hneg.map_eq⟩
  have hl : (∫ x, g x) / 2 ∈ lowerBounds (range Z) := by
    rintro _ ⟨D,rfl⟩
    have hD := tilt_int hK hb h D
    have hD' : Integrable (fun x => tilt K D (-x)) := hneg.integrable_comp_of_integrable hD
    have h₁ := integral_mono hi (hD.fun_add hD') (fun x => by
      change Real.exp _ ≤ tilt K D x + tilt K D (-x)
      rw [tilt, tilt, map_neg]
      rcases le_total (D x) 0 with hx | hx
      · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith [hn (-x)]))
          (Real.exp_pos _).le
      · exact le_add_of_nonneg_of_le (Real.exp_pos _).le
          (Real.exp_le_exp.mpr (by linarith [hn x])))
    rw [integral_add hD hD', integral_neg_eq_self] at h₁
    unfold Z; linarith
  have hne : (range Z).Nonempty := range_nonempty _
  have hpos := (half_pos hp).trans_le (le_csInf hne hl)
  obtain ⟨_,⟨B,rfl⟩,hB⟩ := exists_lt_of_csInf_lt hne (by linarith : sInf (range Z) < 2 * sInf (range Z))
  exact ⟨B, fun D => hB.le.trans (mul_le_mul_of_nonneg_left
    (csInf_le ⟨_,hl⟩ (mem_range_self D)) (by norm_num))⟩

private lemma exp_sq (x : ℝ) : x ^ 2 ≤ 4 * (Real.exp x + Real.exp (-x)) := by
  have h := Real.add_one_le_exp (|x| / 2)
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ |x| / 2)
    (le_trans (by linarith : |x| / 2 ≤ |x| / 2 + 1) h) 2
  rw [div_pow, sq_abs, pow_two (Real.exp _), ← Real.exp_add, add_halves] at h₁
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h₁; linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos hx] at h₁; linarith [Real.exp_pos x]

/-- A scalar moment estimate from bounds on the two tilted integrals. -/
lemma scalar_moment {J L : (I → Plane) → ℝ} (hj : Continuous J) (hl : Continuous L)
    (hi : Integrable fun x => Real.exp (-J x)) (hc : 0 < c)
    (hmid : ∀ x y, c * (L x - L y)^2 ≤ J x + J y - 2*J ((2:ℝ)⁻¹ • (x+y)))
    (ht : ∀ t : ℝ, Integrable fun x => Real.exp (t * L x - J x))
    (hbal : ∀ t : ℝ, (∫ x, Real.exp (-J x)) ≤ 2 * ∫ x, Real.exp (t * L x - J x)) :
    Integrable (fun x => Real.exp (-J x) * L x ^ 2) ∧
    (∫ x, Real.exp (-J x) * L x ^ 2) ≤
      (16 * Real.exp 1 ^ 2 / c) * ∫ x, Real.exp (-J x) := by
  let f := fun t : ℝ => fun x => Real.exp (t * L x - J x)
  let g := fun x => Real.exp 1 * Real.exp (-J x)
  let Z := ∫ x, Real.exp (-J x)
  have hp : 0 < Z := integral_pos_of_integrable_nonneg_nonzero hj.neg.rexp hi
    (fun _ => (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
  have h (t : ℝ) (he : t ^ 2 = c) : (∫ x, f t x) ≤ 2 * Real.exp 1 ^ 2 * Z := by
    have hm (x y) : f t x * f (-t) y ≤ g ((2:ℝ)⁻¹ • (x+y)) ^ 2 := by
      unfold f g
      rw [← Real.exp_add, ← Real.exp_add, pow_two, ← Real.exp_add, Real.exp_le_exp]
      have h₁ := hmid x y
      rw [← he] at h₁
      linarith only [h₁, sq_nonneg (t*(L x-L y)-1/2)]
    have hf (s) : Continuous (f s) := by unfold f; fun_prop
    have h₁ := Transport.midpoint_haar (hf t) (hf (-t)) (show Continuous g by unfold g; fun_prop)
      (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
      (fun _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)) (ht _) (ht _)
      (hi.const_mul (Real.exp 1)) le_rfl le_rfl (fun _ => (Real.exp_pos _).le) hm
    have h₂ : ∫ x, g x = Real.exp 1 * Z := integral_const_mul _ _
    rw [h₂] at h₁
    have h₃ := mul_le_mul_of_nonneg_left (hbal (-t)) (show 0 ≤ ∫ x, f t x from
      integral_nonneg fun _ => (Real.exp_pos _).le)
    apply le_of_mul_le_mul_right _ hp
    change (∫ x, f t x) * (∫ x, f (-t) x) ≤ (Real.exp 1 * Z) ^ 2 at h₁
    change (∫ x, f t x) * Z ≤ _ * (2 * ∫ x, f (-t) x) at h₃
    linarith only [h₁,h₃]
  let t := √c
  have he : t ^ 2 = c := Real.sq_sqrt hc.le
  have h₁ := (ht t).fun_add (ht (-t))
  have h₂ (x) : ‖Real.exp (-J x) * L x ^ 2‖ ≤ 4 / c * (f t x + f (-t) x) := by
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, le_div_iff₀ hc]
    have ht' := mul_le_mul_of_nonneg_left (exp_sq (t * L x)) (Real.exp_pos (-J x)).le
    rw [mul_pow, he, mul_left_comm _ (4:ℝ), mul_add (Real.exp (-J x)),
      ← Real.exp_add, ← Real.exp_add] at ht'
    unfold f
    simp only [sub_eq_add_neg, neg_mul, add_comm (-J x)] at ht' ⊢
    linarith only [ht']
  have hi' := (h₁.const_mul (4 / c)).mono' (show Continuous (fun x => Real.exp (-J x) * L x ^ 2)
    by fun_prop).aestronglyMeasurable (ae_of_all _ h₂)
  refine ⟨hi', (integral_mono hi' (h₁.const_mul (4 / c))
    (fun x => (le_abs_self _).trans (h₂ x))).trans ?_⟩
  rw [integral_const_mul, integral_add (ht t) (ht (-t))]
  exact (mul_le_mul_of_nonneg_left (add_le_add (h t he) (h (-t) (by rwa [neg_sq])))
    (show 0 ≤ 4 / c by positivity)).trans_eq (by unfold Z; ring)

end LJ.Exp.Pinned
