import LJExp.Pinned.Main

/-!
# Trial on the free part of a lattice piece

Apply the fractional cover to the free sites themselves. Translation averaging
charges the bonds through the pins to the boundary. The sum of the translates of
an arbitrary linear field has zero mean by reflection. In particular this gives
a lower bound uniform in the linear field, including the force on the free sites.
-/

open MeasureTheory hiding extend
open Finset Filter
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ Vibration Pinned

variable {M : ℕ} [NeZero M] (P Q : Tor M → Prop) [DecidablePred P]
  {m n κ β ℓ A B : ℝ} {χ : ℝ → ℝ}

omit [NeZero M] in
private lemma term (W : Plane → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hw : ∀ d, |W d| ≤ a * ‖d‖ ^ 2) (i j t : Tor M) (u : Tor M → Plane)
    (hp : ∀ i, P i → Q i) :
    (if Q i ∧ Q j then W (extend P (take P t u) j - extend P (take P t u) i) else 0) ≤
      (if P i then W (u (j+t) - u (i+t)) else 0) +
        4 * (a * jump P i j) * (‖u (i+t)‖ ^ 2 + ‖u (j+t)‖ ^ 2) := by
  have h₀ : W 0 = 0 := abs_nonpos_iff.mp (by simpa using hw 0)
  have hx := abs_le.mp ((hw (u (j+t) - u (i+t))).trans
    (mul_le_mul_of_nonneg_left (norm_sq_sub_le _ _) ha))
  have hi' := abs_le.mp (hw (-(u (i+t))))
  rw [norm_neg] at hi'
  have hj' := abs_le.mp (hw (u (j+t)))
  have h₁ := mul_nonneg ha (sq_nonneg ‖u (j+t)‖)
  have h₂ := mul_nonneg ha (sq_nonneg ‖u (i+t)‖)
  by_cases hi : P i <;> by_cases hj : P j
  · simp [jump, hi, hj, hp i hi, hp j hj, extend, splice, take]
  · simp [jump,hi,hj,extend,splice,take]
    split <;> linarith
  · simp [jump,hi,hj,extend,splice,take]
    split <;> linarith
  · simp [jump, hi, hj, extend, splice, h₀]

private lemma row (W : Plane → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hw : ∀ d, |W d| ≤ a * ‖d‖ ^ 2) (i : Tor M) (v : NZ) (u : Tor M → Plane)
    (hp : ∀ i, P i → Q i) :
    ∑ t, (if Q i ∧ Q (i + offset M v.1) then
        W (diff (extend P (take P t u)) v.1 i) else 0) ≤
      (if P i then ∑ j, W (diff u v.1 j) else 0) +
        4 * (a * jump P i (i+offset M v.1)) * (2 * massSq u) := by
  have hs (j : Tor M) : ∑ t, ‖u (j+t)‖ ^ 2 = massSq u :=
    Equiv.sum_comp (Equiv.addLeft j) (fun z => ‖u z‖ ^ 2)
  refine (sum_le_sum fun t _ => term P Q W ha hw i (i+offset M v.1) t u hp).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, hs, hs, ← two_mul]
  congr 1
  by_cases hi : P i
  · simp only [hi,ite_true,add_right_comm i (offset M v.1)]
    exact Equiv.sum_comp (Equiv.addLeft i) (fun j => W (diff u v.1 j))
  simp [hi]

private lemma sum_in (a : ℝ) : ∑ i, (if P i then a else 0) = count P * a := by
  rw [← Fintype.sum_subtype_add_sum_subtype P]
  have h₁ (i : Subtype P) : (if P i.1 then a else 0) = a := ite_eq_left i.2
  have h₂ (i : Subtype (outside P)) : (if P i.1 then a else 0) = 0 := ite_eq_right i.2
  simp only [h₁,h₂,sum_const_zero,add_zero,sum_const,card_univ,nsmul_eq_mul,count]

lemma translated_energy (hp : ∀ i, P i → Q i) (hA : 0 ≤ A)
    (hw : BondBound m n χ κ β ℓ A) (u : Tor M → Plane) :
    ∑ t, cutEnergy m n χ κ β ℓ P (holes P Q) (take P t u) ≤
      count P * Vibration.energy m n χ κ β ℓ M u + 4 * A * crossing P n * massSq u := by
  let W := fun v : NZ => Wz m n χ κ β (triPoint ℓ v.1)
  have h := sum_le_sum (s := Vibration.cut M) fun v _ => sum_le_sum (s := univ) fun i _ =>
    row P Q (W v) (mul_nonneg hA (wt_pos n v).le) (hw v) i v u hp
  have he (v : NZ) (i : Tor M) :
      4 * (A * Vibration.wt n v * jump P i (i+offset M v.1)) * (2 * massSq u) =
      (8 * A * massSq u) * (Vibration.wt n v * jump P i (i+offset M v.1)) := by ring
  have eq : ∑ t, cutEnergy m n χ κ β ℓ P (holes P Q) (take P t u) =
      1/2 * ∑ v ∈ Vibration.cut M, ∑ i, ∑ t,
        if Q i ∧ Q (i + offset M v.1) then W v (diff (extend P (take P t u)) v.1 i) else 0 := by
    simp only [holes_eq P Q hp,← mul_sum]
    congr 1
    rw [sum_comm, sum_comm (s := Vibration.cut M)]
    exact sum_congr rfl fun i _ => sum_comm
  simp only [he,sum_add_distrib,sum_in,← mul_sum] at h
  have hn : 0 ≤ count P * (mass M / 2 * massSq u) :=
    mul_nonneg (by unfold count; positivity) (mul_nonneg (half_pos (mass_pos M)).le (massSq_nonneg u))
  rw [eq, Vibration.energy, Kper_eq, crossing]
  simp only [← mul_sum]
  unfold W at *
  linarith only [hn,h]

private def averageField (L : Field P →L[ℝ] ℝ) : (Tor M → Plane) →L[ℝ] ℝ :=
  L.comp (ContinuousLinearMap.pi fun _ => ∑ i, ContinuousLinearMap.proj i)

omit [DecidablePred P] in
private lemma average_apply (L : Field P →L[ℝ] ℝ) (u : Tor M → Plane) :
    averageField P L u = L (fun _ => ∑ i, u i) := by
  simp [averageField]

omit [DecidablePred P] in
private lemma linear_mean
    (h : Moments (Vibration.energy m n χ κ β ℓ M) B) (L : Field P →L[ℝ] ℝ) :
    Mean (density (Vibration.energy m n χ κ β ℓ M)) (averageField P L) 0 := by
  let J := Vibration.energy m n χ κ β ℓ M
  let F := averageField P L
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (-J x)) :=
    h.cont.neg.rexp.measurable.ennreal_ofReal
  have hn : ∀ᵐ x ∂volume, ENNReal.ofReal (Real.exp (-J x)) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  constructor
  · have hi := (total_mean h).int
    rw [density,integrable_withDensity_iff_integrable_smul' hm hn] at hi ⊢
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul] at hi ⊢
    refine ((h.int.fun_add hi).const_mul ‖F‖).mono'
      (h.cont.neg.rexp.mul F.continuous).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    change ‖Real.exp (-J x) * F x‖ ≤ ‖F‖ * (Real.exp (-J x) + Real.exp (-J x) * massSq x)
    have hx : ‖x‖ ≤ 1 + massSq x := by
      unfold massSq; nlinarith [Pinned.norm_sq_le x,sq_nonneg (‖x‖-1)]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left ((F.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (Real.exp_pos _).le).trans_eq (by ring)
  · rw [density,integral_withDensity_eq_integral_toReal_smul hm hn]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    have he (u : Tor M → Plane) :
        averageField P L (reflect 0 u) = -averageField P L u := by
      rw [average_apply, average_apply, ← map_neg]
      have e : ∑ i, reflect 0 u i = -(∑ i, u i) := by
        simp only [reflect,sum_neg_distrib]
        exact congrArg Neg.neg (Equiv.sum_comp (Equiv.subLeft (0+0)) u)
      simp only [e, Pi.neg_def]
    have hr := integral_reflect (0 : Tor M) (fun x =>
      Real.exp (-Vibration.energy m n χ κ β ℓ M x) * averageField P L x)
    simp only [energy_reflect,he,mul_neg,integral_neg] at hr
    linarith only [hr]

private lemma translated_face (n : ℝ) (hA : 0 ≤ A) (u : Tor M → Plane) :
    ∑ t, face P n A (take P t u) ≤ 2*A*crossing P n * massSq u := by
  have hs (i : Tor M) : ∑ t, ‖extend P (take P t u) i‖^2 ≤ massSq u := by
    refine le_trans ?_ (le_of_eq (Equiv.sum_comp (Equiv.addLeft i) (fun j => ‖u j‖^2)))
    refine sum_le_sum fun t _ => ?_
    by_cases hi : P i
    · rw [extend_in _ _ _ hi]; exact le_rfl
    · simp [extend_out _ _ _ hi]
  unfold face crossing
  rw [sum_comm]
  simp only [mul_sum,sum_mul]
  refine sum_le_sum fun v _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hs _) (hs _))
    (mul_nonneg (mul_nonneg hA (wt_pos _ _).le) (jump_nonneg P _ _))).trans_eq (by ring)

/-- The extra boundary quadratic form pays for deletion of the bonds
to missing neighbours without losing curvature on the slice. -/
theorem translate_lower [Nonempty (Subtype P)]
    (hp : ∀ i, P i → Q i) (hA : 0 ≤ A) (hw : BondBound m n χ κ β ℓ A)
    (h : Moments (Vibration.energy m n χ κ β ℓ M) B)
    (hj : Continuous (fun x => cutEnergy m n χ κ β ℓ P (holes P Q) x + face P n A x))
    (L : Field P →L[ℝ] ℝ) :
    ee (count P * free m n χ κ β ℓ M - 6 * A * crossing P n * B) ≤
      ∫⁻ x, ee (-(cutEnergy m n χ κ β ℓ P (holes P Q) x + face P n A x + L x)) := by
  have hy := ((total_mean h).mul (show 0 ≤ 6*A*crossing P n from
    mul_nonneg (by positivity) (crossing_nonneg P n))).add (linear_mean P h L)
  have h₁ (u : Tor M → Plane) : ∑ t, L (take P t u) = averageField P L u := by
    rw [← map_sum,average_apply]
    refine congrArg L ?_
    funext i
    rw [Finset.sum_apply]
    exact Equiv.sum_comp (Equiv.addLeft i.1) u
  refine le_trans (le_of_eq ?_) (fill (D := 6*A*crossing P n * B) (A := 0) h P
    (hj.add L.continuous).measurable (hy.mono (le_of_eq (by ring))) ?_)
  · rw [sub_zero]; rfl
  · intro u
    rw [sum_add_distrib,h₁,sum_add_distrib]
    linarith only [translated_energy P Q hp hA hw u,translated_face P n hA u]

end LJ.Exp.Finite.Exact
