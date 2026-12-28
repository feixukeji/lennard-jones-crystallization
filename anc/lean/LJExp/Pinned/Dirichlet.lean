import LJExp.Pinned.Splice

/-! # A massless Dirichlet comparison

A lower curvature bound on the free space and a one-sided boundary
correction suffice. The bulk term is the massive free energy of the
actual nonlinear torus, with exactly the number of free sites.
-/

open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration

variable {M : ℕ} [NeZero M] (P : Tor M → Prop) [DecidablePred P]
variable {m n κ β ℓ c A : ℝ} {χ : ℝ → ℝ} {J : Field P → ℝ}

omit [NeZero M] in
lemma extend_cont : Continuous (extend P) := by
  refine continuous_pi fun i => ?_
  by_cases hi : P i
  · simp only [extend_in P _ _ hi]; exact continuous_apply _
  · simp only [extend_out P _ _ hi]; exact continuous_const

omit [NeZero M] in
lemma extend_add (x y : Field P) : extend P (x+y) = extend P x + extend P y := by
  funext i
  by_cases hi : P i <;> simp [extend,splice,hi]

omit [NeZero M] in
lemma extend_sub (x y : Field P) : extend P (x-y) = extend P x - extend P y := by
  funext i
  by_cases hi : P i <;> simp [extend,splice,hi]

variable [Nonempty (Subtype (outside P))]

lemma slice_point (x : Field P) (i : Subtype P) :
    ‖x i‖ ^ 2 ≤ 16 * H M * gradSq (extend P x) := by
  obtain ⟨p⟩ := ‹Nonempty (Subtype (outside P))›
  simpa only [extend_in P _ i.1 i.2] using
    pinned_point (extend_out P x p.1 p.2) i.1

lemma slice_lower (hc : 0 < c) (h : ∀ x, c * gradSq (extend P x) ≤ J x) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, b * (∑ i, ‖x i‖ ^ 2) ≤ J x := by
  have hp := zero_lt_one.trans_le (H_one M)
  refine ⟨c / ((count P+1) * (16 * H M)), by unfold count; positivity, fun x => ?_⟩
  refine le_trans ?_ (h x)
  have h₁ := sum_le_sum (s := univ) fun i _ => slice_point P x i
  rw [sum_const,card_univ,nsmul_eq_mul] at h₁
  unfold count
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₁ hc.le,
    mul_nonneg (mul_pos hc hp).le (gradSq_nonneg (extend P x))]

lemma slice_gap (hc : 0 < c)
    (hs : ∀ x y, c * gradSq (extend P y) ≤ J (x+y) + J (x-y) - 2 * J x)
    (i : Subtype P) (x y : Field P) :
    coeff c M * ‖x i - y i‖ ^ 2 ≤ J x + J y - 2 * J ((2:ℝ)⁻¹ • (x+y)) := by
  let u := (2:ℝ)⁻¹ • (x+y)
  let v := (2:ℝ)⁻¹ • (x-y)
  have ex : u + v = x := by unfold u v; module
  have ey : u - v = y := by unfold u v; module
  have h₁ := hs u v
  rw [ex,ey] at h₁
  have h₂ : x i - y i = (2:ℝ) • v i := by simp only [v,Pi.smul_apply,Pi.sub_apply]; module
  have hH := zero_lt_one.trans_le (H_one M)
  refine le_trans ?_ h₁
  rw [h₂,norm_smul,Real.norm_of_nonneg (by norm_num),mul_pow,coeff,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have h₃ := mul_le_mul_of_nonneg_left (slice_point P v i) hc.le
  have h₄ := mul_le_mul_of_nonneg_right (min_le_left c 1) (sq_nonneg ‖v i‖)
  linarith only [h₃,h₄,mul_nonneg (mul_pos hc hH).le (gradSq_nonneg (extend P v))]

def factor (c : ℝ) := 4096 * Real.exp 1 ^ 2 / min c 1

lemma factor_pos (hc : 0 < c) : 0 < factor c := by unfold factor; positivity

lemma moment_eq (c : ℝ) (M : ℕ) : momentConst (coeff c M) = factor c * H M := by
  rw [momentConst,coeff,factor,div_div_eq_mul_div]; ring

/-- Applies also after deleting long bonds to missing sites. The free space
is the space of all displacements with zero extension on the complement. -/
theorem dirichlet_shift {E : ℝ} {δ : Field P → ℝ}
    (hc : 0 < c) (hA : 0 ≤ A)
    (hw : BondBound m n χ κ β ℓ A)
    (hT : Moments (Vibration.energy m n χ κ β ℓ M) (momentConst (coeff c M)))
    (hδ : Measurable δ)
    (hz : (∫⁻ u, ee (-(Vibration.energy m n χ κ β ℓ M u + δ (take P 0 u)))) ≤
      ee (Real.log (part (Vibration.energy m n χ κ β ℓ M)) + E))
    (hj : Continuous J) (h₀ : ∀ x, c * gradSq (extend P x) ≤ J x)
    (hs : ∀ x y, c * gradSq (extend P y) ≤ J (x+y) + J (x-y) - 2 * J x)
    (herr : ∀ x, Kper m n χ κ β ℓ M (extend P x) + δ x ≤ J x + face P n A x) :
    ∃ L : Field P →L[ℝ] ℝ,
      (∫⁻ x, ee (-(J x + L x))) ≤
        ee (count P * free m n χ κ β ℓ M +
          (10 * A * crossing P n + 5000 * count P / (M:ℝ)^2) * (factor c * H M) + E) := by
  obtain ⟨b,hb,hb'⟩ := slice_lower P hc h₀
  obtain ⟨L,hk,hl⟩ := tilted_moments hj hb hb' (coeff_pos hc M) (slice_gap P hc hs)
  let B := momentConst (coeff c M)
  have hB : 0 ≤ B := by
    unfold B
    rw [moment_eq]
    exact mul_nonneg (factor_pos hc).le (zero_le_one.trans (H_one M))
  let C := (6*A*crossing P n + mass M / 2 * count P) * B
  let D := 4*A*crossing P n * B
  have hx := ((face_mean P hk hB hA n).mul (by norm_num : (0:ℝ) ≤ 3)).add
    (pinned_mass_mean P hk)
  have hy := (total_mean hT).mul
    (show 0 ≤ 4*A*crossing P n from mul_nonneg (by positivity) (crossing_nonneg P n))
  have hm : Measurable (take P 0) := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  refine ⟨L, le_trans (compare_to P (C := C) (D := D) hT
    (hT.cont.measurable.add (hδ.comp hm)) hz L hk hl
    (hx.mono (le_of_eq (by unfold C B; ring))) (hy.mono (le_of_eq (by unfold D B; ring))) ?_) ?_⟩
  · intro x u
    have e (t) : take P 0 (paste P x u t) = x := by
      funext i; simp [take,paste,splice,i.2]
    change ∑ t, (Vibration.energy _ _ _ _ _ _ _ (paste P x u t) + δ (take P 0 (paste P x u t))) ≤ _
    simp only [e,sum_add_distrib,sum_const,card_univ,card_tor,nsmul_eq_mul,Nat.cast_pow]
    linarith only [splice_energy P hA hw x u,mul_le_mul_of_nonneg_left (herr x) (sq_nonneg (M:ℝ))]
  · apply ee_mono
    change count P * free m n χ κ β ℓ M + C + D + E ≤ _
    unfold C D B
    rw [moment_eq,mass]
    exact le_of_eq (by ring)

theorem dirichlet (hc : 0 < c) (hA : 0 ≤ A)
    (hw : BondBound m n χ κ β ℓ A)
    (hT : Moments (Vibration.energy m n χ κ β ℓ M) (momentConst (coeff c M)))
    (hj : Continuous J) (h₀ : ∀ x, c * gradSq (extend P x) ≤ J x)
    (hs : ∀ x y, c * gradSq (extend P y) ≤ J (x+y) + J (x-y) - 2 * J x)
    (herr : ∀ x, Kper m n χ κ β ℓ M (extend P x) ≤ J x + face P n A x) :
    ∃ L : Field P →L[ℝ] ℝ,
      (∫⁻ x, ee (-(J x + L x))) ≤
        ee (count P * free m n χ κ β ℓ M +
          (10 * A * crossing P n + 5000 * count P / (M:ℝ)^2) * (factor c * H M)) := by
  simpa only [add_zero] using dirichlet_shift P (δ := fun _ => 0) (E := 0) hc hA hw hT
    measurable_const (by simpa only [add_zero] using hT.integral.le) hj h₀ hs
    (fun x => by simpa only [add_zero] using herr x)

end LJ.Exp.Pinned
