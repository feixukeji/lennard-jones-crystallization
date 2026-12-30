import LJExp.Finite.Exact.Restrict
import LJExp.Finite.Exact.Translate
import LJExp.Transport.Restriction

/-!
# Two cutoffs on the zero extension

The first cutoff controls the two basis differences, including transitions
to zero outside the piece. The second controls individual displacements
and hence also both differences. Both estimates hold at every tilt.
-/

open MeasureTheory hiding extend
open Set Filter
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ Vibration Pinned Transport

variable {M : ℕ} [NeZero M] (P : Tor M → Prop) [DecidablePred P]
  {m n κ β ℓ c r A : ℝ} {χ : ℝ → ℝ}

def observe (short : Bool) (i : Tor M) (a : Bool) (x : Field P) : Plane :=
  if short then extend P x i else extend P x (i + axis a) - extend P x i

def window (short : Bool) (r : ℝ) :=
  {x : Field P | ∀ i a, ‖observe P short i a x‖ ≤ 2*r}

def penalty (short : Bool) (c : ℝ) (M : ℕ) :=
  if short then coeff c M else c/4

lemma observable (short : Bool) (i : Tor M) (a : Bool) :
    ∃ L : Field P →L[ℝ] Plane, ∀ x, L x = observe P short i a x := by
  let T := LinearMap.toContinuousLinearMap (show Field P →ₗ[ℝ] (Tor M → Plane) from
    { toFun := extend P
      map_add' := extend_add P
      map_smul' := by
        intro t x
        funext j
        by_cases h : P j <;> simp [extend, splice,h] })
  let f := fun j => (ContinuousLinearMap.proj j).comp T
  cases short
  · exact ⟨f (i + axis a) - f i, fun _ => rfl⟩
  · exact ⟨f i, fun _ => rfl⟩

lemma window_measurable (short : Bool) (r : ℝ) : MeasurableSet (window P short r) := by
  simp only [window, ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun a => ?_
  obtain ⟨L,hL⟩ := observable P short i a
  simp only [← hL]
  exact measurableSet_le L.continuous.norm.measurable measurable_const

lemma window_good {x : Field P} {short : Bool} (hr : 0 ≤ r) (hx : x ∈ window P short r) :
    extend P x ∈ goodSet M (4*r) := by
  intro i a
  cases short
  · exact (hx i a).trans (by linarith)
  · refine (norm_sub_le _ _).trans ?_
    have h (j) : ‖extend P x j‖ ≤ 2*r := hx j true
    linarith [h i, h (i+axis a)]

variable {J : Field P → ℝ} [Nonempty (Subtype (outside P))]

lemma observation_gap (hc : 0 < c)
    (hs : ∀ x y, c * gradSq (extend P y) ≤ J (x+y) + J (x-y) - 2 * J x)
    (short : Bool) (i : Tor M) (a : Bool) (x y : Field P) :
    penalty short c M * ‖observe P short i a x - observe P short i a y‖ ^ 2 ≤
      J x + J y - 2 * J ((2:ℝ)⁻¹ • (x+y)) := by
  let u := (2:ℝ)⁻¹ • (x+y)
  let v := (2:ℝ)⁻¹ • (x-y)
  have ex : u + v = x := by unfold u v; module
  have ey : u - v = y := by unfold u v; module
  have h := hs u v
  rw [ex,ey] at h
  cases short
  · have he : observe P false i a x - observe P false i a y =
        (2:ℝ) • (extend P v (i+axis a) - extend P v i) := by
      obtain ⟨L,hL⟩ := observable P false i a
      rw [← hL,← hL,← map_sub,show x-y = (2:ℝ) • v by unfold v; module,map_smul,hL]
      rfl
    rw [he,norm_smul,Real.norm_of_nonneg (by norm_num),mul_pow]
    refine le_trans ?_ h
    change c/4 * _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left (edge_le (extend P v) i a) hc.le]
  · by_cases hi : P i
    · simpa only [observe,penalty,ite_true,extend_in P _ i hi] using slice_gap P hc hs ⟨i,hi⟩ x y
    · simp only [observe,ite_true,extend_out P _ i hi,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,zero_pow,mul_zero]
      exact (mul_nonneg hc.le (gradSq_nonneg _)).trans h

private lemma union_bound {E T : Type} [MeasurableSpace E] [Fintype T] {ν : Measure E}
    {w : E → ℝ} (hi : Integrable w ν) (hp : ∀ x, 0 ≤ w x) (F : T → Set E)
    {S : Set E} (hs : S ⊆ ⋃ j, F j) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ j, ∫ x in F j, w x ∂ν ≤ D) :
    ∫ x in S, w x ∂ν ≤ Fintype.card T * D := by
  have e (s : Set E) := ofReal_integral_eq_lintegral_ofReal
    (hi.integrableOn (s := s)) (ae_of_all _ hp)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),e,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine ((lintegral_mono_set hs).trans (lintegral_iUnion_le F _)).trans ?_
  rw [tsum_fintype]
  exact Finset.sum_le_sum fun j _ => by rw [← e]; exact ENNReal.ofReal_le_ofReal (h j)

lemma window_loss (hJ : Continuous J) (hi : ∀ D, Integrable (tilt J D))
    (hc : 0 < c) (hs : ∀ x y, c * gradSq (extend P y) ≤ J (x+y) + J (x-y) - 2 * J x)
    (short : Bool) (hr : 0 ≤ r)
    (hsize : 32 * (M:ℝ)^2 * Real.exp (-penalty short c M * r^2) ≤ 1/4)
    (B) (hb : Balanced J B) :
    ∫ x in (window P short r)ᶜ, tilt J B x ≤ 1/4 * ∫ x, tilt J B x := by
  let T := Tor M × Bool × Fin 2 × Bool
  let F := fun z : T => {x | r ≤ (if z.2.2.2 then (observe P short z.1 z.2.1 x) z.2.2.1
    else -(observe P short z.1 z.2.1 x) z.2.2.1)}
  have hsub : (window P short r)ᶜ ⊆ ⋃ z, F z := by
    intro x hx
    by_contra he
    apply hx
    intro i a
    apply Local.norm_le_of_coord
    intro j
    have h₁ : observe P short i a x j < r :=
      lt_of_not_ge fun h => he (mem_iUnion.mpr ⟨(i,a,j,true),h⟩)
    have h₂ : -observe P short i a x j < r :=
      lt_of_not_ge fun h => he (mem_iUnion.mpr ⟨(i,a,j,false),h⟩)
    exact abs_le.mpr ⟨by linarith,h₁.le⟩
  have hpos : 0 ≤ ∫ x, tilt J B x := integral_nonneg fun _ => (Real.exp_pos _).le
  have hc' : 0 < penalty short c M := by
    unfold penalty; split; exact coeff_pos hc M; positivity
  refine le_trans (union_bound (hi B) (fun _ => (Real.exp_pos _).le) F hsub
    (D := 4 * Real.exp (-penalty short c M * r^2) * ∫ x, tilt J B x) (by positivity) ?_) ?_
  · rintro ⟨i,a,j,s⟩
    obtain ⟨L,hL⟩ := observable P short i a
    let D := (EuclideanSpace.proj j).comp L
    let E := if s then D else -D
    have he (x) : E x = if s then observe P short i a x j else -observe P short i a x j := by
      rw [← hL]; cases s <;> rfl
    have h₁ : F (i,a,j,s) = {x | r ≤ E x} := by ext; simp [F, he]
    rw [h₁]
    refine balanced_tail hJ hi hb E hc' hr fun x y =>
      le_trans ?_ (observation_gap P hc hs short i a x y)
    refine mul_le_mul_of_nonneg_left ?_ hc'.le
    have h₂ := pow_le_pow_left₀ (norm_nonneg _)
      (PiLp.norm_apply_le (observe P short i a x - observe P short i a y) j) 2
    rw [Real.norm_eq_abs,sq_abs,PiLp.sub_apply] at h₂
    rw [he,he]
    cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith
  · have hT : (Fintype.card T:ℝ) = 8 * (M:ℝ)^2 := by simp [T,Tor,ZMod.card]; ring
    rw [hT]
    linarith only [mul_le_mul_of_nonneg_right hsize hpos]

omit [Nonempty (Subtype (outside P))] in
private lemma face_nonneg (n : ℝ) (hA : 0 ≤ A) (x : Field P) : 0 ≤ face P n A x :=
  Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (mul_nonneg hA (wt_pos n v).le) (jump_nonneg P _ _)) (by positivity)

omit [Nonempty (Subtype (outside P))] in
private lemma face_second (n A : ℝ) (x y : Field P) :
    face P n A (x+y) + face P n A (x-y) - 2*face P n A x = 2*face P n A y := by
  simp only [face,extend_add,extend_sub,Pi.add_apply,Pi.sub_apply,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
  let j := i+offset M v.1
  let a := A * Vibration.wt n v * jump P i j
  have h (k) := congrArg (a * ·) (parallelogram_law_with_norm ℝ (extend P x k) (extend P y k))
  have h₁ := h i
  have h₂ := h j
  unfold a j at h₁ h₂
  linarith only [h₁,h₂]

omit [Nonempty (Subtype (outside P))] in
lemma cut_le (hA : 0 ≤ A) (hw : BondBound m n χ κ β ℓ A) (x : Field P) :
    cutEnergy m n χ κ β ℓ P (holes P P) x ≤
      Kper m n χ κ β ℓ M (extend P x) + face P n A x := by
  rw [cutEnergy,sub_eq_add_neg]
  apply add_le_add_right
  unfold deleted face
  simp only [Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun i _ => ?_
  have h₀ := mul_nonneg hA (wt_pos n v).le
  split_ifs with hi
  · rw [jump,ite_eq_right hi.1]
    have h₁ := (neg_le_abs _).trans (hw v (diff (extend P x) v.1 i))
    have h₂ := mul_le_mul_of_nonneg_left
      (norm_sq_sub_le (extend P x (i+offset M v.1)) (extend P x i)) h₀
    unfold diff at h₁ ⊢
    linarith only [h₁,h₂]
  · rw [mul_zero,neg_zero]
    exact mul_nonneg (mul_nonneg h₀ (jump_nonneg P _ _)) (by positivity)

/-- Pay for the missing bonds by a convex quadratic boundary term. This
allows even a one-site piece with every site mobile. -/
theorem torus_trial [Nonempty (Subtype P)]
    (hA : 0 ≤ A) (hw : BondBound m n χ κ β ℓ A)
    (hc : 0 < c) (hK : Continuous (Kper m n χ κ β ℓ M))
    (h₀ : ∀ u, c * gradSq u ≤ Kper m n χ κ β ℓ M u)
    (hs : ∀ u v : Tor M → Plane, c * gradSq v ≤
      Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u)
    (short : Bool) (hr : 0 ≤ r)
    (hsize : 32 * (M:ℝ)^2 * Real.exp (-penalty short c M * r^2) ≤ 1/4)
    (L : Field P →L[ℝ] ℝ) :
    ee (count P * free m n χ κ β ℓ M - 6 * A * crossing P n * (factor c * Pinned.H M) - 1) ≤
      ∫⁻ x in window P short r, ee (-(cutEnergy m n χ κ β ℓ P (holes P P) x + L x)) := by
  let J := fun x => Kper m n χ κ β ℓ M (extend P x) + face P n A x
  have hj : Continuous J := by
    refine (hK.comp (extend_cont P)).add ?_
    have := extend_cont P
    unfold face
    fun_prop
  have hs' : ∀ x y, c * gradSq (extend P y) ≤ J (x+y) + J (x-y) - 2 * J x := by
    intro x y; unfold J; rw [extend_add, extend_sub]
    linarith only [hs (extend P x) (extend P y),face_second P n A x y,face_nonneg P n hA y]
  obtain ⟨b,hb,h⟩ := slice_lower P (J := J) hc fun x =>
    (h₀ _).trans (le_add_of_nonneg_right (face_nonneg P n hA x))
  have hT := torus_moments hc hs hK fun u => (mul_nonneg hc.le (gradSq_nonneg _)).trans (h₀ u)
  refine le_trans (restrict_tilts hj hb h (window_measurable P short r) ?_
    (window_loss P hj (tilt_int hj hb h) hc hs' short hr hsize) L)
    (lintegral_mono fun x => ee_mono (neg_le_neg (add_le_add (cut_le P hA hw x) le_rfl)))
  intro D
  have he : (fun x => cutEnergy m n χ κ β ℓ P (holes P (fun _ => True)) x + face P n A x) = J := by
    funext x
    simp [cutEnergy,deleted,holes,J]
  rw [← he, ← moment_eq]
  exact translate_lower P (fun _ => True) (fun _ _ => trivial) hA hw hT (he.symm ▸ hj) D

end LJ.Exp.Finite.Exact
