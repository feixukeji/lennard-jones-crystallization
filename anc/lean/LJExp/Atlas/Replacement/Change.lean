import LJExp.Atlas.Replacement.Angular

/-! # Change of the first variation on a common square -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Replacement
open LJ Deformation Vibration
open LJ.Low (Site)
open Labels (Flag Stars)

variable {I : Type} {P K : I → Prop} {q n ℓ A B : ℝ} {W : Plane → Plane → ℝ} {L : Response}
  {y : I → Plane} (s : Stars P q y)

lemma delta_le (hl : 0 < ℓ) (z : Flag I) (v : NZ) : delta s ℓ z v ≤ 5*ℓ := by
  rw [delta,changeBase_norm s hl,div_le_iff₀ (rad_pos v)]
  have h : ‖shiftError s z (Gap.path v.1)‖ ≤ 5*Vibration.rad v := by
    rw [shiftError,Gap.path_end]
    refine (norm_sub_le _ _).trans ?_
    rw [vector_norm,coord,Six.norm_toC]
    change length y z.1 (target s z v) + Vibration.rad v ≤ _
    linarith only [target_le s z v]
  exact (mul_le_mul_of_nonneg_left h hl.le).trans_eq (by ring)

lemma angle_le (z : Flag I) (v : NZ) : angle s z v ≤ 2 := by
  unfold angle rotationError
  rw [turn_norm]
  exact (norm_sub_le _ _).trans (by rw [frame_unit,frame_unit]; norm_num)

lemma work_size (hl : 0 < ℓ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : Expansion W n ℓ A L) (hf : Forces W n ℓ B) (z : Flag I) (v : NZ) (a b : Plane) :
    |work s W ℓ L z v a b| ≤
      (10*A*ℓ+4*B)*Vibration.wt n v*(‖a‖^2+‖b‖^2) := by
  have hw := wt_pos n v
  have h₁ : ‖b-a‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by rw [norm_sub_rev]; exact norm_sq_sub_le _ _
  have h₂ : ‖b-a‖*‖b‖ ≤ 2*(‖a‖^2+‖b‖^2) := by
    linarith only [h₁,sq_nonneg (‖b-a‖-‖b‖),sq_nonneg ‖a‖,sq_nonneg ‖b‖]
  have ha' := (h.bound hl v (changeBase s ℓ z v) (b-a)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (delta_le s hl z v)
      (by positivity : 0 ≤ A*Vibration.wt n v)) h₁ (sq_nonneg _) (by positivity))
  have hb' := (fderiv ℝ (W (triPoint ℓ v.1)) (b-a)).le_of_opNorm_le
    (hf.growth hb v _) (twist s z v b)
  rw [Real.norm_eq_abs,twist_norm] at hb'
  have hb'' := hb'.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (angle_le s z v) (norm_nonneg b)) (by positivity))
  rw [work]
  refine (abs_add_le _ _).trans ((add_le_add ha' hb'').trans ?_)
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ B*Vibration.wt n v by positivity)]

lemma work_change (K : I → Prop) (hl : 0 < ℓ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : Expansion W n ℓ A L) (hf : Forces W n ℓ B) (z : Flag I) (v : NZ)
    (a b c d : Plane) :
    let x := b-a
    let y := d-c
    let w := Vibration.wt n v
    let f := W (triPoint ℓ v.1)
    |work s W ℓ L z v a b - work s W ℓ L z v c d -
      fderiv ℝ f y (twist s z v (b-d))| ≤
      (2*A+B)*w*cost s K ℓ z v*(‖a‖^2+‖b‖^2) +
      (A*(1+5*ℓ)+B)*w*‖x-y‖^2 := by
  intro x y w f
  let r := delta s ℓ z v
  let p := angle s z v
  have hw : 0 < w := wt_pos _ _
  have h₁ : |L v x (changeBase s ℓ z v)-L v y (changeBase s ℓ z v)| ≤
      A*w*r*(‖x‖+‖x-y‖)*‖x-y‖ := h.diff hl v _ x y
  have h₂ := (fderiv ℝ f x-fderiv ℝ f y).le_of_opNorm_le
    (force_lip (hf v).1 (mul_nonneg hb hw.le) (hf v).2.2 y x) (twist s z v b)
  rw [Real.norm_eq_abs,sub_apply,twist_norm] at h₂
  let S := ‖a‖^2+‖b‖^2
  have hS : 0 ≤ S := by unfold S; positivity
  have hr : r^2 ≤ cost s K ℓ z v := by
    rw [cost]; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _))
      (by split <;> norm_num)
  have hp : p^2 ≤ cost s K ℓ z v := by
    rw [cost]; exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _))
      (by split <;> norm_num)
  have h₃ : r*(‖x‖+‖x-y‖)*‖x-y‖ ≤ 2*cost s K ℓ z v*S + (1+5*ℓ)*‖x-y‖^2 := by
    have hx : ‖x‖^2 ≤ 2*S := by unfold x S; rw [norm_sub_rev]; exact norm_sq_sub_le _ _
    have he : r ≤ 5*ℓ := delta_le s hl z v
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ‖x-y‖),
      mul_le_mul_of_nonneg_right hr hS,mul_le_mul_of_nonneg_left hx (sq_nonneg r),
      sq_nonneg (r*‖x‖-‖x-y‖),sq_nonneg (r*‖x‖+‖x-y‖)]
  have h₄ : ‖x-y‖*(p*‖b‖) ≤ cost s K ℓ z v*S + ‖x-y‖^2 := by
    linarith only [mul_le_mul_of_nonneg_right hp hS,
      mul_le_mul_of_nonneg_left (show ‖b‖^2 ≤ S from le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg p),
      sq_nonneg (p*‖b‖-‖x-y‖),sq_nonneg (p*‖b‖+‖x-y‖)]
  have eq : work s W ℓ L z v a b-work s W ℓ L z v c d-fderiv ℝ f y (twist s z v (b-d)) =
      (L v x (changeBase s ℓ z v)-L v y (changeBase s ℓ z v)) +
      (fderiv ℝ f x (twist s z v b)-fderiv ℝ f y (twist s z v b)) := by
    simp only [work,f,x,y,map_sub]; ring
  rw [eq]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  change _ + B*w*‖x-y‖*(p*‖b‖) ≤ (2*A+B)*w*cost s K ℓ z v*S + _
  linarith only [mul_le_mul_of_nonneg_left h₃ (mul_nonneg ha hw.le),
    mul_le_mul_of_nonneg_left h₄ (mul_nonneg hb hw.le)]

variable (z : Flag I) {M N j : ℕ} [NeZero M] [NeZero N]

def testWork (W : Plane → Plane → ℝ) (ℓ : ℝ) (L : Response) (S : Finset (Site × NZ))
    (X : Site → Plane) :=
  ∑ i ∈ S, work s W ℓ L (Gap.move s i.1 z) i.2 (X i.1) (X (i.1+i.2.1))

def penalty (K : I → Prop) (n ℓ : ℝ) (S : Finset (Site × NZ)) (X : Site → Plane) :=
  ∑ i ∈ S, Vibration.wt n i.2 * localCost s z K ℓ i * (‖X i.1‖^2+‖X (i.1+i.2.1)‖^2)

omit [NeZero M] in
theorem patch_change (K : I → Prop) (hn : 2 < n) (hl : 0 < ℓ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : Expansion W n ℓ A L) (hf : Forces W n ℓ B) (hm : N = 4*j)
    {S : Finset (Site × NZ)} (hs : inside M j S) (X : Site → Plane) (u : Tor M → Plane) :
    let Y := Pressure.periodic M u
    |testWork s z W ℓ L S X - testWork s z W ℓ L S Y - angular s z W ℓ S u (X-Y)| ≤
      (2*A+B)*penalty s z K n ℓ S X +
        (A*(1+5*ℓ)+B)*(weightSum n*(16*Pressure.G (Gap.box j) (X-Y))) := by
  intro Y
  have he := fold_increments hn hm (X-Y) S hs
  refine le_trans (b := (2*A+B)*penalty s z K n ℓ S X +
      (A*(1+5*ℓ)+B)*(∑ i ∈ S, Vibration.wt n i.2*
        ‖(X-Y) (i.1+i.2.1)-(X-Y) i.1‖^2)) ?_
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity)))
  rw [testWork,testWork,angular,penalty,← sum_sub_distrib,← sum_sub_distrib,mul_sum,mul_sum,
    ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have e : diff u i.2.1 (offset M i.1) = Y (i.1+i.2.1)-Y i.1 := by
    simp only [Y,Pressure.periodic,offset_add,diff]
  rw [torque,e,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm (X _) (Y _)]
  refine (work_change s K hl ha hb h hf (Gap.move s i.1 z) i.2
    (X i.1) (X (i.1+i.2.1)) (Y i.1) (Y (i.1+i.2.1))).trans_eq ?_
  simp only [localCost,mul_assoc]

end LJ.Exp.Atlas.Replacement
