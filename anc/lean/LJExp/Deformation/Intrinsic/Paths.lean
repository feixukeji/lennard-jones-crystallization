import LJExp.Deformation.Intrinsic

/-! # Intrinsic increments on arbitrary walks

Changing the initial spoke conjugates the unit step and rotates the two
displacement vectors together. No flatness is needed along a long walk.
-/

open Filter Set Finset
noncomputable section
namespace LJ.Exp.Deformation.Intrinsic
open LJ Vibration
open Labels (Stars Flag)
open LJ.Local (rp eu)

variable {I : Type} {P : I → Prop} {q : ℝ} {y : I → Plane}

lemma read_zero {u : I → Plane} {z : Flag I} (h : u z.1 = 0) : read u z = 0 := by
  apply norm_eq_zero.mp
  rw [read,Local.norm_rp,h,norm_zero]

lemma read_sub (u v : I → Plane) (z : Flag I) :
    read (u-v) z = read u z - read v z := Local.rp_sub _ _ _

lemma read_add (u v : I → Plane) (z : Flag I) :
    read (u+v) z = read u z + read v z := by
  have h := read_sub (u+v) v z
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

lemma step_add (s : Stars P q y) (u v : I → Plane) (z : Flag I) (a : Low.Site) :
    step s (u+v) z a = step s u z a + step s v z a := by
  simp only [step,read_add,add_sub_add_comm]

lemma step_sub (s : Stars P q y) (u v : I → Plane) (z : Flag I) (a : Low.Site) :
    step s (u-v) z a = step s u z a - step s v z a := by
  simp only [step,read_sub,sub_sub_sub_comm]

private lemma rp_add (i j : ℕ) (x : Plane) : rp (i+j) x = rp j (rp i x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,Local.rp,ih]; rfl

private lemma rp_mod (i j : Fin 6) (x : Plane) :
    rp ((i+j : Fin 6) : ℕ) x = rp j (rp i x) := by
  rw [← rp_add]
  rcases (show (i:ℕ)+j = ((i+j : Fin 6) : ℕ) ∨
      (i:ℕ)+j = ((i+j : Fin 6) : ℕ)+6 from (by
        revert i j; decide)) with h|h
  · rw [h]
  rw [h,show ((i+j : Fin 6) : ℕ)+6 = ((i+j : Fin 6) : ℕ)+3+3 by rfl,
    Local.rp_add_three,Local.rp_add_three,neg_neg]

lemma read_turn (u : I → Plane) (z : Flag I) (k : Fin 6) :
    read u (Labels.turn k z) = rp (-k : Fin 6).val (read u z) := by
  change rp (-(z.2+k) : Fin 6).val (u z.1) = _
  rw [neg_add,rp_mod]; rfl

lemma roll_turn (s : Stars P q y) (k : Fin 6) (z : Flag I) :
    Labels.turn k (Gap.roll s k z) = Gap.roll s 0 (Labels.turn k z) := by
  simp only [Gap.roll,Equiv.trans_apply,Labels.turn_turn,sub_add_cancel,add_zero,sub_zero]

lemma turn_step (s : Stars P q y) (u : I → Plane) (k : Fin 6) (z : Flag I) :
    ‖step s u z (eu k)‖ = ‖step s u (Labels.turn k z) (1,0)‖ := by
  change _ = ‖step s u (Labels.turn k z) (eu 0)‖
  rw [step,step,Gap.move_unit,Gap.move_unit,← roll_turn,read_turn,read_turn,
    ← Local.rp_sub,Local.norm_rp]

variable [Fintype I]

lemma gradient_nn (s : Stars P q y) (u : I → Plane) : 0 ≤ gradient s u :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma unit_total (s : Stars P q y) (u : I → Plane) (k : Fin 6) :
    ∑ z, ‖step s u z (eu k)‖^2 = gradient s u := by
  simp only [turn_step]
  exact Equiv.sum_comp (Labels.turn k) (fun z => ‖step s u z (1,0)‖^2)

lemma units (s : Stars P q y) (u : I → Plane) :
    ∑ z, Gap.unitSq (step s u z) = 6 * gradient s u := by
  unfold Gap.unitSq
  rw [sum_comm]
  simp [unit_total]

private lemma norm_step {t : ℝ} (ht : 0 ≤ t) (a b c : Plane) :
    t * ‖a-c‖^2 ≤ (t+1) * (t*‖a-b‖^2 + ‖b-c‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub a b c) 2
  linarith only [mul_le_mul_of_nonneg_left h ht,sq_nonneg (t*‖a-b‖ - ‖b-c‖)]

lemma walk_bound (s : Stars P q y) (u : I → Plane) (l : List (Fin 6)) :
    ∑ z, ‖read u (Gap.walk s l z) - read u z‖^2 ≤ (l.length : ℝ)^2 * gradient s u := by
  induction l with
  | nil => simp [Gap.walk]
  | cons k l ih =>
    have he : ∑ z, ‖read u (Gap.walk s (k::l) z) - read u (Gap.walk s l z)‖^2 =
        gradient s u := by
      have h := (Equiv.sum_comp (Gap.walk s l) (fun z => ‖step s u z (eu k)‖^2)).trans
        (unit_total s u k)
      simp only [step,Gap.move_unit] at h
      exact h
    by_cases hl : l = []
    · subst l
      simpa [Gap.walk] using he.le
    have hp : 0 < (l.length:ℝ) := by exact_mod_cast List.length_pos_iff.mpr hl
    have hh := sum_le_sum (s := univ) fun z _ => norm_step hp.le
      (read u (Gap.walk s (k::l) z)) (read u (Gap.walk s l z)) (read u z)
    rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,he] at hh
    rw [List.length_cons,Nat.cast_succ]
    apply le_of_mul_le_mul_left _ hp
    linarith only [hh,mul_le_mul_of_nonneg_left ih (show 0 ≤ (l.length:ℝ)+1 by positivity)]

lemma path_length (v : Low.Site) : ((Gap.path v).length:ℝ) ≤ 2 * ‖triPoint 1 v‖ := by
  have h := Local.hd_le_norm_ev v
  rw [Gap.ev_len] at h
  have he : 1 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  refine (Nat.cast_le.mpr (Gap.path_len v)).trans ?_
  apply le_of_mul_le_mul_right _ aLJ_pos
  linarith only [h,mul_le_mul_of_nonneg_right he
    (mul_nonneg aLJ_pos.le (Nat.cast_nonneg (Local.hd v)))]

theorem path_bound {I : Type} [Fintype I] {y : I → Plane} {P : I → Prop} {q : ℝ}
    (s : Stars P q y) (u : I → Plane) (v : NZ) :
    ∑ z, ‖step s u z v.1‖^2 ≤ 4 * Vibration.rad v ^ 2 * gradient s u := by
  refine (walk_bound s u (Gap.path v.1)).trans (mul_le_mul_of_nonneg_right ?_ (gradient_nn s u))
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (path_length v.1) 2).trans_eq
    (by unfold Vibration.rad; ring)

end LJ.Exp.Deformation.Intrinsic
