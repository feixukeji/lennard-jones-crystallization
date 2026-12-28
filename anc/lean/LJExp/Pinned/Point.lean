import LJExp.Pinned.Layers
import LJExp.Vibration.Blocks

/-! # Logarithmic point evaluation, with one pin or with a mass -/

open Finset
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration

variable {M : ℕ} [NeZero M]

private def diag (u : Tor M → Plane) (a : ZMod M) :=
  (M : ℝ)⁻¹ • ∑ j : ZMod M, u (j,a-j)

private lemma last (u : Tor M → Plane) (i : Tor M) :
    layer u i (M-1) = diag u (i.1 + i.2 + ((M-1 : ℕ) : ZMod M)) := by
  have h : M - 1 + 1 = M := Nat.sub_add_cancel NeZero.one_le
  rw [layer, ← Nat.cast_succ, Nat.succ_eq_add_one, h, diag, ← Fin.sum_univ_eq_sum_range]
  apply congrArg ((M : ℝ)⁻¹ • · : Plane → Plane)
  let e := (valFin M).symm.trans (Equiv.addLeft i.1)
  refine Fintype.sum_equiv e (fun j => u (pt i (M-1) j.val))
    (fun j => u (j,i.1 + i.2 + ((M-1 : ℕ) : ZMod M) - j)) ?_
  intro j
  apply congrArg u
  have he : e j = i.1 + j.val := rfl
  rw [he]
  ext <;> simp [pt]
  abel

private lemma diag_bound (u : Tor M → Plane) (a b : ZMod M) :
    ‖diag u b - diag u a‖ ^ 2 ≤ gradSq u := by
  let d := (b-a).val
  have hd : d ≤ M := (b-a).val_lt.le
  have he (j : ZMod M) : u (j,b-j) - u (j,a-j) =
      ∑ k ∈ range d, diff u (0,1) (j,a-j+k) := by
    have h := sum_range_sub (fun k => u (j,a-j+(k : ZMod M))) d
    have e : a-j+(d : ZMod M) = b-j := by
      unfold d; rw [ZMod.natCast_zmod_val]; abel
    simpa [e, diff, offset, add_assoc] using h.symm
  have h₁ (j : ZMod M) :
      ‖u (j,b-j) - u (j,a-j)‖ ^ 2 ≤ (M : ℝ) * ∑ k : ZMod M, ‖diff u (0,1) (j,k)‖ ^ 2 := by
    rw [he]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (sq_sum_le_card_mul_sum_sq.trans ?_)
    rw [card_range]
    refine mul_le_mul (Nat.cast_le.mpr hd) ?_ (by positivity) (by positivity)
    refine (sum_le_sum_of_subset_of_nonneg (range_mono hd) (fun _ _ _ => sq_nonneg _)).trans_eq ?_
    rw [← Fin.sum_univ_eq_sum_range]
    exact Equiv.sum_comp ((valFin M).symm.trans (Equiv.addLeft (a-j)))
      (fun k => ‖diff u (0,1) (j,k)‖ ^ 2)
  have hM : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  rw [diag, diag, ← smul_sub, ← sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans ?_)
  rw [card_univ, ZMod.card, pow_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun j _ => h₁ j).trans ?_) hM.le
  rw [← mul_sum, gradSq, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hM.le

/-- The squared dual norm of every point difference is logarithmic. -/
theorem point_diff (u : Tor M → Plane) (i j : Tor M) :
    ‖u i - u j‖ ^ 2 ≤ 16 * H M * gradSq u := by
  let a := layer u i (M-1)
  let b := layer u j (M-1)
  have h₁ : ‖a-b‖ ^ 2 ≤ gradSq u := by
    unfold a b; rw [last, last]; exact diag_bound _ _ _
  have h₄ := norm_sq_sub_le (a-u i) (a-b)
  have h₅ := norm_sq_sub_le (b-u j) ((a-u i)-(a-b))
  rw [show b-u j-((a-u i)-(a-b)) = u i-u j by abel] at h₅
  have h₆ : ‖a-u i‖ ^ 2 ≤ H M * (2 * gradSq u) := spread _ _
  have h₇ : ‖b-u j‖ ^ 2 ≤ H M * (2 * gradSq u) := spread _ _
  linarith only [h₁,h₄,h₅,h₆,h₇,mul_le_mul_of_nonneg_right (H_one M) (gradSq_nonneg u)]

theorem pinned_point {u : Tor M → Plane} {p : Tor M} (hp : u p = 0) (i : Tor M) :
    ‖u i‖ ^ 2 ≤ 16 * H M * gradSq u := by simpa [hp] using point_diff u i p

theorem massive_point (u : Tor M → Plane) (i : Tor M) :
    ‖u i‖ ^ 2 ≤ 32 * H M * (gradSq u + massSq u / (M : ℝ) ^ 2) := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have h (j : Tor M) : ‖u i‖ ^ 2 ≤ 2 * (16 * H M * gradSq u + ‖u j‖ ^ 2) := by
    have he := norm_sq_sum_le (u i-u j) (u j)
    rw [sub_add_cancel] at he
    linarith only [he,point_diff u i j]
  have he := sum_le_sum (s := univ) fun j _ => h j
  rw [← mul_sum, sum_add_distrib, sum_const, sum_const, card_univ,
    Fintype.card_prod, ZMod.card, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul] at he
  apply le_of_mul_le_mul_left _ (show 0 < (M : ℝ) ^ 2 by positivity)
  have hx := mul_le_mul_of_nonneg_right (H_one M) (massSq_nonneg u)
  rw [mul_left_comm _ (32 * H M), mul_add ((M : ℝ)^2), mul_div_cancel₀ _ (by positivity)]
  unfold massSq at *
  linarith only [he,hx,sum_nonneg (s := univ) (fun j _ => sq_nonneg ‖u j‖)]

end LJ.Exp.Pinned
