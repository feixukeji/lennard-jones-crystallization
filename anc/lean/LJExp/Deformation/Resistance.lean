import LJExp.Deformation.Physical

/-! # Point differences at their own length scale

Compare two translated segments of each length up to the distance
between the observations. The total over the triangle of segments is
controlled by one Fourier multiplier. There is no term in the diameter
of the whole configuration.
-/

open Finset
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration
variable {M R : ℕ} [NeZero M] [NeZero R]

omit [NeZero M] in
lemma diagonal_sq (u : Tor M → Plane) (i j : Tor M) (r : ℕ) :
    ((r:ℝ)+1) * ‖layer u j r - layer u i r‖^2 ≤
      ∑ k ∈ range (r+1), ‖u (pt j r k)-u (pt i r k)‖^2 := by
  have h := (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le (range (r+1)) (fun k => u (pt j r k) - u (pt i r k))) 2).trans
    sq_sum_le_card_mul_sum_sq
  rw [card_range,Nat.cast_succ] at h
  rw [layer,layer,← smul_sub,← sum_sub_distrib,norm_smul,Real.norm_of_nonneg (by positivity),
    mul_pow,inv_pow]
  field_simp
  exact h

lemma offset_sq (u : Tor M → Plane) (v : NZ) :
    ∑ i, ‖diff u v.1 i‖^2 ≤ 4 * Vibration.rad v ^ 2 * gradSq u := by
  have h := offset_weight 0 u v
  simp only [Vibration.wt,neg_zero,Real.rpow_zero,one_div,← mul_sum,mul_one] at h
  have := rad_pos v
  rw [inv_mul_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by ring)

omit [NeZero R] in
private lemma local_sum (u : Tor M → Plane) (i : Tor M) (v : NZ) (hr : R ≤ M) :
    ∑ r ∈ range R, ∑ k ∈ range (r+1),
      ‖diff u v.1 (pt i r k)‖^2 ≤ 4 * Vibration.rad v ^ 2 * gradSq u := by
  let f := fun j => ‖diff u v.1 j‖^2
  have h : ∑ r ∈ range M, ∑ k ∈ range M, f (pt i r k) = ∑ j, f j := by
    rw [← sum_product (f := fun a : ℕ × ℕ => f (pt i a.1 a.2))]
    refine sum_bij (fun a _ => pt i a.1 a.2) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨r,k⟩ hr ⟨s,l⟩ hs e
      obtain ⟨hr,hk⟩ := mem_product.mp hr
      obtain ⟨hs,hl⟩ := mem_product.mp hs
      have e₁ := add_left_cancel (show pt i r k = pt i s l from e)
      have a : (k:ZMod M) = l := congrArg Prod.fst e₁
      have b : (r:ZMod M)-k = (s:ZMod M)-l := congrArg Prod.snd e₁
      rw [a] at b
      exact Prod.ext (by simpa [ZMod.val_natCast_of_lt (mem_range.mp hr),
        ZMod.val_natCast_of_lt (mem_range.mp hs)] using congrArg ZMod.val (sub_left_inj.mp b))
        (by simpa [ZMod.val_natCast_of_lt (mem_range.mp hk),
          ZMod.val_natCast_of_lt (mem_range.mp hl)] using congrArg ZMod.val a)
    · intro j _
      let a := j-i
      refine ⟨((a.1+a.2).val,a.1.val),mem_product.mpr
        ⟨mem_range.mpr (ZMod.val_lt _),mem_range.mpr (ZMod.val_lt _)⟩,?_⟩
      simp only [pt,ZMod.natCast_zmod_val,add_sub_cancel_left,Prod.mk.eta,a,add_sub_cancel]
  refine le_trans ?_ (offset_sq u v)
  change _ ≤ ∑ j, f j
  rw [← h]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hr)
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  exact sum_le_sum fun r h' => sum_le_sum_of_subset_of_nonneg
    (range_mono (le_trans (mem_range.mp h') hr)) (fun _ _ _ => sq_nonneg _)

lemma point_offset (u : Tor M → Plane) (i : Tor M) (v : NZ) (hr : R ≤ M)
    (hv : Vibration.rad v ≤ R) :
    ‖diff u v.1 i‖^2 ≤ 64 * H R * gradSq u := by
  let j := i+offset M v.1
  have t (r) (hr' : r ∈ range R) :
      ((r:ℝ)+1) * (‖diff u v.1 i‖^2 - 16 * H R * gradSq u) ≤
      4 * ∑ k ∈ range (r+1), ‖diff u v.1 (pt i r k)‖^2 := by
    have hR : r+1 ≤ R := mem_range.mp hr'
    have spread' (s : Tor M) : ‖layer u s r-u s‖^2 ≤ H R * (2 * gradSq u) := by
      have hh := spread_to u s (hR.trans hr)
      rw [Nat.add_sub_cancel] at hh
      refine hh.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by norm_num) (gradSq_nonneg _)))
      exact add_le_add le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast hR))
    have a := norm_sq_sub_le (layer u j r - u j) (layer u j r - layer u i r)
    have b := norm_sq_sub_le (layer u i r - u i)
      ((layer u j r - u j) - (layer u j r - layer u i r))
    rw [show layer u i r - u i - (layer u j r - u j - (layer u j r - layer u i r)) =
      diff u v.1 i by change _ = u j-u i; abel] at b
    have h₁ : ‖diff u v.1 i‖^2 - 16 * H R * gradSq u ≤ 4 * ‖layer u j r-layer u i r‖^2 := by
      linarith only [a,b,spread' i,spread' j,mul_nonneg (zero_le_one.trans (H_one R)) (gradSq_nonneg u)]
    have h₂ := diagonal_sq u i j r
    have e (k) : pt j r k = pt i r k + offset M v.1 := by unfold pt j; abel
    simp only [e] at h₂
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ r+1)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h₂ (by norm_num))
  have h := sum_le_sum t
  rw [← sum_mul,← mul_sum] at h
  have hsum (N : ℕ) : ∑ r ∈ range N, ((r:ℝ)+1) = N*((N:ℝ)+1)/2 := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  rw [hsum] at h
  have h₁ := local_sum u i v hr
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rad_pos v).le hv 2)
    (gradSq_nonneg u)
  have h₃ := mul_le_mul_of_nonneg_right (H_one R) (gradSq_nonneg u)
  have hR : 0 < (R:ℝ) := by exact_mod_cast NeZero.pos R
  apply le_of_mul_le_mul_left _ (show 0 < (R:ℝ)*((R:ℝ)+1) by positivity)
  linarith only [h,h₁,h₂,mul_le_mul_of_nonneg_left h₃ (sq_nonneg (R:ℝ)),
    mul_nonneg (show 0 ≤ (R:ℝ) * H R by have := H_one R; exact mul_nonneg hR.le (by linarith))
      (gradSq_nonneg u),mul_nonneg (sq_nonneg (R:ℝ)) (gradSq_nonneg u)]

end LJ.Exp.Pinned

namespace LJ.Exp.Deformation
open LJ Vibration

theorem pair_resistance {I : Type} [Fintype I] {K : I → Prop} {y u : I → Plane}
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (h : Buffered K y) (hu : Labels.Locked K u) (i j : I) :
    ‖u j-u i‖^2 ≤ (128*overlap) * (1 + Real.log (1+200*length y i j)) * shortSq y u := by
  let _ : Nonempty I := ⟨i⟩
  have hd : 0 ≤ length y i j := div_nonneg (norm_nonneg _) aLJ_pos.le
  have hl : 0 ≤ Real.log (1+200*length y i j) := Real.log_nonneg (by linarith)
  have h₀ := shortSq_nn y u
  have h₁ := overlap_nonneg
  by_cases e : j = i
  · rw [e,sub_self,norm_zero]
    subst j; norm_num; positivity
  let v : NZ := ⟨approx y j-approx y i,sub_ne_zero.mpr ((approx_injective hs).ne e)⟩
  let R := ⌈Vibration.rad v⌉₊
  have hp := rad_pos v
  have hR : Vibration.rad v ≤ R := Nat.le_ceil _
  have hr : (0:ℝ) < R := hp.trans_le hR
  let _ : NeZero R := ⟨by exact_mod_cast hr.ne'⟩
  obtain ⟨M,hM,hm⟩ := exists_room y
  let _ : NeZero M := ⟨hM.ne'⟩
  have hrm : R ≤ M := Nat.ceil_le.mpr ((hm.dist (approx_mem y j) (approx_mem y i)).trans
    (by linarith [Nat.cast_nonneg (α := ℝ) M]))
  have h₂ := Pinned.point_offset (spread M y u) (offset M (approx y i)) v hrm hR
  have he : offset M (approx y i) + offset M v.1 = offset M (approx y j) :=
    (offset_add _ _ _).symm.trans (by rw [show v.1 = approx y j-approx y i from rfl,add_sub_cancel])
  rw [diff,he,spread_value hs hm,spread_value hs hm] at h₂
  have h₃ : Pinned.H R ≤ 1 + Real.log (1+200*length y i j) :=
    add_le_add le_rfl (Real.log_le_log hr ((Nat.ceil_lt_add_one hp.le).le.trans
      (by linarith only [show Vibration.rad v ≤ 200*length y i j from rounded_length hs _ _ e])))
  refine h₂.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 64))
    (spread_gradient hm h hu) (gradSq_nonneg _) (by positivity)).trans_eq (by ring))

end LJ.Exp.Deformation
