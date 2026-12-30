import LJExp.Atlas.Pressure.Coupling

/-! # A massive two-dimensional fourth-power estimate

An integrable power bound for a block average suffices at low mass.
We apply the one-dimensional oscillation bound along both axes, then
multiply and sum, without a choice of length scale or a logarithm.
-/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration LJ.Exp.Euclidean

variable {M : ℕ} [NeZero M] {r : ℝ}

private lemma ring_variation (f : ZMod M → ℝ) (i j : ZMod M) :
    f i - f j ≤ ∑ k, |f (k+1)-f k| := by
  let d := (i-j).val
  have h := sum_range_sub (fun k : ℕ => f (j+k)) d
  simp only [d,Nat.cast_succ,← add_assoc,ZMod.natCast_zmod_val,add_sub_cancel,
    Nat.cast_zero,add_zero] at h
  rw [← h]
  refine sum_le_sum_of_injOn (fun k : ℕ => j+k) ?_ (subset_univ _)
    (fun _ _ => le_abs_self _) (fun _ _ _ => abs_nonneg _)
  intro a ha b hb he
  have e : (a:ZMod M) = b := add_left_cancel he
  simpa only [ZMod.val_natCast_of_lt ((mem_range.mp ha).trans (ZMod.val_lt _)),
    ZMod.val_natCast_of_lt ((mem_range.mp hb).trans (ZMod.val_lt _))] using congrArg ZMod.val e

private lemma edge_variation (hr : 0 < r) (x y : Plane) :
    r * |‖x‖^2-‖y‖^2| ≤ ‖x-y‖^2 + r^2*(‖x‖^2+‖y‖^2) := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have h := abs_norm_sub_norm_le x y
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (add_nonneg (norm_nonneg _) (norm_nonneg _))) hr.le).trans ?_
  nlinarith only [sq_nonneg (‖x-y‖-r*‖x‖),sq_nonneg (‖x-y‖-r*‖y‖),
    sq_nonneg (r*‖x‖),sq_nonneg (r*‖y‖)]

private def lineCost (r : ℝ) (f : ZMod M → Plane) :=
  (∑ k, ‖f (k+1)-f k‖^2) + 4*r^2 * ∑ k, ‖f k‖^2

private lemma line_control (hr : 0 < r) (hm : 1 ≤ 2*r*M) (f : ZMod M → Plane)
    (i : ZMod M) : r*‖f i‖^2 ≤ lineCost r f := by
  let s := ∑ k, ‖f k‖^2
  let v := ∑ k, |‖f (k+1)‖^2-‖f k‖^2|
  have hs : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : ‖f i‖^2 ≤ v+2*r*s := by
    have h := sum_le_sum (s := univ) fun j _ => ring_variation (fun k => ‖f k‖^2) i j
    rw [sum_sub_distrib,sum_const,sum_const,card_univ,ZMod.card,nsmul_eq_mul,nsmul_eq_mul] at h
    apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ) by exact_mod_cast NeZero.pos M)
    unfold s v
    unfold s at hs
    linarith only [h,mul_le_mul_of_nonneg_right hm hs]
  have h₂ : r*v ≤ (∑ k, ‖f (k+1)-f k‖^2) + 2*r^2*s := by
    have h := sum_le_sum (s := univ) fun k _ => edge_variation hr (f (k+1)) (f k)
    have e : (∑ k, ‖f (k+1)‖^2) = s := Equiv.sum_comp (Equiv.addRight 1) (fun j => ‖f j‖^2)
    rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib,e] at h
    unfold v s
    unfold s at h
    linarith only [h]
  unfold lineCost
  change _ ≤ _ + 4*r^2*s
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hr.le]

lemma tor_fourth (hr : 0 < r) (hm : 1 ≤ 2*r*M) (u : Tor M → Plane) :
    ∑ i, (r*‖u i‖^2)^2 ≤ (gradSq u + 4*r^2*squares u)^2 := by
  let a := fun j => lineCost r (fun i => u (i,j))
  let b := fun i => lineCost r (fun j => u (i,j))
  let v := gradSq u + 4*r^2*squares u
  have hn : 0 ≤ v := add_nonneg (gradSq_nonneg _) (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => sq_nonneg _))
  have h₁ : ∑ j, a j ≤ v := by
    have hp : 0 ≤ ∑ i, ‖diff u (0,1) i‖^2 := sum_nonneg fun _ _ => sq_nonneg _
    unfold a v lineCost gradSq squares
    rw [sum_add_distrib,← mul_sum,Fintype.sum_prod_type (f := fun i => ‖u i‖^2),
      Fintype.sum_prod_type (f := fun i => ‖diff u (1,0) i‖^2),
      sum_comm (s := univ) (f := fun j i => ‖u (i+1,j)-u (i,j)‖^2),
      sum_comm (s := univ) (f := fun j i => ‖u (i,j)‖^2)]
    simp only [diff,offset,Prod.mk_add_mk,Int.cast_one,Int.cast_zero,add_zero] at hp ⊢
    linarith only [hp]
  have h₂ : ∑ i, b i ≤ v := by
    have hp : 0 ≤ ∑ i, ‖diff u (1,0) i‖^2 := sum_nonneg fun _ _ => sq_nonneg _
    unfold b v lineCost gradSq squares
    rw [sum_add_distrib,← mul_sum,Fintype.sum_prod_type (f := fun i => ‖u i‖^2),
      Fintype.sum_prod_type (f := fun i => ‖diff u (0,1) i‖^2)]
    simp only [diff,offset,Prod.mk_add_mk,Int.cast_one,Int.cast_zero,add_zero] at hp ⊢
    linarith only [hp]
  have h (i j : ZMod M) : (r*‖u (i,j)‖^2)^2 ≤ b i * a j := by
    have h₁' : r*‖u (i,j)‖^2 ≤ b i := line_control hr hm (fun j => u (i,j)) j
    have h₂' : r*‖u (i,j)‖^2 ≤ a j := line_control hr hm (fun i => u (i,j)) i
    rw [pow_two]
    exact mul_le_mul h₁' h₂' (by positivity) (le_trans (by positivity) h₁')
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j).trans ?_
  simp only [← mul_sum,← sum_mul]
  rw [pow_two]
  exact mul_le_mul h₂ h₁ (sum_nonneg fun j _ => by unfold a lineCost; positivity) hn

lemma avg_fourth {S T : Type} [Fintype T] (s : Finset S) (hs : s.Nonempty)
    (f : S → Plane) (g : T → Plane) (e : S → T) (hi : Set.InjOn e s)
    (he : ∀ i ∈ s, ‖f i‖ = ‖g (e i)‖) {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (hg : ∑ i, (r*‖g i‖^2)^2 ≤ b^2) :
    r * Real.sqrt s.card * ‖(s.card:ℝ)⁻¹ • ∑ i ∈ s, f i‖^2 ≤ b := by
  have hn : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have h₁ : (∑ i ∈ s, r*‖f i‖^2)^2 ≤ (s.card:ℝ)*b^2 := by
    refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hg) hn.le)
    exact sum_le_sum_of_injOn _ hi (subset_univ _) (fun i h => by rw [he i h])
      (fun _ _ _ => sq_nonneg _)
  rw [← mul_sum] at h₁
  have h₂ : r * ∑ i ∈ s, ‖f i‖^2 ≤ Real.sqrt s.card * b := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow (Real.sqrt _) b,Real.sq_sqrt hn.le]
  rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_sq s f)
    (sq_nonneg _)) (by positivity)).trans ?_
  have hh := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg (s.card:ℝ))
  rw [← mul_assoc (Real.sqrt _) (Real.sqrt _) b,← pow_two,Real.sq_sqrt hn.le] at hh
  field_simp
  linarith only [hh]

end LJ.Exp.Atlas.Pressure
