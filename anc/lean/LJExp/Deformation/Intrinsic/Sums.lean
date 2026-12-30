import LJExp.Deformation.Intrinsic.Window

/-! # Summing masked bond estimates

The retained sets may depend on each individual flag. Bounds for a given
offset use the permutation estimate on all flags; taking absolute values
first removes any symmetry requirement on the mask.
-/

open Finset Filter
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation.Intrinsic
open LJ Vibration
open Labels (Flag Stars)

variable {I : Type} [Fintype I] {y : I → Plane} {P : I → Prop}
  {m n ℓ a q C : ℝ} {N : ℕ}

def weighted (n : ℝ) (s : Stars P q y) (bonds : Flag I → Finset NZ) (u : I → Plane) :=
  ∑ z, ∑ v ∈ bonds z, Vibration.wt n v * ‖step s u z v.1‖^2

lemma weighted_union (n : ℝ) (s : Stars P q y) (bonds : Flag I → Finset NZ) (u : I → Plane) :
    weighted n s bonds u ≤
      4 * (∑ v ∈ univ.biUnion bonds, Vibration.rad v ^ (-n)) * gradient s u := by
  let f := fun z (v : NZ) => Vibration.wt n v * ‖step s u z v.1‖^2
  have h (z) : ∑ v ∈ bonds z, f z v ≤ ∑ v ∈ univ.biUnion bonds, f z v :=
    sum_le_sum_of_subset_of_nonneg (fun v hv => mem_biUnion.mpr ⟨z,mem_univ _,hv⟩)
      (fun v _ _ => mul_nonneg (wt_pos n v).le (sq_nonneg _))
  refine (sum_le_sum (s := univ) fun z _ => h z).trans ?_
  rw [sum_comm,mul_sum,sum_mul]
  refine sum_le_sum fun v _ => ?_
  unfold f
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (path_bound s u v) (wt_pos n v).le).trans_eq ?_
  have := rad_pos v
  unfold Vibration.wt
  field_simp

theorem weighted_le (hn : 2 < n) (s : Stars P q y) (bonds : Flag I → Finset NZ) (u : I → Plane) :
    weighted n s bonds u ≤ weightSum n * gradient s u := by
  refine (weighted_union n s bonds u).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (gradient_nn s u))
  exact (summable_rad hn).sum_le_tsum _ fun v _ => Real.rpow_nonneg (rad_pos v).le _

lemma weighted_tail (hn : 2 < n) (s : Stars P q y) (bonds : Flag I → Finset NZ)
    (u : I → Plane) (N : ℕ) :
    weighted n s (fun z => bonds z \ cut N) u ≤ 4 * Pinned.tail n N * gradient s u := by
  let S := univ.biUnion (fun z => bonds z \ cut N)
  have hd : Disjoint S (cut N) := by
    refine disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp h).2 hv'
  have h := (summable_rad hn).sum_le_tsum (S ∪ cut N) (fun v _ => Real.rpow_nonneg (rad_pos v).le _)
  rw [sum_union hd,← (summable_rad hn).sum_add_tsum_subtype_compl (cut N)] at h
  refine (weighted_union n s _ u).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (gradient_nn s u))
  unfold Pinned.tail
  linarith only [h]

lemma masked_bound (n : ℝ) (s : Stars P q y) (bonds : Flag I → Finset NZ)
    (u : I → Plane) {f : Flag I → NZ → ℝ}
    (h : ∀ z v, |f z v| ≤ C * (Vibration.wt n v * ‖step s u z v.1‖^2)) :
    |∑ z, ∑ v ∈ bonds z, f z v| ≤ C * weighted n s bonds u := by
  simp only [weighted,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => h z v))

lemma harmonic_abs (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (s : Stars P q y) (bonds : Flag I → Finset NZ) (u : I → Plane) :
    |harmonic m n ℓ s bonds u| ≤ sizeQ m n ℓ * weighted n s bonds u :=
  masked_bound n s bonds u (f := fun z v => Q m n ℓ v (step s u z v.1))
    (fun _ v => abs_Q hn hm hl v _)

lemma harmonic_upper (hn : 2 < n) (hm : n < m) (ha : 0 < a) (hl : a ≤ ℓ)
    (s : Stars P q y) (bonds : Flag I → Finset NZ) (u : I → Plane) :
    harmonic m n ℓ s bonds u ≤ sizeQ m n a * weightSum n * gradient s u := by
  have h := (le_abs_self _).trans (harmonic_abs hn hm (ha.trans_le hl) s bonds u)
  refine h.trans ((mul_le_mul_of_nonneg_left (weighted_le hn s bonds u)
    (sizeQ_nonneg hn hm ℓ)).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (sizeQ_mono hn hm ha hl)
    (mul_nonneg (weightSum_nonneg _) (gradient_nn _ _))

lemma harmonic_tail (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (s : Stars P q y) (bonds : Flag I → Finset NZ) (h : ∀ z, cut N ⊆ bonds z) (u : I → Plane) :
    |harmonic m n ℓ s bonds u - harmonic m n ℓ s (fun _ => cut N) u| ≤
      Pinned.tail n N * (4 * sizeQ m n ℓ) * gradient s u := by
  have e : harmonic m n ℓ s bonds u - harmonic m n ℓ s (fun _ => cut N) u =
      harmonic m n ℓ s (fun z => bonds z \ cut N) u := by
    simp only [harmonic,← sum_sub_distrib]
    exact sum_congr rfl fun z _ => (sum_sdiff_eq_sub (h z)).symm
  rw [e]
  exact (harmonic_abs hn hm hl _ _ _).trans ((mul_le_mul_of_nonneg_left
    (weighted_tail hn s bonds u N) (sizeQ_nonneg hn hm ℓ)).trans_eq (by ring))

lemma harmonic_variation (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (ha : 0 < a)
    (s : Stars P q y) (bonds : Flag I → Finset NZ) (u : I → Plane) :
    |harmonic m n ℓ s bonds u - harmonic m n a s bonds u| ≤
      variationQ m n ℓ a * weightSum n * gradient s u := by
  let f := fun z (v : NZ) => Q m n ℓ v (step s u z v.1) - Q m n a v (step s u z v.1)
  have h (z v) : |f z v| ≤ variationQ m n ℓ a *
      (Vibration.wt n v * ‖step s u z v.1‖^2) := by
    unfold f
    rw [Q_eq m n hl,Q_eq m n ha]
    refine le_trans (le_of_eq ?_) (combination_le hn hm (am m n ℓ - am m n a)
      (an m n ℓ - an m n a) v _)
    congr 1; ring
  have he := (masked_bound n s bonds u h).trans (mul_le_mul_of_nonneg_left
    (weighted_le hn s bonds u) (variation_nonneg hn hm ℓ a))
  simpa only [f,harmonic,sum_sub_distrib,mul_assoc] using he

end LJ.Exp.Deformation.Intrinsic
