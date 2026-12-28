import LJExp.Pinned.Dirichlet

/-! # Arbitrary omissions of distant bonds

The set of omitted bonds may depend on both the offset and the starting
site. A fixed inner radius suffices to preserve coercivity and the lower
second difference. Only exterior bonds are omitted in the comparison.
-/

open Finset Filter
open scoped Classical
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration

variable {M R : ℕ} [NeZero M] {m n κ β ℓ A c a : ℝ} {χ : ℝ → ℝ}

abbrev Mask (M : ℕ) := NZ → Tor M → Prop

def distant (R : ℕ) (D : Mask M) := ∀ v i, D v i → v ∉ cut R

def exterior (P : Tor M → Prop) (D : Mask M) :=
  ∀ v i, D v i → ¬ (P i ↔ P (i+offset M v.1))

def deleted (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (D : Mask M) (u : Tor M → Plane) :=
  1/2 * ∑ v ∈ cut M, ∑ i, if D v i then
    Wz m n χ κ β (triPoint ℓ v.1) (diff u v.1 i) else 0

def cutEnergy (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (P : Tor M → Prop) [DecidablePred P]
    (D : Mask M) (x : Field P) :=
  Kper m n χ κ β ℓ M (extend P x) - deleted m n χ κ β ℓ D (extend P x)

def secondBound (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ A : ℝ) : Prop :=
  ∀ v : NZ, ∀ x y : Plane,
    let W := Wz m n χ κ β (triPoint ℓ v.1)
    |W (x+y) + W (x-y) - 2*W x| ≤ A * Vibration.wt n v * ‖y‖ ^ 2

lemma uniform_second (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (ha : 0 < a) :
    ∃ k A : ℝ, 0 < k ∧ 0 < A ∧ ∀ {κ β ℓ : ℝ}, 0 < κ → κ ≤ k → 0 < β → a ≤ ℓ →
      secondBound m n χ κ β ℓ A := by
  obtain ⟨k,hk,h⟩ := bond_second hn hm hχ ha one_pos
  have := sizeQ_nonneg hn hm a
  refine ⟨k,1+sizeQ m n a,hk,by positivity,?_⟩
  intro κ β ℓ hκ hκ' hb hl v x y W
  have h₁ := (abs_Q hn hm (ha.trans_le hl) v y).trans (mul_le_mul_of_nonneg_right
    (sizeQ_mono hn hm ha hl) (mul_nonneg (wt_pos n v).le (sq_nonneg _)))
  have h₂ := h hκ hκ' hb hl v x y
  refine le_trans ?_ ((add_le_add h₂ h₁).trans_eq (by ring))
  simpa only [sub_zero] using abs_sub_le (W (x+y) + W (x-y) - 2*W x) (Q m n ℓ v y) 0

private lemma offset_weight (n : ℝ) (u : Tor M → Plane) (v : NZ) :
    ∑ i, Vibration.wt n v * ‖diff u v.1 i‖^2 ≤ 4 * rad v ^ (-n) * gradSq u := by
  have h := sum_le_sum (s := univ) fun ψ : Mode M => fun _ =>
    mul_le_mul_of_nonneg_right (freq_wt n (wave ψ) v)
      (show 0 ≤ ‖realMode ψ u‖ ^ 2 + ‖imagMode ψ u‖ ^ 2 by positivity)
  simp only [mul_right_comm (freq _ _) (Vibration.wt n v), mul_assoc (4 * _ : ℝ),
    ← mul_sum, ← sum_mul, parseval_sq, parseval_grad] at h
  rw [← mul_sum]
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Tor M) : ℝ) by positivity)
  linarith only [h]

def tail (n : ℝ) (R : ℕ) := ∑' v : {v : NZ // v ∉ cut R}, rad v.1 ^ (-n)

lemma omitted_bound (hn : 2 < n) (hA : 0 ≤ A) {D : Mask M} (hd : distant R D)
    (u : Tor M → Plane) {f : NZ → Tor M → ℝ}
    (hf : ∀ v i, f v i ≤ A * Vibration.wt n v * ‖diff u v.1 i‖^2) :
    1/2 * ∑ v ∈ cut M, ∑ i, (if D v i then f v i else 0) ≤
      tail n R * (2*A) * gradSq u := by
  let s := cut M \ cut R
  have h₀ : ∑ v ∈ cut M, ∑ i, (if D v i then f v i else 0) =
      ∑ v ∈ s, ∑ i, (if D v i then f v i else 0) := by
    refine (sum_subset sdiff_subset fun v hv h => sum_eq_zero fun i _ => ?_).symm
    exact ite_eq_right fun e => h (mem_sdiff.mpr ⟨hv,hd v i e⟩)
  have h₁ (v : NZ) : ∑ i, (if D v i then f v i else 0) ≤
      A * (4 * rad v ^ (-n) * gradSq u) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (offset_weight n u v) hA)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    split
    · exact (hf v i).trans_eq (mul_assoc _ _ _)
    · exact mul_nonneg hA (mul_nonneg (wt_pos n _).le (sq_nonneg _))
  have h₂ : ∑ v ∈ s, rad v ^ (-n) ≤ tail n R := by
    have hm := (summable_rad hn).sum_le_tsum (s ∪ cut R)
      (fun v _ => Real.rpow_nonneg (rad_pos v).le _)
    rw [sum_union sdiff_disjoint, ← (summable_rad hn).sum_add_tsum_subtype_compl (cut R)] at hm
    unfold tail
    linarith
  rw [h₀]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => h₁ v) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [← mul_sum, ← sum_mul, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_right h₂ (mul_nonneg hA (gradSq_nonneg u))]

lemma deleted_le (hn : 2 < n) (hA : 0 ≤ A) {D : Mask M} (hd : distant R D)
    (hw : BondBound m n χ κ β ℓ A) (u : Tor M → Plane) :
    deleted m n χ κ β ℓ D u ≤ tail n R * (2*A) * gradSq u :=
  omitted_bound hn hA hd u (fun v _ => (le_abs_self _).trans (hw v _))

lemma deleted_second (hn : 2 < n) (hA : 0 ≤ A) {D : Mask M} (hd : distant R D)
    (hw : secondBound m n χ κ β ℓ A) (u w : Tor M → Plane) :
    let F := deleted m n χ κ β ℓ D
    F (u+w) + F (u-w) - 2 * F u ≤ tail n R * (2*A) * gradSq w := by
  let W := fun v : NZ => Wz m n χ κ β (triPoint ℓ v.1)
  let f := fun v : NZ => fun i =>
    W v (diff (u+w) v.1 i) + W v (diff (u-w) v.1 i) - 2 * W v (diff u v.1 i)
  have he (v : NZ) (i : Tor M) : f v i ≤ A * Vibration.wt n v * ‖diff w v.1 i‖^2 := by
    have e₁ : diff (u+w) v.1 i = diff u v.1 i + diff w v.1 i := by simp only [diff,Pi.add_apply]; abel
    have e₂ : diff (u-w) v.1 i = diff u v.1 i - diff w v.1 i := by simp only [diff,Pi.sub_apply]; abel
    unfold f
    rw [e₁,e₂]
    exact (le_abs_self _).trans (hw v _ _)
  intro F
  refine le_trans (le_of_eq ?_) (omitted_bound hn hA hd w he)
  unfold F deleted
  rw [← mul_add, mul_left_comm 2, ← mul_sub]
  congr 1
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => by
    by_cases h : D v i <;> simp [h,f,W]

lemma deleted_face (P : Tor M → Prop) [DecidablePred P] {D : Mask M} (hd : exterior P D)
    (hA : 0 ≤ A) (hw : BondBound m n χ κ β ℓ A) (x : Field P) :
    deleted m n χ κ β ℓ D (extend P x) ≤ face P n A x := by
  unfold deleted face
  simp only [mul_sum]
  refine sum_le_sum fun v _ => sum_le_sum fun i _ => ?_
  have h₀ := mul_nonneg hA (wt_pos n v).le
  split_ifs with hi
  · rw [jump,ite_eq_right (hd v i hi)]
    have h₁ := (le_abs_self _).trans (hw v (diff (extend P x) v.1 i))
    have h₂ := mul_le_mul_of_nonneg_left
      (norm_sq_sub_le (extend P x (i+offset M v.1)) (extend P x i)) h₀
    unfold diff at h₁ ⊢
    linarith only [h₁,h₂]
  · rw [mul_zero]
    exact mul_nonneg (mul_nonneg h₀ (jump_nonneg P _ _)) (by positivity)

end LJ.Exp.Pinned
