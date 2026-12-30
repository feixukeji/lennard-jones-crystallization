import LJExp.Atlas.Replacement.Count

/-! # Summing the work errors by depth

Subtract the length-dependent cost of a shallow bond once, before
telescoping the sums by depth. A bond longer than the current scale
then contributes a nonpositive error on that layer.
-/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Replacement
open LJ Deformation Vibration
open Labels (Flag Stars)

variable {I : Type} [Fintype I] {P K : I → Prop} {y : I → Plane}
  {A B q : ℝ} {M j : ℕ} (s : Stars P q y) {f : Flag I → NZ → ℝ}

lemma group_estimate (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hA : 1 ≤ A)
    (hB : 0 ≤ B) (hj : 1 ≤ j) (K : I → Prop)
    (h : ∀ z, (group s K A j z).Nonempty →
        ∑ i ∈ group s K A j z, f (Gap.move s i.1 z) i.2 ≤ B) :
    ∑ z, ∑ v ∈ cut j, (if band K y A j z then f z v else 0) ≤
      pinPrice (2*A+4) * Labels.kCount K * B := by
  let U := nearPin K y ((2*A+4)*j)
  let F := fun z => ∑ i ∈ group s K A j z, f (Gap.move s i.1 z) i.2
  have hh (z) : F z ≤ if z ∈ U then B else 0 := by
    rcases (group s K A j z).eq_empty_or_nonempty with he|he
    · unfold F; rw [he,sum_empty]; split; exact hB; exact le_rfl
    rw [ite_eq_left (show z ∈ U from (group_depth s he).2)]
    exact h z he
  have h₁ := sum_le_sum (s := univ) fun z _ => hh z
  unfold F at h₁
  rw [group_sum,← sum_filter,filter_univ_mem,sum_const,nsmul_eq_mul] at h₁
  have h₂ := pin_card K hs (by linarith : 0 ≤ 2*A+4) (by exact_mod_cast hj : (1:ℝ) ≤ j)
  have h₃ := count_box j
  have h₄ : 0 ≤ pinPrice (2*A+4)*Labels.kCount K := by unfold pinPrice; positivity
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by positivity : 0 < (j:ℝ)^2) h₃)
  exact (h₁.trans (mul_le_mul_of_nonneg_right h₂ hB)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ h₄) hB).trans_eq (by ring))

def deepSum (K : I → Prop) (y : I → Plane) (A : ℝ) (j M : ℕ) (f : Flag I → NZ → ℝ) :=
  ∑ z, ∑ v ∈ cut M, if deep K y z.1 (A*j) then f z v else 0

omit [Fintype I] in
lemma depth_lt (hpin : ∃ i, K i) (hd : ∀ i j, length y i j ≤ M) {i : I} (hr : deep K y i A) :
    A < M := by
  obtain ⟨k,hk⟩ := hpin
  exact lt_of_not_ge fun h => hr k ((div_le_iff₀ aLJ_pos).mp ((hd i k).trans h)) hk

lemma deepSum_empty (hpin : ∃ i, K i) (hd : ∀ i j, length y i j ≤ M) (hj : (M:ℝ) ≤ A*j) :
    deepSum K y A j M f = 0 := by
  exact sum_eq_zero fun z _ => sum_eq_zero fun _ _ =>
    ite_eq_right (fun h => hj.not_gt (depth_lt hpin hd (i := z.1) h))

lemma layer_diff (hA : 1 ≤ A) (hpin : ∃ i, K i) (hd : ∀ i j, length y i j ≤ M)
    (h : ∀ z v, ¬deep K y z.1 (8*A*Vibration.rad v) → f z v ≤ 0) :
    deepSum K y A j M f - deepSum K y A (2*j) M f ≤
      ∑ z, ∑ v ∈ cut j, (if band K y A j z then f z v else 0) := by
  rw [deepSum,deepSum,← sum_sub_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_sub_distrib,Nat.cast_mul,Nat.cast_ofNat,show A*(2*(j:ℝ)) = 2*A*j by ring]
  by_cases he : band K y A j z
  · have h₀ := he.1
    have h₁ := he.2
    simp only [h₀,h₁,he,ite_true,ite_false,sub_zero]
    by_cases hle : j ≤ M
    · have sub : cut j ⊆ cut M := fun v hv =>
        mem_cut.mpr ((mem_cut.mp hv).trans (by gcongr))
      rw [← sub_nonpos,← sum_sdiff_eq_sub sub]
      refine sum_nonpos fun v hv => h z v (fun hd => h₁ (hd.mono ?_))
      have hv' := lt_of_not_ge (mt mem_cut.mpr (mem_sdiff.mp hv).2)
      linarith only [mul_le_mul_of_nonneg_left hv'.le (zero_le_one.trans hA)]
    have : (M:ℝ) ≤ j := by exact_mod_cast le_of_not_ge hle
    have h₂ := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) j) hA
    exact False.elim ((this.trans h₂).not_gt (depth_lt hpin hd h₀))
  · have h₀ : deep K y z.1 (A*j) ↔ deep K y z.1 (2*A*j) := by
      exact ⟨fun a => by_contra fun b => he ⟨a,b⟩,fun a => a.mono
        (by linarith only [mul_nonneg (zero_le_one.trans hA) (Nat.cast_nonneg (α := ℝ) j)])⟩
    simp only [h₀,he,ite_false,sub_self,sum_const_zero,le_refl]

lemma layers (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hpin : ∃ i, K i) (hd : ∀ i j, length y i j ≤ M)
    (h : ∀ z v, ¬deep K y z.1 (8*A*Vibration.rad v) → f z v ≤ 0)
    (hg : ∀ j : ℕ, 1 ≤ j → ∀ z, (group s K A j z).Nonempty →
        ∑ i ∈ group s K A j z, f (Gap.move s i.1 z) i.2 ≤ B) (k : ℕ) :
    deepSum K y A 1 M f - deepSum K y A (2^k) M f ≤
      k * (pinPrice (2*A+4) * Labels.kCount K * B) := by
  induction k with
  | zero => simp [deepSum]
  | succ k ih =>
    have hj : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
    have he := (layer_diff (j := 2^k) hA hpin hd h).trans (group_estimate s hs hA hB hj K (hg _ hj))
    rw [pow_succ',Nat.cast_succ]
    linarith only [ih,he]

lemma log_count (M : ℕ) [NeZero M] :
    (Nat.log 2 M : ℝ)+1 ≤ 3*Pinned.H M := by
  have hM : 1 ≤ (M:ℝ) := by exact_mod_cast NeZero.one_le
  have h := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ)^(Nat.log 2 M))
    (show (2:ℝ)^(Nat.log 2 M) ≤ (M:ℝ) by exact_mod_cast Nat.pow_log_le_self 2 (NeZero.ne M))
  rw [Real.log_pow] at h
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at ht
  have h₁ : 1/2 ≤ Real.log 2 := by linarith
  unfold Pinned.H
  linarith only [h,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) (Nat.log 2 M)),
    Real.log_nonneg hM]

theorem layers_upper [NeZero M] (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hpin : ∃ i, K i) (hd : ∀ i j, length y i j ≤ M)
    (h : ∀ z v, ¬deep K y z.1 (8*A*Vibration.rad v) → f z v ≤ 0)
    (hg : ∀ j : ℕ, 1 ≤ j → ∀ z, (group s K A j z).Nonempty →
        ∑ i ∈ group s K A j z, f (Gap.move s i.1 z) i.2 ≤ B) :
    ∑ z, ∑ v ∈ cut M, f z v ≤
      3*Pinned.H M*(pinPrice (2*A+4)*Labels.kCount K*B) := by
  let k := Nat.log 2 M+1
  have hk : M ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le
  have ht : (M:ℝ) ≤ A*↑(2^k:ℕ) := (Nat.cast_le.mpr hk).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hA)
  have he := layers s hs hA hB hpin hd h hg k
  rw [deepSum_empty hpin hd ht,sub_zero] at he
  have h₀ : (k:ℝ) ≤ 3*Pinned.H M := by rw [show k = _ from rfl,Nat.cast_succ]; exact log_count _
  refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_right h₀ (by unfold pinPrice; positivity)))
  refine sum_le_sum fun z _ => sum_le_sum fun v _ => ?_
  split
  · exact le_rfl
  rename_i hv
  exact h _ _ fun hu => hv (hu.mono (by
    rw [Nat.cast_one,mul_one]
    linarith only [hA,le_mul_of_one_le_right (zero_le_one.trans hA) (rad_one v)]))

end LJ.Exp.Atlas.Replacement
