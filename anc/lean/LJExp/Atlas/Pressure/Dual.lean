import LJExp.Atlas.Pressure.Fold

/-! # A logarithmic dual bound for every transported increment

At depth comparable with the length of the bond use a reflected chart.
Otherwise a nearby pin controls the moduli at both ends, even if the
transport runs around a defect.
-/

open Finset
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation
open Labels (Flag Stars)

variable {I : Type} [Fintype I] {y u : I → Plane} {K : I → Prop} {q R : ℝ}
  (s : Stars (Gap.far K y R) q y)

def modulus (u : I → Plane) (i : I) : Plane := !₂[‖u i‖,0]

omit [Fintype I] in
lemma norm_modulus (u : I → Plane) (i : I) : ‖modulus u i‖ = ‖u i‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  simp [Low.norm_two,modulus]

omit [Fintype I] in
lemma modulus_locked (hu : Labels.Locked K u) : Labels.Locked K (modulus u) := by
  intro i hi
  exact norm_eq_zero.mp (by rw [norm_modulus,hu _ hi,norm_zero])

omit [Fintype I] in
lemma far_locked (hR : 0 ≤ R) (hu : Labels.Locked K u) :
    Labels.Locked (Gap.far K y R) u := fun i hi => hu i (far_subset hR i hi)

omit [Fintype I] in
lemma buffer (hR : 0 ≤ R) (s : Stars (Gap.far K y R) q y) : Buffered K y :=
  fun i hi => buffered s i (fun h => hi (far_subset hR _ h))

lemma modulus_short (hR : 0 ≤ R) (hu : Labels.Locked K u) :
    shortSq y (modulus u) ≤ Intrinsic.gradient s u := by
  rw [← Gap.edge_total s (modulus_locked (far_locked hR hu))]
  refine sum_le_sum fun z _ => ?_
  change ‖modulus u (s.f z).1 - modulus u z.1‖^2 ≤ ‖Intrinsic.step s u z (Local.eu 0)‖^2
  rw [Intrinsic.step,Gap.move_unit]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le
    (Intrinsic.read u (Gap.roll s 0 z)) (Intrinsic.read u z)) 2
  rw [sq_abs,norm_read,norm_read] at h
  have he : (Gap.roll s 0 z).1 = (s.f z).1 := by simp [Gap.roll]
  simp only [he] at h
  refine le_trans (le_of_eq ?_) h
  rw [Low.norm_two]
  simp [modulus]

lemma pin_dual (hR : 0 ≤ R) (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (hu : Labels.Locked K u) (i : I) {j : I} (hj : K j) :
    ‖u i‖^2 ≤ 128 * overlap * (1+Real.log (1+200*length y j i)) * Intrinsic.gradient s u := by
  have h := pair_resistance hs (buffer hR s) (modulus_locked hu) j i
  rw [modulus_locked hu _ hj,sub_zero,norm_modulus] at h
  have hn : 0 ≤ length y j i := div_nonneg (norm_nonneg _) aLJ_pos.le
  have := overlap_nonneg
  have := Real.log_nonneg (by linarith : 1 ≤ 1+200*length y j i)
  exact h.trans (mul_le_mul_of_nonneg_left (modulus_short s hR hu) (by positivity))

def scale (v : NZ) := 1 + Real.log (1+100000*Vibration.rad v)
def dualConst := 768 + 512 * overlap

lemma dualConst_pos : 0 < dualConst := by have := overlap_nonneg; unfold dualConst; positivity

lemma scale_one (v : NZ) : 1 ≤ scale v :=
  le_add_of_nonneg_right (Real.log_nonneg (by linarith [rad_pos v]))

lemma inc_dual (hR : 0 ≤ R) (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (hq : q ≤ 1/10000) (hu : Labels.Locked K u) (z : Flag I) (v : NZ) :
    ‖Intrinsic.step s u z v.1‖^2 ≤ dualConst * scale v * Intrinsic.gradient s u := by
  let d := Local.hd v.1
  have hd : (d:ℝ) ≤ 2*Vibration.rad v := hd_bound v.1
  have hd' : 1 ≤ d := by
    by_contra h
    apply v.2
    unfold d Local.hd at h
    ext <;> simp <;> omega
  have hn := rad_one v
  have hg := Intrinsic.gradient_nn s u
  have ho := overlap_nonneg
  have hc := scale_one v
  by_cases h : deep K y z.1 (100*d+40)
  · have hv : v.1 ∈ Gap.box d := by rw [Gap.mem_box]; unfold d Local.hd; omega
    have h₀ : (0:Low.Site) ∈ Gap.box d := by simp [Gap.mem_box]
    have e := deep_dual s hs hq (deep_far hR h) hd' hv h₀ u
    rw [field,field,Gap.move_zero] at e
    have h₁ : Pinned.H (4*d) ≤ scale v := by
      unfold Pinned.H scale
      have hp : 0 < ((4*d:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 4) hd'
      refine add_le_add le_rfl (Real.log_le_log hp ?_)
      push_cast
      linarith
    exact e.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h₁ (by norm_num :
      (0:ℝ) ≤ 768)).trans (mul_le_mul_of_nonneg_right
        (by unfold dualConst; linarith) (by linarith))) hg)
  unfold deep at h
  push Not at h
  obtain ⟨j,hj,hK⟩ := h
  have h₁ : length y j z.1 ≤ 100*d+40 := by
    rw [length,norm_sub_rev,div_le_iff₀ aLJ_pos]; exact hj
  have h₂ : length y j (Gap.move s v.1 z).1 ≤ 102*d+40 := by
    have h₃ := length_move s v.1 z
    have h₄ : length y j (Gap.move s v.1 z).1 ≤ length y z.1 (Gap.move s v.1 z).1 +
        length y j z.1 := by
      unfold length
      rw [← add_div]
      exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) aLJ_pos.le
    change length _ _ _ ≤ 2*(d:ℝ) at h₃
    linarith
  have h₃ (i : I) (hi : length y j i ≤ 102*d+40) :
      ‖u i‖^2 ≤ 128 * overlap * scale v * Intrinsic.gradient s u := by
    have h₀ : 0 ≤ length y j i := div_nonneg (norm_nonneg _) aLJ_pos.le
    refine (pin_dual s hR hs hu i hK).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.log_le_log (by positivity) ?_))
        (by positivity)) hg)
    linarith
  rw [Intrinsic.step]
  refine (norm_sq_sub_le _ _).trans ?_
  rw [norm_read,norm_read]
  have h₄ := h₃ _ h₂
  have h₅ := h₃ z.1 (by linarith [Nat.cast_nonneg (α := ℝ) d])
  unfold dualConst
  linarith only [h₄,h₅,mul_nonneg (zero_le_one.trans hc) hg]

lemma tor_dual {M : ℕ} [NeZero M] (u : Tor M → Plane) (i : Tor M) {v : NZ} (hv : v ∈ cut M) :
    ‖diff u v.1 i‖^2 ≤ dualConst * scale v * gradSq u := by
  let r := ⌈Vibration.rad v⌉₊
  have hr : Vibration.rad v ≤ r := Nat.le_ceil _
  have hp := (rad_pos v).trans_le hr
  have hr' : r ≤ M := Nat.ceil_le.mpr ((mem_cut.mp hv).trans (by linarith [Nat.cast_nonneg (α := ℝ) M]))
  let _ : NeZero r := ⟨by exact_mod_cast hp.ne'⟩
  have h₁ : Pinned.H r ≤ scale v := by
    refine add_le_add le_rfl (Real.log_le_log hp ?_)
    exact (Nat.ceil_lt_add_one (rad_pos v).le).le.trans (by linarith [rad_pos v])
  have := overlap_nonneg
  exact (Pinned.point_offset u i v hr' hr).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (by unfold dualConst; linarith) h₁ (zero_le_one.trans (Pinned.H_one _))
      dualConst_pos.le) (gradSq_nonneg u))

end LJ.Exp.Atlas.Pressure
