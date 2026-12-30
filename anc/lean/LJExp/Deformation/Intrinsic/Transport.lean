import LJExp.Deformation.Intrinsic.Paths

/-! # Local compatibility of transported displacement vectors

At a free endpoint two short paths with the same developed vector also
agree on the next spoke, so their endpoint flags agree. If neither endpoint
is free, both transported values are zero. No global frame is selected.
-/

open Finset
noncomputable section
namespace LJ.Exp.Deformation.Intrinsic
open LJ Vibration
open Labels (Flag Stars)
open LJ.Local (eu cross)

variable {I : Type} {K : I → Prop} {q R : ℝ} {y u : I → Plane} {D : ℕ}
  {s : Stars (Gap.far K y R) q y}

private lemma walk_base (hR : 4*(D:ℝ) ≤ R) (hq : 0 < q) (hd : 16*q*(D:ℝ)^2 ≤ 1/2)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (z : Flag I) (hn : Labels.near y K (2*D) z.1)
    {l t : List (Fin 6)} (hl : l.length ≤ D) (ht : t.length ≤ D)
    (he : Gap.endpoint l = Gap.endpoint t) : (Gap.walk s l z).1 = (Gap.walk s t z).1 := by
  have ha := aLJ_pos
  have free (i : I) (hi : ‖y i-y z.1‖ ≤ 2*D*aLJ) : ¬Gap.far K y R i := by
    obtain ⟨j,hj,hij⟩ := hn
    apply not_not.mpr
    exact ⟨j,hj,(norm_sub_le_norm_sub_add_norm_sub _ (y z.1) _).trans (by
      linarith only [hi,hij,mul_le_mul_of_nonneg_right hR ha.le])⟩
  have bound (p : List (Fin 6)) (hp : p.length ≤ D) :
      ‖y (Gap.walk s p z).1 - y z.1 - Local.lat (Gap.ray s z) (Gap.endpoint p)‖ ≤
        4*q*aLJ*(D:ℝ)^2 := by
    have he' := (Gap.walk_approx s p (z := z) (fun i hi => free i (hi.trans (by gcongr)))).2
    exact he'.trans (by gcongr)
  have h₁ := bound l hl
  rw [he] at h₁
  have h₂ := (norm_sub_le _ _).trans (add_le_add h₁ (bound t ht))
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at h₂
  by_contra hne
  linarith only [ha,hs _ _ hne,h₂,mul_le_mul_of_nonneg_right hd ha.le]

lemma read_eq (hR : 4*(D:ℝ) ≤ R) (hq : 0 < q) (hd : 16*q*(D:ℝ)^2 ≤ 1/2)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hu : Labels.Locked K u)
    (z : Flag I) {l t : List (Fin 6)} (hl : l.length < D) (ht : t.length < D)
    (he : Gap.endpoint l = Gap.endpoint t) :
    read u (Gap.walk s l z) = read u (Gap.walk s t z) := by
  by_cases hn : Labels.near y K (2*D) z.1
  · have hb := walk_base (s := s) hR hq hd hs z hn hl.le ht.le he
    have hnext : Gap.dest s (Gap.walk s l z) 0 = Gap.dest s (Gap.walk s t z) 0 :=
      walk_base (s := s) (l := 0::l) (t := 0::t) hR hq hd hs z hn hl ht
        (congrArg (eu 0 + ·) he)
    by_cases hf : K (Gap.walk s l z).1
    · rw [read_zero (hu _ hf),read_zero (hu _ (hb ▸ hf))]
    have hR' : 0 ≤ R := le_trans (by positivity) hR
    have h₀ : ¬ Gap.far K y R (Gap.walk s l z).1 :=
      not_not.mpr (Labels.center_near hf hR')
    have hinj := (Labels.relax (s.fits _ (.inl h₀)) s.small).injective'
    rw [Gap.dest_nb,Gap.dest_nb,add_zero,add_zero,← hb] at hnext
    exact congrArg (read u) (Prod.ext hb (hinj hnext))
  · have hz (p : List (Fin 6)) (hp : p.length < D) : read u (Gap.walk s p z) = 0 := by
      apply read_zero
      apply hu
      by_contra hf
      have := aLJ_pos
      exact hn ⟨_,hf,by rw [norm_sub_rev]; exact (Gap.walk_dist s p z).trans (by gcongr)⟩
    rw [hz l hl,hz t ht]

lemma triangle (hR : 4*(D:ℝ) ≤ R) (hq : 0 < q) (hd : 16*q*(D:ℝ)^2 ≤ 1/2)
    (hD : 2 < D) (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hu : Labels.Locked K u)
    (z : Flag I) (k : Fin 6) :
    read u (Gap.roll s (k+2) (Gap.roll s k z)) = read u (Gap.roll s (k+1) z) := by
  apply read_eq (l := [k+2,k]) (t := [k+1]) (s := s) hR hq hd hs hu z hD (by simp; omega)
  change eu (k+2) + (eu k + 0) = eu (k+1) + 0
  rw [Local.eu_add_two,add_zero,sub_add_cancel,add_zero]

lemma roll_reverse {P : I → Prop} (s : Stars P q y) (k : Fin 6) (z : Flag I) :
    Gap.roll s (k+3) (Gap.roll s k z) = z := by
  have h₁ : ∀ k : Fin 6, 3-k+(k+3) = 0 := by decide
  have h₂ : ∀ k : Fin 6, k+(3-(k+3)) = 0 := by decide
  simp only [Gap.roll,Equiv.trans_apply,Labels.turn_turn,h₁,Labels.turn_zero]
  have he : s.f (s.f (Labels.turn k z)) = Labels.turn k z := s.flip_inv _
  rw [he,Labels.turn_turn,h₂,Labels.turn_zero]

theorem wedge_sum [Fintype I] (hR : 4*(D:ℝ) ≤ R) (hq : 0 < q)
    (hd : 16*q*(D:ℝ)^2 ≤ 1/2) (hD : 2 < D)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hu : Labels.Locked K u) :
    ∑ z, Gap.wedge (step s u z) = 0 := by
  let A := fun (k : Fin 6) z => cross (read u z) (read u (Gap.roll s k z))
  have hr (k : Fin 6) : ∑ z, A (k+3) z = -∑ z, A k z := by
    rw [← Equiv.sum_comp (Gap.roll s k) (A (k+3)), ← sum_neg_distrib]
    refine sum_congr rfl fun z _ => ?_
    simp only [A,roll_reverse,cross]; ring
  have h₀ : ∑ k, ∑ z, A k z = 0 := by
    have h := Equiv.sum_comp (Equiv.addRight (3:Fin 6)) (fun k => ∑ z, A k z)
    simp only [Equiv.coe_addRight,hr,sum_neg_distrib] at h
    linarith
  have h (k : Fin 6) (z : Flag I) :
      cross (step s u z (eu k)) (step s u z (eu (k+1))) =
        A k z + A (k+2) (Gap.roll s k z) - A (k+1) z := by
    simp only [A,step,Gap.move_unit,triangle hR hq hd hD hs hu,cross,PiLp.sub_apply]
    ring
  have he (k) : ∑ z, A (k+2) (Gap.roll s k z) = ∑ z, A (k+2) z := Equiv.sum_comp _ _
  have ht (j : Fin 6) : ∑ k, ∑ z, A (k+j) z = 0 :=
    (Equiv.sum_comp (Equiv.addRight j) (fun k => ∑ z, A k z)).trans h₀
  unfold Gap.wedge
  rw [sum_comm]
  simp only [h,sum_sub_distrib,sum_add_distrib,he,h₀,ht,add_zero,sub_zero]

end LJ.Exp.Deformation.Intrinsic
