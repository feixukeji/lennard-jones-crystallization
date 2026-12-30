import LJExp.Atlas.Replacement.Layers

/-! # Accumulated change of the work expectation -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Replacement
open LJ Deformation Vibration
open Labels (Flag Stars)

variable {I : Type} [Fintype I] {K P : I → Prop} {q n ℓ r U V B : ℝ}
  {y : I → Plane} (s : Stars P q y)

def bound (r n ℓ U V B : ℝ) :=
  3*pinPrice (2*r+4)*B + U*pinPrice (8*r)*weightSum n + V*weightPrice ℓ n

lemma bound_nn (_hr : 1 ≤ r) (hu : 0 ≤ U) (hv : 0 ≤ V) (hb : 0 ≤ B) (n ℓ : ℝ) :
    0 ≤ bound r n ℓ U V B := by
  have := weightSum_nonneg n
  unfold bound pinPrice weightPrice; positivity

theorem total {M : ℕ} [NeZero M]
    (K : I → Prop) (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (hp : ∀ i, ¬K i → ¬P i) (hpin : ∃ i, K i) (hd : ∀ i j, length y i j ≤ M)
    (hr : 1 ≤ r) (hn : 2 < n) (hl : 0 < ℓ)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hb : 0 ≤ B) (f : Flag I → NZ → ℝ)
    (h : ∀ z v, f z v ≤ U*Pinned.H M*Vibration.wt n v)
    (hg : ∀ j : ℕ, 1 ≤ j → ∀ z, (group s K r j z).Nonempty →
        ∑ i ∈ group s K r j z, f (Gap.move s i.1 z) i.2 ≤
          B + V*Pinned.H M*bill s z K ℓ n (group s K r j z)) :
    ∑ z, ∑ v ∈ cut M, f z v ≤
      bound r n ℓ U V B * (Labels.kCount K + Labels.strain q y) * Pinned.H M := by
  let H := Pinned.H M
  let a := nearWeight K y (8*r) n
  let b := fun z v => Vibration.wt n v*cost s K ℓ z v
  let g := fun z v => f z v-U*H*a z v-V*H*b z v
  have hH : 0 ≤ H := zero_le_one.trans (Pinned.H_one M)
  have ha (z v) : 0 ≤ a z v := nearWeight_nn ..
  have hbb (z v) : 0 ≤ b z v := mul_nonneg (wt_pos _ _).le (cost_nn ..)
  have h₁ (z v) (he : ¬deep K y z.1 (8*r*Vibration.rad v)) : g z v ≤ 0 := by
    unfold g a nearWeight
    rw [ite_eq_right he]
    exact sub_nonpos.mpr ((sub_nonpos.mpr (h z v)).trans
      (mul_nonneg (mul_nonneg hv hH) (hbb _ _)))
  have h₂ (j : ℕ) (hj : 1 ≤ j) (z) (hz : (group s K r j z).Nonempty) :
      ∑ i ∈ group s K r j z, g (Gap.move s i.1 z) i.2 ≤ B := by
    have hx := hg j hj z hz
    unfold g
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum]
    have e : ∑ i ∈ group s K r j z, b (Gap.move s i.1 z) i.2 =
        bill s z K ℓ n (group s K r j z) := rfl
    rw [e]
    have ha' := mul_nonneg (mul_nonneg hu hH) (sum_nonneg
      (s := group s K r j z) (fun i _ => ha (Gap.move s i.1 z) i.2))
    unfold H at *
    linarith only [hx,ha']
  have he := layers_upper s hs hr hb hpin hd h₁ h₂
  simp only [g,sum_sub_distrib,← mul_sum] at he
  have hi := nearWeight_sum K hs (by linarith : 0 ≤ 8*r) hn M
  have hi' : ∑ z, ∑ v ∈ cut M, b z v ≤ weightPrice ℓ n*(Labels.kCount K+Labels.strain q y) :=
    (cost_weight s hn hl le_rfl hp hs M).trans_eq (by unfold weightPrice budget; ring)
  have h₃ := mul_le_mul_of_nonneg_left hi (mul_nonneg hu hH)
  have h₄ := mul_le_mul_of_nonneg_left hi' (mul_nonneg hv hH)
  have h₅ := Labels.strain_nonneg q y
  have hw := weightSum_nonneg n
  have h₆ : 0 ≤ pinPrice (2*r+4)*B*Labels.strain q y*H := by unfold pinPrice; positivity
  have h₇ : 0 ≤ U*pinPrice (8*r)*weightSum n*Labels.strain q y*H := by unfold pinPrice; positivity
  unfold bound
  unfold a H at *
  linarith only [he,h₃,h₄,h₆,h₇]

end LJ.Exp.Atlas.Replacement
