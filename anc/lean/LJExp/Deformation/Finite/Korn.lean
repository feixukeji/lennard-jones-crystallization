import LJExp.Deformation.Finite.Gradient

/-! # Discrete Korn inequality on the triangular torus

Apply the trigonometric lower bound to the projections along the three
unit bond directions. The estimate includes the constant mode.
-/

open Finset
noncomputable section
namespace LJ.Exp.Deformation.Piece
open LJ LJ.Low Vibration

variable {M : ℕ} [NeZero M]

def axial (v : Site) (x : Plane) := (inner ℝ (triPoint 1 v) x)^2

private lemma mode_bound (k : ℝ × ℝ) (x : Plane) :
    sym k * ‖x‖^2 ≤ 256 * (freq k (1,0) * axial (1,0) x +
      freq k (0,1) * axial (0,1) x + freq k (1,-1) * axial (1,-1) x) := by
  have h₁ := trig_lower k.1 k.2 (inner ℝ (triPoint 1 (1,0)) x) (inner ℝ (triPoint 1 (0,1)) x)
  have h₂ := mul_le_mul_of_nonneg_left (inner_lower (ℓ := 1) x) (sym_nonneg k)
  have h₃ : inner ℝ (triPoint 1 (1,-1)) x =
      inner ℝ (triPoint 1 (1,0)) x - inner ℝ (triPoint 1 (0,1)) x := by
    rw [← inner_sub_left, ← triPoint_sub']; rfl
  unfold sym at h₂ ⊢
  simp only [freq, axial, h₃, show dotS (1,0) k = k.1 by simp [dotS],
    show dotS (0,1) k = k.2 by simp [dotS],
    show dotS (1,-1) k = k.1-k.2 by simp [dotS]; ring]
  linarith only [h₁,h₂]

private lemma axial_parseval (p : Tor M → Plane) (v : Site) :
    ∑ ψ : Mode M, freq (wave ψ) v * (axial v (realMode ψ p) + axial v (imagMode ψ p)) =
      (Fintype.card (Tor M) : ℝ) * ∑ i, axial v (diff p v i) := by
  let A : Mat := fun i j => triPoint 1 v i * triPoint 1 v j
  have e (x : Plane) : bf A x x = axial v x := by
    rw [bf_eq, axial, inner_two]
    unfold A
    ring
  simpa only [e] using parseval p v A

def longitudinal (p : Tor M → Plane) (v : Site) := ∑ i, axial v (diff p v i)

theorem korn (p : Tor M → Plane) :
    gradSq p ≤ 256 * (longitudinal p (1,0) + longitudinal p (0,1) + longitudinal p (1,-1)) := by
  let f := fun (ψ : Mode M) (v : Site) =>
    freq (wave ψ) v * (axial v (realMode ψ p) + axial v (imagMode ψ p))
  have h (ψ : Mode M) :
      sym (wave ψ) * (‖realMode ψ p‖^2 + ‖imagMode ψ p‖^2) ≤
      256 * (f ψ (1,0) + f ψ (0,1) + f ψ (1,-1)) := by
    unfold f
    linarith only [mode_bound (wave ψ) (realMode ψ p), mode_bound (wave ψ) (imagMode ψ p)]
  have hs := sum_le_sum (s := univ) (fun ψ _ => h ψ)
  rw [parseval_grad, ← mul_sum, sum_add_distrib, sum_add_distrib] at hs
  unfold f at hs
  rw [axial_parseval, axial_parseval, axial_parseval] at hs
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card (Tor M) : ℝ))
  exact hs.trans_eq (by unfold longitudinal; ring)

private lemma third (p : Tor M → Plane) :
    (∑ i, ‖diff p (1,-1) i‖^2) ≤ 2 * gradSq p := by
  have h (i : Tor M) : diff p (1,-1) (i+offset M (0,1)) = diff p (1,0) i - diff p (0,1) i := by
    rw [diff, diff, diff, add_assoc, show offset M (0,1) + offset M (1,-1) = offset M (1,0) by
      ext <;> simp [offset], sub_sub_sub_cancel_right]
  rw [← Equiv.sum_comp (Equiv.addRight (offset M (0,1))) (fun i => ‖diff p (1,-1) i‖^2)]
  simp only [Equiv.coe_addRight,h]
  exact (sum_le_sum (s := univ) fun i _ => norm_sq_sub_le (diff p (1,0) i)
    (diff p (0,1) i)).trans_eq (by rw [← mul_sum, sum_add_distrib, gradSq])

theorem korn_absorb (p : Tor M → Plane) {F : Tor M → ℝ}
    (h : ∀ v : NZ, Vibration.rad v = 1 → ∀ i,
      axial v.1 (diff p v.1 i) ≤ F i + F (i+offset M v.1) + ‖diff p v.1 i‖^2 / 4096) :
    gradSq p ≤ 2048 * ∑ i, F i := by
  have hs (v : NZ) (hv : Vibration.rad v = 1) :
      longitudinal p v.1 ≤ 2 * (∑ i, F i) + (∑ i, ‖diff p v.1 i‖^2) / 4096 := by
    have e : ∑ i, F (i+offset M v.1) = ∑ i, F i := Equiv.sum_comp (Equiv.addRight _) _
    exact (sum_le_sum (s := univ) fun i _ => h v hv i).trans_eq (by
      rw [sum_add_distrib,sum_add_distrib,e,← sum_div,two_mul])
  have h₁ := hs ⟨(1,0),by simp⟩ (dir_one (.inl rfl))
  have h₂ := hs ⟨(0,1),by simp⟩ (dir_one (.inr (.inl rfl)))
  have h₃ := hs ⟨(1,-1),by simp⟩ (dir_one (.inr (.inr rfl)))
  have ht := third p
  have hk := korn p
  have hg := gradSq_nonneg p
  unfold gradSq at ht hk hg ⊢
  dsimp only at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,ht,hk,hg]

end LJ.Exp.Deformation.Piece
