import LJExp.Deformation.Finite.Gradient

/-! # Absorbing the boundary, pins and finite-period error -/

open Filter Set
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation.Piece
open LJ Pinned
open Vibration hiding H

lemma period_large (B : ℕ) : 4 ≤ period (B^6) := by unfold period; omega

lemma period_bounds (B : ℕ) (hB : 1 ≤ B) :
    (B:ℝ) ≤ side (B^6) / 4 ∧ (B:ℝ)^2 * rate (B^6) ≤ 1 ∧
      H (period (B^6)) ≤ (7 + Real.log 200) * H B := by
  have hb : 1 ≤ (B:ℝ) := by exact_mod_cast hB
  have hb' := zero_lt_one.trans_le hb
  have h₁ : (B:ℝ) ≤ (B:ℝ)^6 := le_self_pow₀ hb (by norm_num)
  have he : side (B^6) = 100 * ((B:ℝ)^6 + 1) := by unfold side; push_cast; rfl
  have h₂ : (B:ℝ)^6 ≤ side (B^6) := by rw [he]; linarith
  refine ⟨by rw [he]; linarith,?_,?_⟩
  · have h₃ := Real.rpow_le_rpow_of_nonpos (by positivity) h₂ (by norm_num : -(1/3:ℝ) ≤ 0)
    refine (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hb'.le,show (↑(6:ℕ):ℝ) * -(1/3) = -2 by norm_num,
      Real.rpow_neg hb'.le,Real.rpow_two,mul_inv_cancel₀ (by positivity)]
  · have h₃ := Real.log_le_log (side_pos (B^6))
      (show side (B^6) ≤ 200 * (B:ℝ)^6 by rw [he]; linarith)
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,side_eq] at h₃
    have h₄ := Real.log_nonneg hb
    have h₅ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 200)
    unfold H
    push_cast at h₃ ⊢
    nlinarith

lemma fits_period {B N : ℕ} {z : Fin N → Low.Site} (hB : 1 ≤ B)
    (h : ∀ i j, ‖triPoint 1 (z j-z i)‖ ≤ B) : fits (period (B^6)) z :=
  fun i j => (h i j).trans (period_bounds B hB).1

private lemma absorb {B : ℕ} {l k X C D f q : ℝ} (hB : 1 ≤ B) (hC : 0 < C) (hD : 0 < D)
    (hl : 0 ≤ l) (hl' : l ≤ (B:ℝ)^2) (hk : 1 ≤ k) (hX : X ≤ 14*k)
    (hf : |q-f| ≤ D * rate (B^6)) :
    l*q + C*X*H (period (B^6)) ≤ l*f + (14*C*(7+Real.log 200)+D)*k*H B := by
  let inst : NeZero B := ⟨by omega⟩
  obtain ⟨-,hr,hh⟩ := period_bounds B hB
  have h₁ := (mul_le_mul_of_nonneg_right hl' (Vibration.rate_pos _).le).trans hr
  have h₂ := mul_le_mul hX hh (zero_le_one.trans (H_one _)) (by linarith)
  have h₃ := one_le_mul_of_one_le_of_one_le hk (H_one B)
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hf).2 hl,
    mul_le_mul_of_nonneg_left (h₁.trans h₃) hD.le, mul_le_mul_of_nonneg_left h₂ hC.le]

lemma price {B N R : ℕ} {I : Type} [Fintype I] {z : Fin N → Low.Site} {e : I ↪ Fin N}
    {C D f q : ℝ} {p : Fin N → Plane} (hB : 1 ≤ B) (hC : 0 < C) (hD : 0 < D)
    (hz : Function.Injective z) (hfit : fits (period (B^6)) z)
    (hN : N ≤ B^2) (he : Fintype.card I < N) (hR : 4 ≤ R) (hf : filled R z e)
    (hp : ∀ i, i ∉ Set.range e → ‖p i‖ ≤ 1) (hlim : |q-f| ≤ D * rate (B^6)) :
    let M := period (B^6)
    let P := active M z e
    let u := lift M z p
    count P * q + C * (boundary P + gradSq u + pinCost P u + count P / (M:ℝ)^2) * H M ≤
      Fintype.card I * f + (14*C*(7+Real.log 200)+D) *
        ((N:ℝ)-Fintype.card I+gradCost z p) * (1 + Real.log B) := by
  intro M P u
  have ha := addr_inj hz hfit
  have h₁ := boundary_pins P (occupied M z) (active_occupied M z e) (filled_collar M hf) hR
  have he' : count P = (Fintype.card I : ℝ) := active_count e ha
  have hk : (Fintype.card I : ℝ) + 1 ≤ N := by exact_mod_cast he
  have hg := gradCost_nonneg z p
  have h₂ : gradSq u ≤ 2 * gradCost z p + 8 * ((N:ℝ)-Fintype.card I) :=
    grad_lift hz hfit (period_large B) hR hf hp
  have h₃ : pinCost P u ≤ (N:ℝ)-Fintype.card I := pinCost_le ha hp
  have h₄ : count P / (M:ℝ)^2 ≤ 1 := by
    have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
    have hout : 0 ≤ count (outside P) := Nat.cast_nonneg _
    exact (div_le_one (by positivity)).mpr (by linarith [count_add P])
  rw [show (∑ i, pin P (occupied M z) i) = (N:ℝ) - Fintype.card I from pin_count e ha] at h₁
  rw [he'] at h₄ ⊢
  exact absorb hB hC hD (Nat.cast_nonneg _) (by exact_mod_cast he.le.trans hN)
    (by linarith) (by linarith) hlim

end LJ.Exp.Deformation.Piece
