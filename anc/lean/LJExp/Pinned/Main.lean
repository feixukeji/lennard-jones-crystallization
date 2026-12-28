import LJExp.Pinned.Finite

/-! # Upper vibrational comparison for an exact lattice with holes

* `torus_upper`: arbitrary pins on the actual torus, no mass on the free space.
* `lattice_upper`: finite labelled configurations in any common orthogonal
  frame, with the original `Comparison.vibrationEnergy` and `fBeta`.

For a piece of diameter at most `B` with at most `B²` sites use auxiliary
index `B⁶`. Its entire finite-period error is bounded by a constant, while
the logarithmic cost per pin is still `O(1+log B)`.
-/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration

variable {m n tp : ℝ} {χ : ℝ → ℝ}

/-- The log integral on the massless pinned slice is bounded by the free
site count times the massive log integral per site plus `C k (1+log M)`. -/
theorem torus_upper (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η₀ C : ℝ, 0 < κ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1/2 ∧ 0 < C ∧
      ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] {κ β t : ℝ},
        0 < κ → κ ≤ κ₀ → 0 < β → t ∈ Icc (1-η₀) tp →
        ∀ (P : Tor M → Prop) [DecidablePred P] [Nonempty (Subtype (outside P))],
        ∃ L : Field P →L[ℝ] ℝ,
          (∫⁻ x, ENNReal.ofReal (Real.exp (-(Kper m n χ κ β (ell m n t) M (extend P x) + L x)))) ≤
            ENNReal.ofReal (Real.exp (count P * free m n χ κ β (ell m n t) M +
              C * count (outside P) * H M)) := by
  obtain ⟨k,e,C,hk,he,he',hC,_,_,h⟩ := uniform_cut hn hm hχ htp
  refine ⟨k,e,9*C,hk,he,he',by positivity,?_⟩
  filter_upwards [h] with M hm'
  intro inst κ β t hκ hκ' hb ht P dec pin
  obtain ⟨L,hL⟩ := hm' hκ hκ' hb ht P (fun _ _ => False)
    (fun _ _ h => h.elim) (fun _ _ h => h.elim)
  have hM : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hp : 1 ≤ count (outside P) := by unfold count; exact_mod_cast Fintype.card_pos
  have h₁ : count P / (M:ℝ)^2 ≤ 1 := (div_le_one (by positivity)).mpr
    (by linarith [count_add P])
  simp only [cutEnergy,deleted,ite_false,Finset.sum_const_zero,mul_zero,sub_zero] at hL
  refine ⟨L,hL.trans (ee_mono (add_le_add le_rfl ?_))⟩
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (H_one _))
  linarith only [mul_le_mul_of_nonneg_left
    (show boundary P + count P / (M:ℝ)^2 ≤ 9 * count (outside P) by
      linarith [boundary_le P]) hC.le]

private lemma aux_period (B : ℕ) (hB : 1 ≤ B) :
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

private lemma absorb {l k C : ℝ} {B : ℕ} (hB : 1 ≤ B) (hC : 0 < C)
    (hl : l ≤ (B:ℝ)^2) (hk : 1 ≤ k) :
    C * ((k+1)*H (period (B^6)) + l * rate (B^6)) ≤
      (C * (2*(7+Real.log 200)+1)) * k * H B := by
  let inst : NeZero B := ⟨by omega⟩
  have h₁ := H_one B
  have h₂ := H_one (period (B^6))
  obtain ⟨-,hr,hh⟩ := aux_period B hB
  have h₃ := (mul_le_mul_of_nonneg_right hl (Vibration.rate_pos _).le).trans hr
  have h₄ := mul_le_mul (show k+1 ≤ 2*k by linarith) hh (by linarith) (by linarith)
  have h₅ : 1 ≤ k * H B := one_le_mul_of_one_le_of_one_le hk h₁
  rw [mul_assoc C _ k, mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  linarith only [h₃,h₄,h₅]

/-- Upper direction of `eq:compare` for a finite perfect lattice. `e` lists the
free labels, `T` extends by zero, and `filled` requires the fixed-width collar
about each free site. `U` allows rotations and reflections, and `Y` may be
translated. The term involving the area defect vanishes on this lattice. -/
theorem lattice_upper (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η₀ C : ℝ, 0 < κ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1/2 ∧ 0 < C ∧ ∃ R : ℕ, 4 ≤ R ∧
      ∀ᶠ B : ℕ in atTop, ∀ {κ β t : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < β → t ∈ Icc (1-η₀) tp →
      ∀ {I : Type} [Fintype I] {N : ℕ} {z : Fin N → Low.Site}, Function.Injective z →
      N ≤ B ^ 2 → (∀ i j, ‖triPoint 1 (z j - z i)‖ ≤ B) →
      ∀ (e : I ↪ Fin N), Fintype.card I < N → filled R z e →
      ∀ T : (I → Plane) →L[ℝ] (Fin N → Plane), (∀ x i, T x (e i) = x i) →
      (∀ x i, i ∉ Set.range e → T x i = 0) →
      ∀ (Y : Fin N → Plane) (U : Plane ≃ₗᵢ[ℝ] Plane),
        (∀ i j, Y i - Y j = U (triPoint (ell m n t) (z i - z j))) →
        ∃ L : (I → Plane) →L[ℝ] ℝ,
          (∫⁻ x, ENNReal.ofReal (Real.exp (-(Comparison.vibrationEnergy m n χ κ β Y (T x) + L x)))) ≤
            ENNReal.ofReal (Real.exp (Fintype.card I * fBeta m n χ κ β (ell m n t) +
              C * ((N:ℝ) - Fintype.card I) * (1 + Real.log B))) := by
  obtain ⟨k,e,C,hk,he,he',hC,R,hR,h⟩ := finite_upper hn hm hχ htp
  have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 200)
  refine ⟨k,e,C*(2*(7+Real.log 200)+1),hk,he,he',by positivity,R,hR,?_⟩
  have ht : Tendsto (fun B : ℕ => B^6) atTop atTop := tendsto_pow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 1,ht.eventually h] with B hB h₁
  intro κ β t hκ hκ' hb ht' I inst N z hz hN hd a ha hf T hT h₀ Y U hy
  have hfit : fits (period (B^6)) z := fun i j => (hd i j).trans (aux_period B hB).1
  obtain ⟨L,hL⟩ := h₁ hκ hκ' hb ht' hz hfit a ha hf T hT h₀ Y U hy
  have hl : (Fintype.card I : ℝ) ≤ (B:ℝ)^2 := by exact_mod_cast ha.le.trans hN
  have hp : (Fintype.card I : ℝ) + 1 ≤ N := by exact_mod_cast ha
  exact ⟨L,hL.trans (ee_mono (add_le_add le_rfl (absorb hB hC hl (by linarith))))⟩

end LJ.Exp.Pinned
