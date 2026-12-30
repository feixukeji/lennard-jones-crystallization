import LJExp.Finite.Exact.Physical
import LJExp.Finite.Tests

/-! # Trial pieces at the two length scales in Theorem 1.10 -/

open Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Vibration Pinned
open LJ.Low (Site)

def power (short : Bool) (β : ℝ) := if short then √β else β

variable {α β a c κ ℓ m n tp D u : ℝ} {χ : ℝ → ℝ}

private lemma test {M : ℕ} [NeZero M] (short : Bool)
    (hb : 1 ≤ β) (ha : 0 < a) (hl : a ≤ ℓ) (hk : 0 < κ) (hc : 0 < c)
    (h₁ : Real.log 128 ≤ Pinned.H M) (h₂ : Pinned.H M ≤ power short β)
    (h₃ : 3 * Pinned.H M ≤ min c 1 / 128 * (κ*a/8)^2 * power short β) :
    32 * (M:ℝ)^2 * Real.exp (-penalty short c M * (κ*√β*ℓ/8)^2) ≤ 1/4 := by
  have hM : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hp := zero_lt_one.trans_le hb
  have hh := zero_lt_one.trans_le (H_one M)
  have h₄ : (κ*a/8)^2 * β ≤ (κ*√β*ℓ/8)^2 := by
    rw [show (κ*√β*ℓ/8)^2 = (κ*ℓ/8)^2*β by
      linear_combination (κ*ℓ/8)^2 * Real.sq_sqrt hp.le]
    gcongr
  have h₅ : 3*Pinned.H M ≤ penalty short c M * (κ*√β*ℓ/8)^2 := by
    cases short
    · change 3*Pinned.H M ≤ c/4 * _
      change 3*Pinned.H M ≤ _ * β at h₃
      refine h₃.trans ?_
      rw [mul_assoc]
      exact mul_le_mul (by linarith [min_le_left c 1]) h₄ (by positivity) (by positivity)
    · change 3*Pinned.H M ≤ min c 1/(128*Pinned.H M) * _
      change 3*Pinned.H M ≤ _ * √β at h₃
      change Pinned.H M ≤ √β at h₂
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h₆ := mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg β)
      rw [mul_assoc _ √β, Real.mul_self_sqrt hp.le] at h₆
      linarith only [h₆,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 3*Pinned.H M by positivity),
        mul_le_mul_of_nonneg_left h₄ (lt_min hc one_pos).le]
  rw [show 32 * (M:ℝ)^2 = Real.exp (Real.log 128 + 2*Real.log M) / 4 by
    rw [Real.exp_add,Real.exp_log (by norm_num),two_mul,Real.exp_add,Real.exp_log hM]; ring,
    div_mul_eq_mul_div,div_le_div_iff_of_pos_right (by norm_num),← Real.exp_add,Real.exp_le_one_iff]
  unfold Pinned.H at *
  linarith

private lemma auxiliary (ha : 0 < α) (hD : 0 < D) (b : ℕ) :
    ∀ᶠ v : ℝ in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ cap α v →
      ∃ j : ℕ, b ≤ j ∧ D*u ≤ (j:ℝ)+1 ∧ Real.log 128 ≤ Pinned.H (period j) ∧
        Pinned.H (period j) ≤ 4 * (α*v) ∧ rate j ≤ 1/u := by
  have ht : Tendsto (fun v : ℝ => α*v) atTop atTop := tendsto_id.const_mul_atTop ha
  filter_upwards [ht.eventually_ge_atTop (1+Real.log 200), ht.eventually_ge_atTop (Real.log 128),
    ht.eventually_ge_atTop (Real.log D),ht.eventually_ge_atTop b,
    eventually_ge_atTop 1] with v h₁ h₂ h₃ h₄ hv u hu hu'
  have hv' := zero_lt_one.trans_le hv
  have hu₀ := zero_lt_one.trans_le hu
  have h₅ : Real.log u ≤ α*v :=
    (Real.log_le_iff_le_exp hu₀).mpr (hu'.trans (Nat.floor_le (Real.exp_pos _).le))
  let x := Real.exp (3*(α*v))
  let j := ⌊x⌋₊
  have hj : x ≤ (j:ℝ)+1 := (Nat.lt_floor_add_one x).le
  have hx : 1 ≤ x := Real.one_le_exp (by positivity)
  have he : side j = 100*((j:ℝ)+1) := by unfold side; push_cast; rfl
  have hl : x ≤ side j := by rw [he]; linarith
  have h₆ : 3*(α*v) ≤ Real.log (side j) := (Real.le_log_iff_exp_le (side_pos j)).mpr hl
  refine ⟨j,Nat.le_floor ?_,?_,?_,?_,?_⟩
  · exact le_trans (by linarith [mul_pos ha hv'] : (b:ℝ) ≤ 3*(α*v)+1) (Real.add_one_le_exp _)
  · refine le_trans ?_ hj
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul hD.ne' hu₀.ne']
    linarith [mul_pos ha hv']
  · rw [Pinned.H,← side_eq]; linarith [mul_pos ha hv']
  · have h₇ : side j ≤ 200*x := by
      rw [he]; linarith [show (j:ℝ) ≤ x from Nat.floor_le (zero_le_one.trans hx)]
    have h₈ := Real.log_le_log (side_pos j) h₇
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hx).ne',show Real.log x = _ from
      Real.log_exp (3*(α*v))] at h₈
    rw [Pinned.H,← side_eq]; linarith
  · rw [rate,Real.rpow_neg (side_pos j).le,one_div u,inv_le_inv₀
      (Real.rpow_pos_of_pos (side_pos j) _) hu₀,← Real.log_le_log_iff hu₀
        (Real.rpow_pos_of_pos (side_pos j) _),Real.log_rpow (side_pos j)]
    linarith

/-- The log error for one nonempty piece is bounded by the two directional
exit counts times `C β`, plus `C N/u`. No regularity of the shape is needed. -/
theorem trial_piece (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η₀ C : ℝ, 0 < κ₀ ∧ κ₀ ≤ 1/100 ∧ 0 < η₀ ∧ η₀ ≤ 1/2 ∧ 0 < C ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ α : ℝ, 0 < α ∧
    ∀ D : ℝ, 0 < D → ∃ β₀ : ℝ, 1 ≤ β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ t ∈ Icc (1-η₀) tp, ∀ short : Bool,
    ∀ u : ℝ, 1 ≤ u → u ≤ cap α (power short β) →
    ∀ S : Finset Site, S.Nonempty → (∀ p ∈ S, ∀ q ∈ S, ‖triPoint 1 (p-q)‖ ≤ D*u) →
    ∀ {N : ℕ} (e : Fin N ≃ S),
      let ℓ := ell m n t
      ee (N * (fBeta m n χ κ β ℓ - Real.log β) - C * (edges S * β + N/u)) ≤
        integralPiece short m n κ β ℓ (Subtype.val ∘ e) := by
  obtain ⟨k,η,c,C,hk,hk',he,he',hc,hC,h⟩ := physical_piece hn hm hχ htp
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  let a := ell m n tp
  have ha : 0 < a := ell_pos hn hm (by linarith)
  refine ⟨k,η,C,hk,hk',he,he',hC,?_⟩
  intro κ hκ hκ'
  let γ := min c 1 / 128 * (κ*a/8)^2
  let α := min (1/4) (γ/12)
  have hα : 0 < α := by unfold α γ; positivity
  refine ⟨α,hα,?_⟩
  intro D hD
  obtain ⟨B,hB⟩ := eventually_atTop.mp (auxiliary hα hD b)
  refine ⟨(max 1 B)^2,one_le_pow₀ (le_max_left _ _),?_⟩
  intro β hβ t ht short u hu hu' S hS hd N e ℓ
  have hβ' := (one_le_pow₀ (le_max_left _ _)).trans hβ
  have hs : √β ≤ β := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have hv : B ≤ power short β ∧ power short β ≤ β := by
    have h₁ := (le_max_right _ _).trans (Real.le_sqrt_of_sq_le hβ)
    cases short
    · exact ⟨h₁.trans hs,le_rfl⟩
    · exact ⟨h₁,hs⟩
  obtain ⟨j,hj,hj',h₁,h₂,h₃⟩ := hB _ hv.1 u hu hu'
  have hv₀ : 0 ≤ power short β := by cases short; exact zero_le_one.trans hβ'; exact Real.sqrt_nonneg _
  have h₄ : Pinned.H (period j) ≤ power short β := by
    linarith only [h₂,mul_le_mul_of_nonneg_right (show α ≤ 1/4 from min_le_left _ _) hv₀]
  have h₅ : 3 * Pinned.H (period j) ≤ γ * power short β := by
    linarith only [h₂,mul_le_mul_of_nonneg_right (show α ≤ γ/12 from min_le_right _ _) hv₀]
  have hl : a ≤ ℓ := ell_lower hn hm (by linarith [ht.1]) ht.2
  refine (ee_mono ?_).trans (hb j hj hκ hκ' (zero_lt_one.trans_le hβ') ht short
    (test short hβ' ha hl hκ hc h₁ h₄ h₅) hS e (fun i k =>
      (hd _ (e i).2 _ (e k).2).trans hj'))
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (h₄.trans hv.2) (edges_nonneg S)) ?_) hC.le) _
  simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left h₃
    (Nat.cast_nonneg (α := ℝ) N)

end LJ.Exp.Finite.Exact
