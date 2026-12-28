import LJExp.Trial.Uniform
import LJExp.Comparison.Scale

/-! # Converting the block estimate to a bound at a fixed spacing -/

open Set
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Trial
open LJ LJ.Low LJ.LowStatement Transport

variable {m n β μ κ t tp d α ℓ b C D B : ℝ} {χ : ℝ → ℝ}

def area (ℓ : ℝ) := √3 / 2 * ℓ ^ 2

lemma area_pos (hl : 0 < ℓ) : 0 < area ℓ := by unfold area; positivity

private lemma area_cost {M : ℕ} [NeZero M] (hl : 0 < ℓ) (hl' : ℓ ≤ b) (hd : d ≤ 1/3) :
    area (pitch (M * ℓ) (margin M)) ≤
      (M : ℝ) ^ 2 * (area ℓ + (20 * b + 100) * (M : ℝ) ^ (-d)) := by
  have hM : 1 ≤ (M : ℝ) := by exact_mod_cast NeZero.one_le
  have hM' := zero_lt_one.trans_le hM
  let q := (M : ℝ) ^ (-(1/3 : ℝ))
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num)
  have hq'' : q ≤ (M : ℝ) ^ (-d) := Real.rpow_le_rpow_of_exponent_le hM (neg_le_neg hd)
  have e : pitch (M * ℓ) (margin M) = M * (ℓ + 10 * q) := by
    have h : margin M = M * q := by
      unfold margin q
      rw [show (2/3 : ℝ) = 1 + -(1/3) by norm_num, Real.rpow_add hM', Real.rpow_one]
    rw [pitch, h]; ring
  rw [e, area, mul_pow, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h₁ : √3 / 2 ≤ 1 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h₂ : 0 ≤ (ℓ + 10 * q) ^ 2 - ℓ ^ 2 := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_right h₁ h₂
  have h₄ := mul_le_mul_of_nonneg_right hl' hq
  have h₅ := mul_le_mul_of_nonneg_left hq'' (show 0 ≤ 20*b+100 by linarith)
  unfold area
  linarith only [h₃, h₄, h₅, mul_le_mul_of_nonneg_left hq' hq]

private lemma normalize {N e X v v₀ p f g a K : ℝ} (hN : 0 < N) (hb : 1 ≤ β)
    (hv : 0 < v₀) (hv' : v₀ ≤ v) (hX : 0 ≤ X) (he : X ≤ e) (h₁ : 1 ≤ N * X)
    (hC : 0 < C) (hD : 0 < D) (hK : 0 < K) (hp : 0 ≤ p) (hB : p ≤ B)
    (hf : f - g ≤ C * e)
    (h : N * (β * (a - D * X) + g - Real.log β) - 1 ≤ β * p * (N * (v + K * X))) :
    v⁻¹ * (a + 1 / β * (f - Real.log β)) ≤
      p + (D + C + 1 + B*K) / v₀ * e := by
  have hb' := zero_lt_one.trans_le hb
  have hv'₀ := hv.trans_le hv'
  have hB' := hp.trans hB
  have he' := hX.trans he
  have h₂ : f - g ≤ β * (C * e) :=
    hf.trans (le_mul_of_one_le_left (by positivity) hb)
  have h₃ : 1 ≤ N * β * e := h₁.trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (he.trans
      (le_mul_of_one_le_left he' hb)) hN.le)
  have h₄ : p * (K * X) ≤ B * (K * e) := by gcongr
  have h₅ : a + 1 / β * (f - Real.log β) ≤ v * p + (D + C + 1 + B*K) * e := by
    apply le_of_mul_le_mul_left _ (show 0 < N * β by positivity)
    rw [mul_add (N * β) a, ← mul_assoc (N * β) (1 / β), mul_assoc N β (1 / β),
      mul_one_div_cancel hb'.ne', mul_one]
    linarith only [h, h₃, mul_le_mul_of_nonneg_left h₂ hN.le,
      mul_le_mul_of_nonneg_left he (show 0 ≤ N * β * D by positivity),
      mul_le_mul_of_nonneg_left h₄ (show 0 ≤ N * β by positivity)]
  rw [inv_mul_le_iff₀ hv'₀, mul_add]
  refine h₅.trans (add_le_add le_rfl ?_)
  rw [← mul_assoc, ← mul_div_assoc]
  apply mul_le_mul_of_nonneg_right _ he'
  rw [le_div_iff₀ hv, mul_comm _ v₀]
  exact mul_le_mul_of_nonneg_right hv' (by positivity)

private lemma period_cost (ha : 0 < α) (hb : 0 ≤ β) (hd : 0 < d) (hd' : d ≤ 1/3) :
    let M := period α β
    (M : ℝ) ^ (-d) ≤ Real.exp (-(α*d) * β) ∧ 1 ≤ (M : ℝ) ^ 2 * (M : ℝ) ^ (-d) := by
  intro M
  have hM : 1 ≤ (M : ℝ) := by exact_mod_cast NeZero.one_le
  refine ⟨(Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (period_lower ha hb)
    (neg_nonpos.mpr hd.le)).trans_eq ?_, ?_⟩
  · rw [← Real.exp_mul]; congr 1; ring
  · rw [← Real.rpow_two, ← Real.rpow_add (zero_lt_one.trans_le hM)]
    exact Real.one_le_rpow hM (by linarith)

/-- Uniform at a given spacing. The upper bound `B` controls only the area
lost to corridors; it may be taken from `PressureSize.pressure_bounded`. -/
theorem branch_of_block (hn : 2 < n) (hm : n < m) (htp : 1 < tp) (ht : t ∈ Icc (1/2) tp)
    (hb : 1 ≤ β) (ha : 0 < α) (hd : 0 < d) (hd' : d ≤ 1/3)
    (hC : 0 < C) (hD : 0 < D) (hB : pressure m n β μ ≤ B)
    (hf : |fBeta m n χ κ β (ell m n t) -
      physicalFree m n β (ell m n t) κ (period α β)| ≤ C * Real.exp (-(α/3) * β))
    (h : let M := period α β
         let ℓ := ell m n t
         ENNReal.ofReal (Real.exp (trialLog m n β μ ℓ κ (D * (M : ℝ) ^ (-d)) M)) ≤
           cI (patch (M * ℓ) (margin M)) (gW m n β μ)) :
    refBranch m n χ κ β μ t ≤ pressure m n β μ +
      (D + C + 1 + B * (20 * (2 * Gen.spacing m n) + 100)) / area (ell m n tp) *
        Real.exp (-(α*d) * β) := by
  let M := period α β
  let ℓ := ell m n t
  have hb' := zero_lt_one.trans_le hb
  have hp := pressure_nonneg hn hm hb' μ
  have ht' : 0 < t := by linarith [ht.1]
  obtain ⟨hl,hl'⟩ := Comparison.spacing_bounds hn hm ht.1
  have hv := ell_pos hn hm (show 0 < tp by linarith)
  have hv' : area (ell m n tp) ≤ area ℓ := by
    unfold area
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le (Vibration.ell_lower hn hm ht' ht.2) 2)
      (by positivity)
  have hM : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have h₁ := patch_pressure hn hm hb' (mul_pos hM hl) (margin_one M) h
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (area_cost hl hl' hd' (M := M))
    (mul_nonneg hb'.le hp))
  rw [trialLog, latEnergy_ell hn hm ht'] at h₂
  have h₃ := (le_abs_self _).trans (hf.trans (mul_le_mul_of_nonneg_left
    (Comparison.exp_mono (show α*d ≤ α/3 by nlinarith) hb'.le) hC.le))
  obtain ⟨h₄,h₅⟩ := period_cost ha hb'.le hd hd'
  have hs := Gen.spacing_pos hn hm
  exact normalize (sq_pos_of_pos hM) hb (area_pos hv) hv' (by positivity)
    h₄ h₅ hC hD (by positivity) hp hB h₃ h₂

end LJ.Exp.Trial
