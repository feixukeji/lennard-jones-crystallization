import LJExp.Finite.Canonical
import LJLocal.CanonFree

/-!
# A trial on disjoint discs and the resulting canonical estimate

This trial is useful when the geometric error dominates `(1 + log β)/β`.
It does not yield the exponentially small bulk term of Theorem 1.10.
-/

open MeasureTheory Set Filter
open scoped Real ENNReal

namespace LJ.Exp.Finite

open Low (Ens LZ Dr)
open LowStatement (partition confs mean)

variable {N : ℕ} {κ : Type} [Fintype κ] {A β c d K : ℝ} {Λ : Set Plane}
  {U f : (Fin N → Plane) → ℝ}

lemma discs_lower [DecidableEq κ] (hb : 0 < β) (hN : Fintype.card κ = N)
    (V : (κ → Plane) → ℝ) (y : κ → Plane)
    (hperm : ∀ σ : Equiv.Perm κ, ∀ x, V (x ∘ σ) = V x)
    (hy : ∀ i u, ‖u‖ ≤ β⁻¹ → y i + u ∈ Λ)
    (hsep : ∀ i j, i ≠ j → 2 * β⁻¹ < ‖y i - y j‖)
    (hE : ∀ v : κ → Plane, (∀ i, ‖v i‖ ≤ β⁻¹) → V (y + v) - c ≤ N * d) :
    ENNReal.ofReal (Real.exp (-(2 * N * Real.log β) - β * (N * d))) ≤
      (N.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x in {x : κ → Plane | ∀ i, x i ∈ Λ},
        ENNReal.ofReal (Real.exp (-β * (V x - c))) := by
  let W := fun x => ENNReal.ofReal (Real.exp (-β * (V x - c)))
  have h := Low.cell_lower (Low.measurableSet_Dr β⁻¹) (y := y)
    (fun i u hu => hy i u (Low.mem_Dr.mp hu)) (fun i j hij u hu v hv he => by
      have h1 : y i - y j = v - u := by rw [sub_eq_sub_iff_add_eq_add, he, add_comm]
      have h2 := hsep i j hij
      rw [h1] at h2
      linarith [norm_sub_le v u, Low.mem_Dr.mp hv, Low.mem_Dr.mp hu])
    (g := W) (fun σ x => by unfold W; rw [hperm])
  rw [hN] at h
  have h1 : (∫⁻ v in {v : κ → Plane | ∀ i, v i ∈ Dr β⁻¹}, W (y + v)) ≤
      (N.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x in {x : κ → Plane | ∀ i, x i ∈ Λ}, W x := by
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le
      (Or.inl (by exact_mod_cast N.factorial_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
    exact h
  refine le_trans ?_ h1
  have h2 : (∫⁻ _v in {v : κ → Plane | ∀ i, v i ∈ Dr β⁻¹},
      ENNReal.ofReal (Real.exp (-β * (N * d)))) ≤
      ∫⁻ v in {v : κ → Plane | ∀ i, v i ∈ Dr β⁻¹}, W (y + v) := by
    refine setLIntegral_mono' (Low.measurableSet_pi (Low.measurableSet_Dr _)) fun v hv =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonpos_left (hE v fun i => Low.mem_Dr.mp (hv i)) (by linarith)
  refine le_trans ?_ h2
  rw [setLIntegral_const, Low.volume_pi_const, hN, Dr, Local.volume_disc (inv_nonneg.mpr hb.le),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    show -(2 * N * Real.log β) - β * (N * d) = -β * (N * d) + N * (-(2 * Real.log β)) by ring,
    Real.exp_add, Real.exp_nat_mul]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _) (Real.exp_pos _).le)
  rw [Real.exp_neg, show 2 * Real.log β = ((2 : ℕ) : ℝ) * Real.log β by norm_num,
    Real.exp_nat_mul, Real.exp_log hb, ← inv_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [Real.pi_gt_three])

lemma entropy_upper (h : Ens Λ U c) (hA : 0 < A) (hΛ : volume Λ ≤ ENNReal.ofReal (A * N)) :
    LZ Λ U c 0 ≤ N * (A + 1) := by
  have h₀ : A * Real.exp 1 ≤ Real.exp (A + 1) := by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp A]) (Real.exp_pos _).le
  have h₁ := Local.pow_fact (N := N) hA one_pos h₀
  rw [div_one, div_one, ← Real.exp_nat_mul] at h₁
  refine h.LZ_le le_rfl ?_
  simp only [neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, setLIntegral_const,
    one_mul, Low.volume_confs]
  rw [← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff
    (by exact_mod_cast N.factorial_ne_zero) (ENNReal.natCast_ne_top _)]
  refine (show volume Λ ^ N ≤ ENNReal.ofReal (A * N) ^ N by gcongr).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), mul_comm _ (N.factorial : ℝ≥0∞), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h₁

lemma excess_mean (h : Ens Λ U c) (hA : 0 < A) (hΛ : volume Λ ≤ ENNReal.ofReal (A * N))
    (hb : 0 < β)
    (hl : -(2 * N * Real.log β) - β * (N * d) ≤ LZ Λ U c β) :
    mean β Λ U (fun x => U x - c) ≤ N * (d + (A + 1 + 2 * Real.log β) / β) := by
  have h1 := h.jensen hb (γ := 0) le_rfl
  have h2 := entropy_upper h hA hΛ
  refine le_of_mul_le_mul_left ?_ hb
  rw [show β * (N * (d + (A + 1 + 2 * Real.log β) / β)) =
    β * (N * d) + N * (A + 1 + 2 * Real.log β) by field_simp]
  linarith

lemma defects_of_excess (h : Ens Λ U c) (hb : 0 < β) (hN : 1 ≤ N)
    (hK : 0 ≤ K) (hf : ∀ x, 0 ≤ f x)
    (hpt : ∀ᵐ x ∂volume.restrict (confs Λ N), f x * N ≤ K * (U x - c))
    (he : mean β Λ U (fun x => U x - c) ≤ N * d) : canonMean β Λ U f ≤ K * d := by
  let W := fun x => Real.exp (-β * U x)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hp := h.integral_pos hb.le
  have hi := h.integrable_pow hb 1
  simp only [pow_one] at hi
  have h1 : ∫ x in confs Λ N, (N : ℝ) * (f x * W x) ≤
      ∫ x in confs Λ N, K * ((U x - c) * W x) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
      mul_nonneg hN'.le (mul_nonneg (hf x) (Real.exp_pos _).le)) (hi.const_mul K) ?_
    filter_upwards [hpt] with x hx
    linarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ W x from (Real.exp_pos _).le)]
  rw [integral_const_mul, integral_const_mul] at h1
  refine le_of_mul_le_mul_left ?_ hN'
  have h2 : (N : ℝ) * canonMean β Λ U f ≤ K * mean β Λ U (fun x => U x - c) := by
    change (N : ℝ) * ((∫ x in confs Λ N, f x * W x) / (∫ x in confs Λ N, W x)) ≤
      K * ((∫ x in confs Λ N, (U x - c) * W x) / (∫ x in confs Λ N, W x))
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 hp.le
  exact h2.trans ((mul_le_mul_of_nonneg_left he hK).trans (le_of_eq (by ring)))

end LJ.Exp.Finite
