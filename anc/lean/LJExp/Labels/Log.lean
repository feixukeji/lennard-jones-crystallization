import LJExp.Labels.Binary
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A logarithmic budget independent of the number of bad sites -/

open Real
noncomputable section
namespace LJ.Exp.Labels

lemma width_log (n : ℕ) : (width n : ℝ) ≤ 1 + 2*log (n+1) := by
  have h : (2:ℝ)^n.log2 ≤ n+1 := by
    by_cases hn : n = 0
    · subst n; norm_num [Nat.log2]
    exact_mod_cast (Nat.log2_self_le hn).trans (Nat.le_succ _)
  have ht := log_le_log (by positivity) h
  rw [log_pow] at ht
  have ha : 1/2 ≤ log 2 := by
    have h1 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h1
    linarith
  unfold width; push_cast
  linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n.log2)]

def budget (D : ℝ) := 20 + 4*D

variable {B D : ℝ}

lemma half_log (hB : 1 ≤ B) : 1/2 ≤ log (2*B) := by
  have h1 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h1
  linarith [log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 2*B by linarith)]

lemma cap_log (hB : 1 ≤ B) (hD : 1 ≤ D) :
    2 + 2*log (D*B^2) ≤ budget D * log (2*B) := by
  have h0 : 0 < B := by linarith
  have h1 : 0 < D := by linarith
  rw [log_mul h1.ne' (by positivity),log_pow]
  unfold budget
  have h2 := half_log hB
  push_cast
  linarith [log_le_sub_one_of_pos h1,mul_le_mul_of_nonneg_left h2 h1.le,
    log_le_log h0 (show B ≤ 2*B by linarith)]

lemma width_small (hB : 1 ≤ B) (hD : 1 ≤ D) {n : ℕ} (hn : (n : ℝ)+1 ≤ D*B^2) :
    (width n : ℝ)+1 ≤ budget D * log (2*B) := by
  linarith [width_log n,log_le_log (by positivity) hn,cap_log hB hD]

/-- A good anchor has a full return record. In a very crowded box the
address width may depend on `k`, but the number `g` of such records is
at most the packing bound. This absorbs the surplus in `O(k)` bits. -/
lemma width_many (hB : 1 ≤ B) (hD : 1 ≤ D) {n : ℕ} {g k : ℝ}
    (hg : 0 ≤ g) (hgk : g ≤ k) (hcap : g ≤ D*B^2)
    (hn : (n:ℝ)+1 ≤ D*B^2 + 6*k) :
    (width n : ℝ)*g ≤ (budget D + 24)*log (2*B)*k := by
  have hb : 0 < B := by linarith
  have hd : 0 < D := by linarith
  have hk := hg.trans hgk
  have hc : 0 < D*B^2 := by positivity
  have h1 := log_le_sub_one_of_pos (by positivity : 0 < ((n:ℝ)+1)/(D*B^2))
  rw [log_div (by positivity) hc.ne'] at h1
  have h2 : log ((n:ℝ)+1) - log (D*B^2) ≤ 6*k/(D*B^2) := by
    apply h1.trans
    rw [sub_le_iff_le_add, ← div_self hc.ne', ← add_div, div_le_div_iff_of_pos_right hc]
    rw [div_self hc.ne']
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 hg
  have h4 : (6*k/(D*B^2))*g ≤ 6*k := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hc]
    exact mul_le_mul_of_nonneg_left hcap (by positivity)
  have h5 := mul_le_mul_of_nonneg_right (cap_log hB hD) hg
  have h6 := half_log hB
  have h7 := mul_le_mul_of_nonneg_left hgk (mul_nonneg (show 0 ≤ budget D by
    unfold budget; linarith) (show 0 ≤ log (2*B) by linarith))
  linarith [mul_le_mul_of_nonneg_right (width_log n) hg,mul_le_mul_of_nonneg_right h6 hk]

end LJ.Exp.Labels
