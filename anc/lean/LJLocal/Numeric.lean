import LJLocal.Const
import LJ.Cert.ZetaSix

/-!
# The decimal values of `a` and `e` for the potential `(12, 6)`
-/

namespace LJ.Local

open LJ

/-- `a = 0.990193636…` and `e = -3.382123478611…`. -/
def NumericalValues : Prop :=
  (0.990193636 ≤ aLJ ∧ aLJ < 0.990193637) ∧ -3.382123478612 < eTri ∧ eTri ≤ -3.382123478611

lemma z6_sharp : 6.3758815528298 ≤ zetaA2 6 ∧ zetaA2 6 ≤ 6.3758815528299 := by
  have h := LJCheck.mem_zetaR (k := 3) (N := 4000) (by norm_num) (by norm_num)
  rw [← zetaA2_six] at h
  have hc := LJCheck.zetaSix_ok
  unfold LJCheck.zetaSixCheck at hc
  dsimp only at hc
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
  have h1 := le_of_mem h 63758815528298 10000000000000 (by exact_mod_cast hc.1)
  have h2 := ge_of_mem h 63758815528299 10000000000000 (by exact_mod_cast hc.2)
  push_cast at h1 h2
  constructor <;> linarith

lemma z12_sharp : 6.0098139279661 ≤ zetaA2 12 ∧ zetaA2 12 ≤ 6.0098139279661082 := by
  have h := LJCheck.mem_zetaR (k := 6) (N := 60) (by norm_num) (by norm_num)
  rw [← zetaA2_twelve] at h
  have h1 := le_of_mem h 60098139279661 10000000000000 (by decide +kernel)
  have h2 := ge_of_mem h 60098139279661082 10000000000000000 (by decide +kernel)
  push_cast at h1 h2
  constructor <;> linarith

theorem numericalValues : NumericalValues := by
  obtain ⟨h1, h2⟩ := z6_sharp
  obtain ⟨h3, h4⟩ := z12_sharp
  have h6 : 0 < zetaA2 6 := by linarith
  have h12 : 0 < zetaA2 12 := by linarith
  have ha := aLJ_pos
  have he : -2 * eTri * zetaA2 12 = zetaA2 6 ^ 2 := by
    rw [neg_two_eTri, A6_eq]; field_simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) ha.le ?_
    rw [aLJ_pow_six, le_div_iff₀ h6]
    refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans (le_trans ?_ h3)
    norm_num
  · refine lt_of_pow_lt_pow_left₀ 6 (by norm_num) ?_
    rw [aLJ_pow_six, div_lt_iff₀ h6]
    refine h4.trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h1 (by norm_num)))
    norm_num
  · by_contra h
    have h7 := mul_le_mul_of_nonneg_right (show 6.764246957224 ≤ -2 * eTri by linarith) h12.le
    have h8 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 6.764246957224 by norm_num)
    have h9 := pow_le_pow_left₀ h6.le h2 2
    rw [he] at h7
    have := h8.trans (h7.trans h9)
    norm_num at this
  · by_contra h
    have h7 := mul_lt_mul_of_pos_right (show -2 * eTri < 6.764246957222 by linarith) h12
    have h8 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 6.764246957222 by norm_num)
    have h9 := pow_le_pow_left₀ (by norm_num) h1 2
    rw [he] at h7
    have := h9.trans_lt (h7.trans_le h8)
    norm_num at this

end LJ.Local
