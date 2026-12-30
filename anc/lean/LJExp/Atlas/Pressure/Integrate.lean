import LJExp.Atlas.Pressure.Transfer
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Integration in the mass parameter and the logarithmic scale count -/

open Filter MeasureTheory Set
open scoped Classical Interval
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration LJ.Exp.Euclidean

variable {δ x a b c : ℝ}

lemma profile_min (hd : 0 < δ) (hx : 0 < x) :
    profile δ x = 1/(√x * max 1 (√x*x^δ)) := by
  unfold profile
  split
  · rename_i h
    rw [max_eq_left ((mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (Real.rpow_le_one hx.le h hd.le)).trans (Real.sqrt_le_one.mpr h)),mul_one]
  rename_i h
  have h' := le_of_not_ge h
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr h')
    (Real.one_le_rpow h' hd.le)),← mul_assoc,Real.mul_self_sqrt hx.le]

lemma profile_cont (hd : 0 < δ) (hx : 0 < x) : ContinuousAt (profile δ) x := by
  have he : profile δ =ᶠ[nhds x] fun y => 1/(√y * max 1 (√y*y^δ)) :=
    (lt_mem_nhds hx).mono fun _ hy => profile_min hd hy
  rw [continuousAt_congr he]
  have : 0 < √x * max 1 (√x*x^δ) := by positivity
  fun_prop (disch := first | positivity | exact this.ne' | exact Or.inl hx.ne')

lemma profile_int (hd : 0 < δ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (profile δ) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact fun x hx => (profile_cont hd (ha.trans_le hx.1)).continuousWithinAt

lemma profile_integral (hd : 0 < δ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, profile δ x) ≤ 2+1/δ := by
  have hm : 0 < min a 1 := lt_min ha one_pos
  have hl := min_le_right a (1:ℝ)
  have hr := le_max_right b (1:ℝ)
  refine (intervalIntegral.integral_mono_interval (min_le_left a 1) hab (le_max_left b 1)
    ?_ (profile_int hd hm (hl.trans hr))).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (profile_pos δ (hm.trans hx.1)).le
  rw [← intervalIntegral.integral_add_adjacent_intervals (profile_int hd hm hl)
    (profile_int hd one_pos hr)]
  refine add_le_add ?_ ?_
  · have he : EqOn (profile δ) (fun x : ℝ => x^(-(1/2:ℝ))) [[min a 1,1]] := by
      rw [uIcc_of_le hl]
      intro x hx
      dsimp only
      rw [profile,ite_eq_left hx.2,Real.sqrt_eq_rpow,Real.rpow_neg (hm.le.trans hx.1),one_div]
    rw [intervalIntegral.integral_congr he,integral_rpow (Or.inl (by norm_num))]
    rw [Real.one_rpow,div_le_iff₀ (by norm_num)]
    linarith only [Real.rpow_pos_of_pos hm (-(1/2:ℝ)+1)]
  have he : EqOn (profile δ) (fun x : ℝ => x^(-(1+δ))) [[1,max b 1]] := by
    rw [uIcc_of_le hr]
    intro x hx
    dsimp only
    rcases hx.1.eq_or_lt with h|h
    · subst x; simp [profile]
    rw [profile,ite_eq_right (not_le.mpr h),Real.rpow_neg (by linarith),
      Real.rpow_add (by linarith),Real.rpow_one,one_div]
  have hn : (0:ℝ) ∉ [[1,max b 1]] := by rw [uIcc_of_le hr]; simp
  rw [intervalIntegral.integral_congr he,integral_rpow (Or.inr ⟨by linarith,hn⟩),
    Real.one_rpow,show -(1+δ)+1 = -δ by ring,div_neg,← neg_div]
  exact div_le_div_of_nonneg_right (by linarith [Real.rpow_pos_of_pos (one_pos.trans_le hr) (-δ)]) hd.le

lemma rescaled_int (hd : 0 < δ) (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) :
    IntervalIntegrable (fun x => c*profile δ (x*c)) volume a b ∧
    (∫ x in a..b, c*profile δ (x*c)) ≤ 2+1/δ := by
  constructor
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    intro x hx
    have hf : ContinuousAt (fun y => y*c) x := by fun_prop
    exact (continuousAt_const.mul ((profile_cont hd (mul_pos (ha.trans_le hx.1) hc)).comp
      (f := fun y => y*c) hf)).continuousWithinAt
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_right _ hc.ne',
    smul_eq_mul,mul_inv_cancel_left₀ hc.ne']
  exact profile_integral hd (mul_pos ha hc) (mul_le_mul_of_nonneg_right hab hc.le)

def depthCount (M : ℕ) := Nat.log 2 M + 1
def countCost := 1 + 1 / Real.log 2

lemma countCost_pos : 0 < countCost := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold countCost; positivity

lemma count_depth (M : ℕ) [NeZero M] :
    1 ≤ depthCount M ∧ M ≤ 2^depthCount M ∧ (depthCount M:ℝ) ≤ countCost * Pinned.H M := by
  have hm := NeZero.pos M
  unfold depthCount
  refine ⟨by omega,(Nat.lt_pow_succ_log_self (by decide) M).le,?_⟩
  have h : (2:ℝ)^Nat.log 2 M ≤ M := by exact_mod_cast Nat.pow_log_le_self 2 hm.ne'
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h'
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hh := Real.log_nonneg (show 1 ≤ (M:ℝ) by exact_mod_cast hm)
  unfold countCost Pinned.H
  push_cast
  field_simp
  nlinarith only [h',mul_nonneg hp.le hh]

end LJ.Exp.Atlas.Pressure
