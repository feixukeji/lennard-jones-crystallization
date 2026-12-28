import LJExp.Statements
import LJLocal.GenUpper

/-!
# The cut estimate of Section 12

The side `u` is real, even when the upper cutoff is an integer. We sum over all
shells before passing to the limit. This also gives summability of the cut cost.
-/

open Filter Topology

namespace LJ.Exp.Finite

variable {n u v : ℝ}

lemma inv_le_bn (n : ℝ) (hu : 1 ≤ u) : 1 / u ≤ bn n u := by
  unfold bn
  split_ifs with hn h3
  · rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.log_nonneg hu)) (by linarith)
  · exact le_rfl

lemma bn_pos (n : ℝ) (hu : 1 ≤ u) : 0 < bn n u :=
  lt_of_lt_of_le (by have : 0 < u := by linarith
                     positivity) (inv_le_bn n hu)

lemma tail_le_bn (n : ℝ) (hu : 1 ≤ u) : u ^ (2 - n) ≤ bn n u := by
  by_cases hn : n < 3
  · simp [bn, hn]
  refine le_trans ?_ (inv_le_bn n hu)
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)

@[simp] lemma bn_one (n : ℝ) : bn n 1 = 1 := by
  unfold bn
  split_ifs <;> simp

lemma bn_antitone (hn : 2 < n) (hu : 1 ≤ u) (huv : u ≤ v) : bn n v ≤ bn n u := by
  have hp : 0 < u := by linarith
  have hq := hp.trans_le huv
  unfold bn
  split_ifs
  · exact Real.rpow_le_rpow_of_nonpos hp huv (by linarith)
  · have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne', le_sub_iff_add_le,
      le_div_iff₀ hp] at h
    rw [div_le_div_iff₀ hq hp]
    nlinarith [mul_le_mul_of_nonneg_right huv (Real.log_nonneg hu)]
  · exact one_div_le_one_div_of_le hp huv

/-- The sum over the layers up to distance `u`. -/
theorem layers (hn : 2 < n) : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u →
    ∑ j ∈ Finset.Icc 1 ⌊u⌋₊, (j : ℝ) ^ (2 - n) ≤ C * (u * bn n u) := by
  rcases lt_trichotomy n 3 with h | rfl | h
  · have hp : 0 < 3 - n := by linarith
    refine ⟨1 + 1 / (3 - n), by positivity, fun u hu => ?_⟩
    have hu0 : 0 < u := by linarith
    let r := ⌊u⌋₊
    have hr : 1 ≤ r := Nat.le_floor (by simpa using hu)
    have hru : (r : ℝ) ≤ u := Nat.floor_le hu0.le
    have ha : AntitoneOn (fun x : ℝ => x ^ (2 - n)) (Set.Icc ((1 : ℕ) : ℝ) r) :=
      fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos
        (lt_of_lt_of_le (by norm_num) hx.1) hxy (by linarith)
    have hi := AntitoneOn.sum_le_integral_Ico hr ha
    rw [integral_rpow (Or.inl (by linarith)), show 2 - n + 1 = 3 - n by ring,
      Nat.cast_one, Real.one_rpow,
      Finset.sum_Ico_add' (fun k : ℕ => (k : ℝ) ^ (2 - n)) 1 r 1] at hi
    have he : Finset.Icc 1 r = insert 1 (Finset.Ico 2 (r + 1)) := by
      ext k; simp; omega
    rw [he, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow, bn, ite_eq_left h]
    have hv : u * u ^ (2 - n) = u ^ (3 - n) := by
      rw [show 3 - n = 1 + (2 - n) by ring, Real.rpow_add hu0, Real.rpow_one]
    rw [hv]
    have hd := div_le_div_of_nonneg_right
      (sub_le_self ((r : ℝ) ^ (3 - n)) zero_le_one |>.trans
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hru hp.le)) hp.le
    refine (add_le_add (Real.one_le_rpow hu hp.le) (hi.trans hd)).trans (le_of_eq ?_)
    ring
  · refine ⟨1, one_pos, fun u hu => ?_⟩
    have hu0 : 0 < u := by linarith
    have hr : (0 : ℝ) < ⌊u⌋₊ := by exact_mod_cast (Nat.le_floor (by simpa using hu) : 1 ≤ ⌊u⌋₊)
    have hi := harmonic_le_one_add_log ⌊u⌋₊
    rw [harmonic_eq_sum_Icc] at hi
    push_cast at hi
    rw [bn, ite_eq_right (lt_irrefl _), ite_eq_left rfl, one_mul, mul_div_cancel₀ _ hu0.ne',
      show (2 - 3 : ℝ) = -1 by norm_num]
    simp_rw [Real.rpow_neg_one]
    exact hi.trans (by gcongr; exact Nat.floor_le hu0.le)
  · have hs : Summable fun j : ℕ => (j : ℝ) ^ (2 - n) :=
      Real.summable_nat_rpow.mpr (by linarith)
    refine ⟨_, hs.tsum_pos (fun j => Real.rpow_nonneg (Nat.cast_nonneg _) _) 1 (by simp),
      fun u hu => ?_⟩
    have hu0 : 0 < u := by linarith
    rw [bn, ite_eq_right (by linarith), ite_eq_right h.ne', mul_div_cancel₀ _ hu0.ne', mul_one]
    exact hs.sum_le_tsum _ fun j _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Finite partial sums in (cut), uniformly in the partial-sum endpoint. -/
theorem cut_partial (hn : 2 < n) : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u → ∀ M : ℕ,
    ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (1 - n) * min 1 (k / u) ≤ C * bn n u := by
  obtain ⟨C, hC, h⟩ := layers hn
  have hp : 0 < n - 2 := by linarith
  refine ⟨2 * (1 + 1 / (n - 2)) * C, by positivity, fun u hu M => ?_⟩
  have hu0 : 0 < u := by linarith
  have hfl : u ≤ 2 * ⌊u⌋₊ := by
    have h1 : (1 : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast (Nat.le_floor (by simpa using hu) : 1 ≤ ⌊u⌋₊)
    linarith [Nat.lt_floor_add_one u]
  have he : ∀ k : ℕ, min 1 (k / u) ≤ 2 / u * (min k ⌊u⌋₊ : ℕ) := by
    intro k
    rw [div_mul_eq_mul_div]
    rcases le_total k ⌊u⌋₊ with hk | hk
    · rw [min_eq_left hk]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) hu0.le)
    · rw [min_eq_right hk]
      exact (min_le_left _ _).trans ((le_div_iff₀ hu0).mpr (by linarith))
  calc
    _ ≤ 2 / u * ∑ k ∈ Finset.Icc 1 M, (min k ⌊u⌋₊ : ℕ) * (k : ℝ) ^ (1 - n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← mul_assoc, mul_comm ((k : ℝ) ^ _)]
        exact mul_le_mul_of_nonneg_right (he k) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ 2 / u * ((1 + 1 / (n - 2)) * (C * (u * bn n u))) :=
      mul_le_mul_of_nonneg_left ((Gen.sum_min_le hn _ _).trans
        (mul_le_mul_of_nonneg_left (h u hu) (by positivity))) (by positivity)
    _ = _ := by field_simp

/-- Equation (cut), including convergence. The zero term is zero. -/
theorem cut (hn : 2 < n) : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u →
    Summable (fun k : ℕ => (k : ℝ) ^ (1 - n) * min 1 (k / u)) ∧
    ∑' k : ℕ, (k : ℝ) ^ (1 - n) * min 1 (k / u) ≤ C * bn n u := by
  obtain ⟨C, hC, h⟩ := cut_partial hn
  refine ⟨C, hC, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  let f := fun k : ℕ => (k : ℝ) ^ (1 - n) * min 1 (k / u)
  have hf : ∀ k, 0 ≤ f k := fun k => by unfold f; positivity
  have hb : ∀ s : Finset ℕ, ∑ k ∈ s, f k ≤ C * bn n u := by
    intro s
    have h0 : f 0 = 0 := by simp [f]
    rw [← Finset.sum_erase s h0]
    refine le_trans ?_ (h u hu (s.sup id))
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => hf k)
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hk),
      Finset.le_sup (f := id) (Finset.mem_of_mem_erase hk)⟩
  have hs := summable_of_sum_le hf hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

/-- A form for any nonnegative interaction on offsets in the plane lattice.
The weight can include the cut probability, or a count of bonds leaving a set. -/
theorem cut_lattice (hn : 2 < n) : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u →
    ∀ A : ℝ, 0 ≤ A → ∀ g : ℤ × ℤ → ℝ, (∀ d, 0 ≤ g d) → g 0 = 0 →
    (∀ d, d ≠ 0 → g d ≤ A * (Gen.supN d : ℝ) ^ (-n) * min 1 (Gen.supN d / u)) →
    Summable g ∧ ∑' d, g d ≤ C * A * bn n u := by
  obtain ⟨C, hC, h⟩ := cut_partial hn
  refine ⟨8 * C, by positivity, fun u hu A hA g hg h0 h1 => ?_⟩
  have hu0 : 0 < u := by linarith
  refine Gen.tsum_box_le (f := fun k => A * (k : ℝ) ^ (-n) * min 1 (k / u))
    (fun k => by positivity) hg h0 h1 fun M => ?_
  have he := mul_le_mul_of_nonneg_left (h u hu M) (show 0 ≤ 8 * A by positivity)
  rw [Finset.mul_sum] at he
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) (he.trans (le_of_eq (by ring)))
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  rw [Real.rpow_sub hk0, Real.rpow_one, Real.rpow_neg hk0.le]
  ring

end LJ.Exp.Finite
