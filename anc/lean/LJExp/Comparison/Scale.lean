import LJExp.Comparison.Hypotheses
import LJExp.PressureSize.Main

/-! # Boundary errors and spacing bounds at the comparison scale -/

open Filter Set Topology

namespace LJ.Exp.Comparison

open LJ PressureSize

variable {m n α c C β t η : ℝ}

lemma exp_mono {a b : ℝ} (hab : a ≤ b) (hb : 0 ≤ β) :
    Real.exp (-b * β) ≤ Real.exp (-a * β) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) hb)

lemma weaken {c' C' : ℝ} (hb : 0 ≤ β) (hC : 0 ≤ C) (hc : c' ≤ c) (h : C ≤ C') :
    C * Real.exp (-c * β) ≤ C' * Real.exp (-c' * β) :=
  mul_le_mul h (exp_mono hc hb) (Real.exp_pos _).le (hC.trans h)

/-- A power saving on the side becomes exponential in `β`, also for the floor.
The minimum side `D` is fixed before the temperature threshold is chosen. -/
lemma large_scale (hn : 2 < n) (ha : 0 < α) (hc : 0 < c) (D : ℝ) :
    ∃ r b : ℝ, 0 < r ∧ 1 ≤ b ∧ ∀ {β L : ℝ}, b ≤ β → Scale α β L →
      4 ≤ L ∧ D ≤ L ∧ Real.exp (-c * β) ≤ Real.exp (-r * β) ∧
      L ^ (2 - delta n) ≤ L ^ 2 * Real.exp (-r * β) := by
  let r := min c (α / 2 * delta n)
  have hd := delta_pos hn
  have ht : Tendsto (fun β : ℝ => Real.exp (α / 2 * β)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (half_pos ha))
  obtain ⟨b, hb⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (max 4 D))
  refine ⟨r, max 1 b, lt_min hc (by positivity), le_max_left _ _, ?_⟩
  intro β L hβ hL
  have hb' : 0 ≤ β := zero_le_one.trans ((le_max_left _ _).trans hβ)
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp (hb β ((le_max_right _ _).trans hβ))
  have e : Real.exp (α * β) = Real.exp (α / 2 * β) ^ 2 := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hl : Real.exp (α / 2 * β) ≤ L := by
    rcases hL with h | h
    · rw [h, e]; nlinarith
    · rw [h, e]
      nlinarith [Nat.lt_floor_add_one (Real.exp (α / 2 * β) ^ 2)]
  have hl' := (Real.exp_pos _).trans_le hl
  refine ⟨h₁.trans hl, h₂.trans hl, exp_mono (min_le_left _ _) hb', ?_⟩
  rw [sub_eq_add_neg, Real.rpow_add hl', Real.rpow_two]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg L)
  calc L ^ (-delta n) ≤ Real.exp (α / 2 * β) ^ (-delta n) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hl (neg_nonpos.mpr hd.le)
       _ = Real.exp (-(α / 2 * delta n) * β) := by rw [← Real.exp_mul]; congr 1; ring
       _ ≤ _ := exp_mono (min_le_right _ _) hb'

/-- The spacing condition for the uniform lower bound remains valid all the way
down to the left endpoint `1-η` if `η ≤ 1/2`. -/
lemma spacing_bounds (hn : 2 < n) (hm : n < m) (ht : 1 / 2 ≤ t) :
    0 < ell m n t ∧ ell m n t ≤ 2 * Gen.spacing m n := by
  have hn' : 0 < n := by linarith
  have ha := Gen.spacing_pos hn hm
  have h₁ : 1 / n ≤ 1 := (div_le_one hn').mpr (by linarith)
  have h₂ : t ^ (-(1 / n)) ≤ (2 : ℝ) := by
    calc t ^ (-(1 / n)) ≤ (1 / 2 : ℝ) ^ (-(1 / n)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) ht (neg_nonpos.mpr (by positivity))
         _ ≤ (1 / 2 : ℝ) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (neg_le_neg h₁)
         _ = 2 := by rw [Real.rpow_neg_one]; norm_num
  exact ⟨ell_pos hn hm (by linarith), (mul_le_mul_of_nonneg_left h₂ ha.le).trans_eq (mul_comm _ _)⟩

lemma Tested.half_le {χ : ℝ → ℝ} {κ tp μ : ℝ} (h : Tested m n χ κ η tp β μ t)
    (hη : η ≤ 1 / 2) : 1 / 2 ≤ t := by
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩
  · linarith
  · linarith [ht.1]

end LJ.Exp.Comparison
