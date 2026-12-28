import LJExp.Trial.Unwrap

/-! # Loss of potential energy on opening the torus

For a bond of length `s` in lattice units, interpolate the count of exceptional
sites between `8 M s` and `M²`. The exponent can be any `d ≤ 1` with `n-d > 2`,
including for slowly decaying interactions. The same count handles the omitted
tail of the perfect crystal.
-/

open Set Filter Topology
open scoped Classical
noncomputable section
namespace LJ.Exp.Trial
open LJ LJ.Low Vibration Transport

variable {M : ℕ} [NeZero M] {m n β ℓ a r d A : ℝ}

private lemma decay (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ A : ℝ, 0 < A ∧ ∀ (v : NZ) (x : Plane), a / 2 * rad v ≤ ‖x‖ →
      |Gen.V m n ‖x‖| ≤ A * rad v ^ (-n) := by
  obtain ⟨D, hD, h⟩ := SPair.abs_V_le hn hm (half_pos ha)
  refine ⟨(D + 1) * (a / 2) ^ (-n), by positivity, fun v x hx => ?_⟩
  have hr := rad_pos v
  have hv := mul_le_mul_of_nonneg_left (rad_one v) (half_pos ha).le
  rw [mul_one] at hv
  refine (h x (hv.trans hx)).trans ?_
  rw [mul_assoc, ← Real.mul_rpow (half_pos ha).le hr.le, dcy]
  exact mul_le_mul (by linarith)
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
    (by positivity) (by positivity)

private lemma seam_count (hd : 0 < d) (hd' : d ≤ 1) (M : ℕ) [NeZero M] (v : NZ) :
    ∑ i : Tor M, (if good v i then (0 : ℝ) else 1) ≤
      8 * (M : ℝ) ^ 2 * (rad v / M) ^ d := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hr := rad_pos v
  rcases le_total (rad v / M) 1 with h | h
  · have h₁ : rad v / M ≤ (rad v / M) ^ d := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (div_pos hr hM) h hd'
    refine (seam_sum M v).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    field_simp
    exact le_rfl
  have h₁ := Real.one_le_rpow h hd.le
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) (fun _ _ => by split <;> norm_num)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, card_tor, nsmul_eq_mul, Nat.cast_pow, mul_one]
  nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (M : ℝ))]

private lemma seam_one (hd : 0 < d) (hd' : d ≤ 1) (hA : 0 < A)
    (u : Tor M → Plane) (v : NZ)
    (h : ∀ i, |bond m n β ℓ u v i| ≤ A * rad v ^ (-n))
    (h' : |base m n ℓ v| ≤ A * rad v ^ (-n)) :
    openSum m n β ℓ u v - perSum m n β ℓ u v ≤
      (16 * A * (M : ℝ) ^ 2 * (M : ℝ) ^ (-d)) * rad v ^ (-(n-d)) := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hr := rad_pos v
  have hp : 0 ≤ A * rad v ^ (-n) := by positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (seam_count hd hd' M v)
    (show 0 ≤ 2 * (A * rad v ^ (-n)) by positivity)).trans_eq ?_)
  · rw [openSum, perSum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hg : good v i
    · rw [ite_eq_left hg, ite_eq_left (stays_of_good hg), ite_eq_left hg.1, sub_self, zero_mul]
    rw [ite_eq_right hg, one_mul]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (h i)
    obtain ⟨h₃,h₄⟩ := abs_le.mp h'
    split_ifs <;> linarith
  · rw [Real.div_rpow hr.le hM.le, Real.rpow_neg hM.le, neg_sub,
      Real.rpow_sub hr, Real.rpow_neg hr.le]
    ring

/-- Upper bound for the interaction energy of every allowed configuration.
The additive error is `C M^(2-d)` in the unscaled energy. -/
theorem move_energy (hn : 2 < n) (hm : n < m) (ha : 0 < a)
    (hd : 0 < d) (hd' : d ≤ 1) (hnd : 2 < n - d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) [NeZero M] {β ℓ r : ℝ},
      0 < β → a ≤ ℓ → 0 < r → r ≤ 1 / 4 →
      ∀ u ∈ goodSet M (r * √β * ℓ / 2),
      HF m n (move β ℓ u) ≤ (M : ℝ) ^ 2 * Gen.latEnergy m n ℓ + deltaE m n β ℓ u +
        (M : ℝ) ^ 2 * (C * (M : ℝ) ^ (-d)) := by
  obtain ⟨A, hA, h⟩ := decay hn hm ha
  let S := ∑' v : NZ, rad v ^ (-(n-d))
  have hS : 0 ≤ S := tsum_nonneg fun v => Real.rpow_nonneg (rad_pos v).le _
  refine ⟨8 * A * S + 1, by positivity, ?_⟩
  intro M inst β ℓ r hb hl hr hr' u hu
  have hl' := ha.trans_le hl
  have hM : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have h₁ (v : NZ) : a / 2 * rad v ≤ ‖triPoint ℓ v.1‖ := by
    rw [norm_scaled hl']; exact mul_le_mul_of_nonneg_right (by linarith) (rad_pos _).le
  have h₂ (v : NZ) (i : Tor M) : |bond m n β ℓ u v i| ≤ A * rad v ^ (-n) := by
    refine h v _ (le_trans ?_ (separation hr hb hl' hu v.1 i).1)
    rw [norm_scaled hl', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (rad_pos _).le
  refine ge_of_tendsto ((per_tendsto hn hm hl' β u).add_const _) ?_
  filter_upwards [open_eventually hn hm β ℓ u] with s hs
  have h₃ := Finset.sum_le_sum (s := s) fun v _ => seam_one hd hd' hA u v (h₂ v) (h v _ (h₁ v))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h₃
  have h₄ := (summable_rad hnd).sum_le_tsum s fun v _ => Real.rpow_nonneg (rad_pos v).le _
  have h₅ := h₃.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
  rw [hs]
  unfold S
  linarith only [h₅, show 0 ≤ (M : ℝ) ^ 2 * (M : ℝ) ^ (-d) by positivity]

end LJ.Exp.Trial
