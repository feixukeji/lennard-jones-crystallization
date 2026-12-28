import LJExp.Vibration.Uniform

/-! # The cut-off energy on the reference torus

After summation the anharmonic correction is `O(κ)` times the nearest-neighbour
gradient energy. The constants are independent of the period and of `β > 0`.
-/

open Filter Set Topology

namespace LJ.Exp.Vibration
open LJ LJ.Low

variable {m n a ℓ κ β tp : ℝ} {χ : ℝ → ℝ} {M : ℕ} [NeZero M]

lemma decay_scaled (hn : 2 < n) (hm : n < m) (ha : 0 < a) (hl : a ≤ ℓ)
    (v : NZ) (d : Plane) :
    decay m n (triPoint ℓ v.1) * (‖d‖ / ‖triPoint ℓ v.1‖) ^ 2 ≤
      ((a ^ (-m) + a ^ (-n)) / a ^ 2) * (wt n v * ‖d‖ ^ 2) := by
  have hl' := ha.trans_le hl
  have hr := rad_pos v
  have h₁ : (ℓ * rad v) ^ (-m) ≤ a ^ (-m) * rad v ^ (-n) := by
    rw [Real.mul_rpow hl'.le hr.le]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos ha hl (by linarith))
      (Real.rpow_le_rpow_of_exponent_le (rad_one v) (by linarith)) (by positivity) (by positivity)
  have h₂ : (ℓ * rad v) ^ (-n) ≤ a ^ (-n) * rad v ^ (-n) := by
    rw [Real.mul_rpow hl'.le hr.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ha hl (by linarith))
      (by positivity)
  have h₃ : (‖d‖ / (ℓ * rad v)) ^ 2 ≤ (‖d‖ / (a * rad v)) ^ 2 := by gcongr
  rw [decay, norm_scaled hl']
  refine (mul_le_mul (add_le_add h₁ h₂) h₃ (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [wt]
  field_simp

/-- A small summable majorant for the anharmonic correction on lattice bonds. -/
theorem bond_error (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ β ℓ : ℝ}, 0 < κ → κ ≤ 1 / 8 → 0 < β → a ≤ ℓ →
      ∀ v : NZ, ∀ d : Plane, |Wz m n χ κ β (triPoint ℓ v.1) d - Q m n ℓ v d / 2| ≤
        C * κ * (wt n v * ‖d‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := Wz_remainder hn hm hχ
  let D := (a ^ (-m) + a ^ (-n)) / a ^ 2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨2 * C * D, by positivity, ?_⟩
  intro κ β ℓ hk hk' hb hl v d
  have hz := triPoint_ne_zero (ha.trans_le hl) v.2
  have h₁ := h hk hk' hb _ d hz
  rw [Lz_eq _ _ hz, mul_assoc C] at h₁
  refine h₁.trans ?_
  have hd := decay_nonneg m n (triPoint ℓ v.1)
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans ?_
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (decay_scaled hn hm ha hl v d) hC.le) (show 0 ≤ 2 * κ by positivity)
  exact hh.trans_eq (by unfold D; ring)

theorem torus_error (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ β ℓ : ℝ}, 0 < κ → κ ≤ 1 / 8 → 0 < β → a ≤ ℓ →
      ∀ (M : ℕ) [NeZero M] (u : Tor M → Plane),
        |Kper m n χ κ β ℓ M u - form m n ℓ u / 4| ≤ C * κ * gradSq u := by
  obtain ⟨C, hC, h⟩ := bond_error hn hm hχ ha
  have hn' := weightSum_nonneg n
  refine ⟨C * weightSum n / 2 + 1, by positivity, ?_⟩
  intro κ β ℓ hk hk' hb hl M inst u
  let F := fun v : NZ => fun d => Wz m n χ κ β (triPoint ℓ v.1) d - Q m n ℓ v d / 2
  have he := sum_bound hn u (cut M) (mul_pos hC hk).le (F := F) (h hk hk' hb hl)
  have hg := gradSq_nonneg u
  have e : Kper m n χ κ β ℓ M u - form m n ℓ u / 4 =
      (∑ v ∈ cut M, ∑ i, F v (diff u v.1 i)) / 2 := by
    simp only [F, Kper_eq, form, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [he, mul_nonneg hk.le hg]

lemma sizeQ_mono (hn : 2 < n) (hm : n < m) (ha : 0 < a) (hl : a ≤ ℓ) :
    sizeQ m n ℓ ≤ sizeQ m n a := by
  have hl' := ha.trans_le hl
  have hm' : 0 < m := by linarith
  have hmn : 0 < m - n := by linarith
  have hn' : 0 < n := by linarith
  have h₁ := Real.rpow_le_rpow_of_nonpos ha hl (show -m - 2 ≤ 0 by linarith)
  have h₂ := Real.rpow_le_rpow_of_nonpos ha hl (show -n - 2 ≤ 0 by linarith)
  unfold sizeQ am an qConst
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity),
    abs_of_pos (by positivity)]
  gcongr

lemma form_upper (hn : 2 < n) (hm : n < m) (ha : 0 < a) (hl : a ≤ ℓ)
    (u : Tor M → Plane) : form m n ℓ u ≤ sizeQ m n a * weightSum n * gradSq u := by
  have hl' := ha.trans_le hl
  have h := sizeQ_mono hn hm ha hl
  refine (le_abs_self _).trans ((sum_bound hn u (cut M) (sizeQ_nonneg hn hm ℓ)
    (F := Q m n ℓ) (abs_Q hn hm hl')).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (weightSum_nonneg _))
    (gradSq_nonneg _)

/-- Coercivity of the nonlinear energy for the full interval of tested spacings.
The mass term is unnecessary for the comparison with the gradient form. -/
theorem torus_coercive (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η₀ c C : ℝ, 0 < κ₀ ∧ κ₀ ≤ 1 / 8 ∧ 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] {κ β t : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < β →
        t ∈ Icc (1 - η₀) tp → ∀ u : Tor M → Plane,
          c * gradSq u ≤ Kper m n χ κ β (ell m n t) M u ∧
          Kper m n χ κ β (ell m n t) M u ≤ C * gradSq u := by
  obtain ⟨η, c, hη, hη', hc, h⟩ := uniform_gap hn hm htp
  have ha := ell_pos hn hm (show 0 < tp by linarith)
  obtain ⟨A, hA, hA'⟩ := torus_error hn hm hχ ha
  have hQ := sizeQ_nonneg hn hm (ell m n tp)
  have hw := weightSum_nonneg n
  refine ⟨min (1 / 8) (c / 8 / A), η, c / 8, sizeQ m n (ell m n tp) * weightSum n / 4 + c / 8,
    by positivity, min_le_left _ _, hη, hη', by positivity, by positivity, ?_⟩
  filter_upwards [h] with M hM
  intro inst κ β t hk hk₀ hb ht u
  have hl := ell_lower hn hm (by linarith [ht.1]) ht.2
  have h₁ := form_upper hn hm ha hl u
  have h₂ := hM u t ht
  obtain ⟨hk', hk''⟩ := le_min_iff.mp hk₀
  have he := hA' hk hk' hb hl M u
  rw [le_div_iff₀ hA, mul_comm κ] at hk''
  obtain ⟨e₁, e₂⟩ := abs_le.mp (he.trans (mul_le_mul_of_nonneg_right hk'' (gradSq_nonneg u)))
  constructor <;> linarith only [h₁, h₂, e₁, e₂]

end LJ.Exp.Vibration
