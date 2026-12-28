import LJExp.Vibration.Scaling
import LJExp.Vibration.Integral

/-! # Two-sided curvature bounds for the nonlinear reference torus -/

open Filter Set Topology

namespace LJ.Exp.Vibration
open LJ LJ.Low

variable {m n κ β a ε ℓ tp : ℝ} {χ : ℝ → ℝ} {M : ℕ} [NeZero M]

theorem bond_second (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (ha : 0 < a) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ {κ β ℓ : ℝ}, 0 < κ → κ ≤ k → 0 < β → a ≤ ℓ →
      ∀ v : NZ, ∀ x y : Plane,
        let W := Wz m n χ κ β (triPoint ℓ v.1)
        |W (x+y) + W (x-y) - 2 * W x - Q m n ℓ v y| ≤ ε * (wt n v * ‖y‖ ^ 2) := by
  let D := (a ^ (-m) + a ^ (-n)) / a ^ 2
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨k, hk, h⟩ := Wz_second hn hm hχ (div_pos he hD)
  refine ⟨k, hk, ?_⟩
  intro κ β ℓ hκ hκ' hb hl v x y W
  have h₁ := h hκ hκ' hb _ (triPoint_ne_zero (ha.trans_le hl) v.2) x y
  rw [mul_assoc (ε / D)] at h₁
  refine h₁.trans ((mul_le_mul_of_nonneg_left (decay_scaled hn hm ha hl v y)
    (div_pos he hD).le).trans_eq ?_)
  rw [← mul_assoc, div_mul_cancel₀ _ hD.ne']

lemma per_second (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (ha : 0 < a) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ {κ β ℓ : ℝ}, 0 < κ → κ ≤ k → 0 < β → a ≤ ℓ →
      ∀ (M : ℕ) [NeZero M] (u v : Tor M → Plane),
        let K := Kper m n χ κ β ℓ M
        |K (u+v) + K (u-v) - 2 * K u - form m n ℓ v / 2| ≤ ε * gradSq v := by
  have hw := weightSum_nonneg n
  let e := ε / (weightSum n + 1)
  have he' : 0 < e := by unfold e; positivity
  obtain ⟨k, hk, h⟩ := bond_second hn hm hχ ha he'
  refine ⟨k, hk, ?_⟩
  intro κ β ℓ hκ hκ' hb hl M inst u v K
  let W := fun j : NZ => Wz m n χ κ β (triPoint ℓ j.1)
  let F := fun j : NZ => fun i =>
    W j (diff u j.1 i + diff v j.1 i) + W j (diff u j.1 i - diff v j.1 i) -
      2 * W j (diff u j.1 i) - Q m n ℓ j (diff v j.1 i)
  have hsum : |∑ j ∈ cut M, ∑ i, F j i| ≤ e * (weightSum n * gradSq v) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left (weighted_le hn (cut M) v) he'.le))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => h hκ hκ' hb hl j _ _
  have e₁ (j i) : diff (u+v) j i = diff u j i + diff v j i := by
    simp only [diff, Pi.add_apply]; abel
  have e₂ (j i) : diff (u-v) j i = diff u j i - diff v j i := by
    simp only [diff, Pi.sub_apply]; abel
  have e₃ : K (u+v) + K (u-v) - 2 * K u - form m n ℓ v / 2 =
      (∑ j ∈ cut M, ∑ i, F j i) / 2 := by
    simp only [K, Kper_eq, e₁, e₂, F, W, form, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring
  have e₄ : e * weightSum n ≤ ε := by
    unfold e
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  rw [e₃, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [hsum, mul_le_mul_of_nonneg_right e₄ (gradSq_nonneg v),
    mul_nonneg he.le (gradSq_nonneg v)]

/-- The second difference, uniformly in the base configuration. This is the torus
case of the curvature comparison in `eq:forms`, with two basis directions. -/
theorem torus_strong (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η₀ c C : ℝ, 0 < κ₀ ∧ κ₀ ≤ 1 / 8 ∧ 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] {κ β t : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < β →
        t ∈ Icc (1 - η₀) tp → ∀ u v : Tor M → Plane,
          let K := Kper m n χ κ β (ell m n t) M
          c * gradSq v ≤ K (u+v) + K (u-v) - 2 * K u ∧
          K (u+v) + K (u-v) - 2 * K u ≤ C * gradSq v := by
  obtain ⟨η, c, hη, hη', hc, h⟩ := uniform_gap hn hm htp
  have ha := ell_pos hn hm (show 0 < tp by linarith)
  obtain ⟨k, hk, he⟩ := per_second hn hm hχ ha (show 0 < c / 4 by positivity)
  have hQ := sizeQ_nonneg hn hm (ell m n tp)
  have hw := weightSum_nonneg n
  refine ⟨min (1 / 8) k, η, c / 4, sizeQ m n (ell m n tp) * weightSum n / 2 + c / 4,
    by positivity, min_le_left _ _, hη, hη', by positivity, by positivity, ?_⟩
  filter_upwards [h] with M hM
  intro inst κ β t hκ hκ' hb ht u v
  have hl := ell_lower hn hm (by linarith [ht.1]) ht.2
  have h₁ := form_upper hn hm ha hl v
  have h₂ := hM v t ht
  obtain ⟨e₁, e₂⟩ := abs_le.mp (he hκ (hκ'.trans (min_le_right _ _)) hb hl M u v)
  dsimp only
  constructor <;> linarith only [h₁, h₂, e₁, e₂]

end LJ.Exp.Vibration
