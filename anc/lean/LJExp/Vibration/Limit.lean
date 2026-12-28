import LJExp.Vibration.Compare
import LJExp.Vibration.Cauchy

/-!
# Uniform convergence of the actual vibrational free energies

All estimates are uniform in positive `β`. For the limit at fixed `β` it suffices
to use the sublinear bound on point moments rather than the sharp Green function.
-/

open Set Filter Topology MeasureTheory

namespace LJ.Exp.Vibration
open LJ LJ.Low

variable {m n κ β ℓ tp c : ℝ} {χ : ℝ → ℝ} {M : ℕ} [NeZero M]

theorem bounds_of_curvature (hc : 0 < c) (hχ : IsCutoff χ)
    (hk : 0 < κ) (hk' : κ ≤ 1 / 8) (hb : 0 < β) (hl : 0 < ℓ)
    (h₀ : ∀ u, 0 ≤ Kper m n χ κ β ℓ M u)
    (hs : ∀ u v : Tor M → Plane, c * gradSq v ≤
      Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u) :
    Bounds m n χ κ β ℓ (512 * Real.exp 1 / min c 1 * (M : ℝ) ^ (2 / 3 : ℝ)) M := by
  have hK : Continuous (Kper m n χ κ β ℓ M) := continuous_iff_continuousAt.mpr fun _ =>
    cont_Kper m n hχ hk hk' hb continuousAt_const continuousAt_id hl
  have hE : Continuous (energy m n χ κ β ℓ M) := by unfold energy massSq; fun_prop
  have h := integral_finite m n hχ hk hk' hb hl (mass_pos M) M h₀
  rw [← weight_eq] at h
  exact ⟨hE.neg.rexp, h.1, h.2, point_moment hc hE h₀ h.1 hs⟩

/-- A comparison for all pairs of sufficiently large periods. The bound is
asymmetric because the expectation uses the product law at the first period. -/
theorem fB_compare (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η₀ D : ℝ, 0 < κ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ 0 < D ∧ ∃ b : ℕ,
      ∀ i ≥ b, ∀ j ≥ b, ∀ {κ β t : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < β → t ∈ Icc (1 - η₀) tp →
        fB m n χ κ β i (ell m n t) - fB m n χ κ β j (ell m n t) ≤
          D * side i ^ (2 / 3 : ℝ) * (1 / side i + 1 / side j) := by
  obtain ⟨k₁, η₁, c₁, _, hk₁, hk', he₁, he', hc₁, -, h₁⟩ := torus_coercive hn hm hχ htp
  obtain ⟨k₂, η₂, c, _, hk₂, -, he₂, -, hc, -, h₂⟩ := torus_strong hn hm hχ htp
  obtain ⟨A, hA, hA'⟩ := bond_upper hn hm hχ (ell_pos hn hm (show 0 < tp by linarith))
  have hw := weightSum_nonneg n
  obtain ⟨b, hb⟩ := eventually_atTop.mp (period_tendsto.eventually (h₁.and h₂))
  let B := 512 * Real.exp 1 / min c 1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨min k₁ k₂, min η₁ η₂, (32 * A * weightSum n + 5000) * B, lt_min hk₁ hk₂,
    lt_min he₁ he₂, (min_le_left _ _).trans he', by positivity, b, ?_⟩
  intro i hi j hj κ β t hk hk₀ hβ ht
  obtain ⟨hk₁', hk₂'⟩ := le_min_iff.mp hk₀
  have ht₁ : t ∈ Icc (1 - η₁) tp :=
    ⟨(sub_le_sub_left (min_le_left _ _) 1).trans ht.1, ht.2⟩
  have ht₂ : t ∈ Icc (1 - η₂) tp :=
    ⟨(sub_le_sub_left (min_le_right _ _) 1).trans ht.1, ht.2⟩
  have ht₀ : 0 < t := by linarith [ht₁.1]
  have hκ := hk₁'.trans hk'
  have hW := hA' hk hκ hβ (ell_lower hn hm ht₀ ht.2)
  have h (l : ℕ) (hl : b ≤ l) :
      Bounds m n χ κ β (ell m n t) (B * side l ^ (2 / 3 : ℝ)) (100 * (l + 1)) := by
    obtain ⟨h₃, h₄⟩ := hb l hl
    exact bounds_of_curvature hc hχ hk hκ hβ (ell_pos hn hm ht₀)
      (fun u => (mul_nonneg hc₁.le (gradSq_nonneg u)).trans (h₃ hk hk₁' hβ ht₁ u).1)
      (fun u v => (h₄ hk hk₂' hβ ht₂ u v).1)
  have h₃ := compare_free hn hA.le hW (mul_nonneg hB.le (Real.rpow_nonneg (side_pos i).le _))
    (h i hi) (h j hj)
  rw [fB_eq, fB_eq, mul_assoc (32 * A * weightSum n + 5000)]
  exact h₃

/-- Uniform convergence and a quantitative error bound `O(M^(-1/3))`. -/
theorem fB_limit (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η₀ C : ℝ, 0 < κ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ 0 < C ∧ ∃ b : ℕ,
      ∀ {κ η β : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < η → η ≤ η₀ → 0 < β →
        TendstoUniformlyOn (fun k t => fB m n χ κ β k (ell m n t))
          (fun t => fBeta m n χ κ β (ell m n t)) atTop (Icc (1 - η) tp) ∧
        ∀ k ≥ b, ∀ t ∈ Icc (1 - η) tp,
          |fB m n χ κ β k (ell m n t) - fBeta m n χ κ β (ell m n t)| ≤
            C * side k ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨κ₀, η₀, D, hk₀, he₀, he', hD, b, h⟩ := fB_compare hn hm hχ htp
  have hq : (2 : ℝ) ^ (-(1 / 3 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine ⟨κ₀, η₀, 4 * D / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))), hk₀, he₀, he',
    div_pos (by positivity) (sub_pos.mpr hq), b, ?_⟩
  intro κ η β hk hk' _ hη hb
  let F := fun k t => fB m n χ κ β k (ell m n t)
  have h₁ (i) (hi : b ≤ i) (j) (hj : b ≤ j) (t) (ht : t ∈ Icc (1 - η) tp) :=
    h i hi j hj hk hk' hb (show t ∈ Icc (1 - η₀) tp from
      ⟨(sub_le_sub_left hη _).trans ht.1, ht.2⟩)
  have hlim := limit_of_compare (F := F) hD.le h₁
  refine ⟨hlim, ?_⟩
  intro k hk₁ t ht
  refine le_of_tendsto ((tendsto_const_nhds (x := F k t)).sub (hlim.tendsto_at ht)).abs ?_
  filter_upwards [eventually_ge_atTop k] with j hj
  exact all_larger (F := fun i => F i t) hD.le (fun i hi l hl => h₁ i hi l hl t ht) hk₁ hj

end LJ.Exp.Vibration
