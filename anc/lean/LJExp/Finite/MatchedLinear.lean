import LJExp.Finite.Comparisons

/-!
# Matching at precision `1/β` with a common bulk term

The centre for all three problems is `-log β - β e` per particle.
For frozen boundary conditions `e` is the bulk lattice energy at
the prescribed spacing. The correction to the finite crystal is controlled
by the absolute exterior sum, with a linear dependence on the grid length.
-/

open MeasureTheory Set
open scoped Real

namespace LJ.Exp.Finite

open Low (Site HB sites)

variable {m n k a τ : ℝ}

lemma frozen_ref_error (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ D : ℝ, 0 < D ∧ ∀ ℓ : ℝ, a ≤ ℓ → ∀ S : Finset Site, S.Nonempty →
    ∀ u : ℝ, 1 ≤ u →
      |frozenRef m n ℓ S - S.card * Gen.latEnergy m n ℓ| ≤
        D * S.card * ((1 + 2 * u * bdry S / S.card) * bn n u) := by
  obtain ⟨A, hA, h⟩ := absolute_exterior hn hm ha
  refine ⟨A / 2, by positivity, fun ℓ hℓ S hS u hu => ?_⟩
  have hl := ha.trans_le hℓ
  have hN : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  let W := fun (i : S) (p : Site) => Gen.V m n ‖triPoint ℓ i.1 - triPoint ℓ p‖
  let F := fun i : S => ∑' p : {p : Site // p ∉ S}, W i p.1
  have hs : ∀ i, Summable (W i) := fun i => Low.summable_V hn hm hl _
  have he (i : S) : ∑ j : S, W i j.1 + F i = Low.siteSum m n ℓ := by
    unfold F
    rw [Low.tsum_notMem (hs i), add_sub_cancel]
    unfold W
    simp_rw [← Low.triPoint_sub']
    rw [Low.tsum_site_sub (fun z => Gen.V m n ‖triPoint ℓ z‖) i.1]
    have h3 := Low.summable_V hn hm hl 0
    simp only [zero_sub, norm_neg] at h3
    rw [Local.tsum_split_zero h3, Low.triPoint_zero', Low.V_zero hn hm, zero_add]
    rfl
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hsum
  have hc : frozenRef m n ℓ S - S.card * Gen.latEnergy m n ℓ = 1 / 2 * ∑ i, F i := by
    change 1 / 2 * (∑ i, ∑ j : S, W i j.1) + (∑ i, F i) -
      S.card * (1 / 2 * Low.siteSum m n ℓ) = _
    linarith only [hsum]
  rw [hc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hb := h ℓ hℓ S (bdry S) (by positivity) (Nat.cast_le.mpr (exits_unit _ _ rfl))
    (Nat.cast_le.mpr (exits_unit _ _ rfl)) u hu
  have h2 (i : S) : |F i| ≤ ∑' p : {p : Site // p ∉ S}, |W i p.1| := by
    simpa only [Real.norm_eq_abs, Function.comp_apply, F] using
      norm_tsum_le_tsum_norm (f := fun p : {p : Site // p ∉ S} => W i p.1)
        ((hs i).subtype {p | p ∉ S}).norm
  have h1 := (Finset.abs_sum_le_sum_abs F Finset.univ).trans
    (le_trans (Finset.sum_le_sum fun i _ => h2 i) hb)
  exact (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)).trans
    (le_of_eq (by field_simp))

theorem frozen_matched_linear (hn : 2 < n) (hm : n < m) (ha : 0 < a)
    (ht : 0 < τ) (ht' : τ ≤ 1 / 50) :
    ∃ θ C β₀ : ℝ, 0 < θ ∧ 0 < C ∧ 1 ≤ β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ ℓ : ℝ, a ≤ ℓ → ℓ ≤ Gen.spacing m n →
    ∀ S : Finset Site, S.Nonempty → ∀ Λ : Set Plane, MeasurableSet Λ → Local.FrozenBox ℓ S Λ →
    ∀ u : ℝ, 1 ≤ u →
      Matched β θ C (-Real.log β - β * Gen.latEnergy m n ℓ)
        ((1 + 2 * u * bdry S / S.card) * bn n u + 1 / β) Λ (N := S.card)
        (frozenE m n ℓ S) (frozenHex ℓ τ S) := by
  obtain ⟨θ, A, β₀, ht0, hA, hb, h⟩ := frozen_comparison hn hm ha ht ht'
  obtain ⟨D, hD, hd⟩ := frozen_ref_error hn hm ha
  refine ⟨θ, A + D, β₀, ht0, by positivity, hb, fun β hβ ℓ hℓ hle S hS Λ hmΛ hΛ u hu => ?_⟩
  have := bn_pos n hu
  have := zero_lt_one.trans_le hu
  exact (h β hβ ℓ hℓ hle S hS Λ hmΛ hΛ _ (by positivity)).matched hD.le (hd ℓ hℓ S hS u hu)

theorem hard_matched_linear (hn : 2 < n) (hm : n < m) (hk : 0 < k)
    (ht : 0 < τ) (ht' : τ ≤ 1 / 50) :
    ∃ θ C β₀ : ℝ, 0 < θ ∧ 0 < C ∧ 1 ≤ β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N →
    ∀ Λ : Set Plane, Local.HardBox ρ k N Λ → ∀ u : ℝ, 1 ≤ u → u ≤ √N →
      Matched β θ C (-Real.log β - β * Gen.e m n) (bn n u + 1 / β) Λ
        (N := N) (Gen.energy m n) (wallHex m n τ) := by
  obtain ⟨θ, A, β₀, ht0, hA, hb, h⟩ := hard_comparison hn hm hk ht ht'
  refine ⟨θ, A + 0, β₀, ht0, by positivity, hb, fun β hβ ρ hρ hd N hN Λ hΛ u hu hw =>
    (h β hβ ρ hρ hd N hN Λ hΛ u hu hw).matched le_rfl (by simp)⟩

theorem periodic_matched_linear (hn : 2 < n) (hm : n < m) (ht : 0 < τ) (ht' : τ ≤ 1 / 50) :
    ∃ θ C β₀ : ℝ, 0 < θ ∧ 0 < C ∧ 1 ≤ β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ N : ℕ, 1 ≤ N → ∀ b₁ b₂ : Site, (Low.dt b₁ b₂).natAbs = N →
    ∀ u : ℝ, 1 ≤ u → u ≤ max 1 (wPer m n b₁ b₂) →
      Matched β θ C (-Real.log β - β * Gen.e m n) (bn n u + 1 / β)
        (perDom m n b₁ b₂) (N := N) (perE m n b₁ b₂) (torusHex m n τ b₁ b₂) := by
  obtain ⟨θ, A, β₀, ht0, hA, hb, h⟩ := periodic_comparison hn hm ht ht'
  refine ⟨θ, A + 0, β₀, ht0, by positivity, by linarith [Gen.spacing_pos hn hm],
    fun β hβ N hN b₁ b₂ hd u hu hw => (h β hβ N hN b₁ b₂ hd u hu hw).matched le_rfl (by simp)⟩

end LJ.Exp.Finite
