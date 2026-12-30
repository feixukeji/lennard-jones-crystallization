import LJExp.Finite.Exact.Critical
import LJExp.Finite.Exact.Uniform
import LJExp.Finite.SharpMain

/-!
# Canonical trials and the vibration error in the reward

* `canonical_trials` gives all three lower bounds at a common cutoff.
* `canonical_bands` and `canonical_rates` have the same density-independent
  error `Exact.jointLoss ... u * bn n u`. The frozen boundary contributions
  keep their original coefficients.
* `canonical_uniform` chooses the cutoff, dictionary, and a common finite
  period. The additive remainder vanishes if `1 ≤ β * bn n u`. At larger
  scales a positive value implies a specific violation of the centred
  integral comparison at that period. `Exact.joint_surface_iff` is an
  exact criterion for the relative loss, on both sides of criticality.
* `Exact.closed_clipped_reward` handles all counts in arbitrary convex
  intersections with a square, including at the ground-state spacing.
* `Exact.frozen_core_ratio` absorbs the exterior by the field on interior
  squares and a static bound on the boundary squares. `Exact.periodic_core_ratio`
  averages the cuts in reduced coordinates, including all self-images.
* `Exact.expanded_static` and `Exact.expanded_removal` pay for the expansion
  and deletion at the actual occupied area. `Exact.expanded_core_ratio`
  cancels the volume surplus at every admissible hard-wall density by
  matching the density or choosing a zero of the total pressure.
  `Exact.expanded_reference` gives a common finite-period response;
  `Exact.window_width` bounds the expansion by a constant times `J/β`.

`Exact.Wide.Main` reduces a violation of the bounds to a strict excess
in the intrinsic comparison. `Finite.canonical_all` rules this out using
`Atlas.intrinsic_error`.
-/

open Set MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace LJ.Exp.Finite
open Low (Site)
open LowStatement (partition)

namespace Exact

private lemma smaller_cap {α α' v : ℝ} (ha : α ≤ α') (hv : 0 ≤ v) :
    cap α v ≤ cap α' v :=
  Nat.cast_le.mpr (Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hv)))

private lemma increase {β c C f E : ℝ} {N : ℕ} {Λ : Set Plane} {U : (Fin N → Plane) → ℝ}
    (hc : c ≤ C) (hb : 0 ≤ β) (he : 0 ≤ E)
    (h : Real.exp (N*f-c*β*N*E) ≤ partition β Λ U) :
    Real.exp (N*f-C*β*N*E) ≤ partition β Λ U :=
  (Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hb) (Nat.cast_nonneg _)) he) _)).trans h

end Exact

/-- Section 12.1, before any choice of the chemical potential. The
hard-wall bound holds simultaneously at all feasible reference densities.
The periodic bound uses `t = 1`. The two frozen cutoffs use the same α. -/
theorem canonical_trials {m n tp k : ℝ} {χ : ℝ → ℝ}
    (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) (hk : 0 < k) :
    ∃ κ₀ η₀ : ℝ, 0 < κ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1/2 ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ α C β₀ : ℝ, 0 < α ∧ 0 < C ∧ 1 ≤ β₀ ∧
    ∀ β : ℝ, β₀ ≤ β →
    let f := Comparison.siteFree m n χ κ β
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ t ∈ Icc (1-η₀) tp, ρ ≤ rT m n t →
      ∀ N : ℕ, 1 ≤ N → ∀ Λ : Set Plane, Local.HardBox ρ k N Λ →
      ∀ u : ℝ, 1 ≤ u → u ≤ cap α β → u ≤ √N →
        Real.exp (N*f t - C*β*N*bn n u) ≤ partition β Λ (N := N) (Gen.energy m n)) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ b₁ b₂ : Site, (Low.dt b₁ b₂).natAbs = N →
      ∀ u : ℝ, 1 ≤ u → u ≤ cap α β → u ≤ max 1 (wPer m n b₁ b₂) →
        Real.exp (N*f 1 - C*β*N*bn n u) ≤
          partition β (perDom m n b₁ b₂) (N := N) (perE m n b₁ b₂)) ∧
    (∀ t ∈ Icc 1 tp, ∀ S : Finset Site, S.Nonempty → ∀ Λ : Set Plane, MeasurableSet Λ →
      Local.FrozenBox (ell m n t) S Λ → ∀ u : ℝ, 1 ≤ u →
        let ℓ := ell m n t
        let E := bn n u + u^2 * bdry S / S.card
        let lower := fun e => Real.exp (S.card*f t - C*β*S.card*e) ≤
          partition β Λ (N := S.card) (frozenE m n ℓ S)
        (u ≤ cap α β → lower (E + hLam ℓ S Λ / S.card)) ∧
        (u ≤ cap α √β → lower E)) := by
  obtain ⟨k₁,η,hk₁,he,he',h₁⟩ := Exact.hard_trial_lower hn hm hχ htp hk
  obtain ⟨k₂,C₂,hk₂,hC₂,h₂⟩ := Exact.periodic_trial_lower hn hm hχ htp
  obtain ⟨k₃,C₃,hk₃,hC₃,h₃⟩ := Exact.frozen_trial_lower hn hm hχ htp
  refine ⟨min k₁ (min k₂ k₃),η,lt_min hk₁ (lt_min hk₂ hk₃),he,he',?_⟩
  intro κ hκ hκ'
  obtain ⟨hk',hk'',hk'''⟩ := show κ ≤ k₁ ∧ κ ≤ k₂ ∧ κ ≤ k₃ by simpa only [le_min_iff] using hκ'
  obtain ⟨a₁,C₁,b₁,ha₁,hC₁,hb₁,hh⟩ := h₁ κ hκ hk'
  obtain ⟨a₂,b₂,ha₂,hb₂,hp⟩ := h₂ κ hκ hk''
  obtain ⟨a₃,b₃,ha₃,hb₃,hf⟩ := h₃ κ hκ hk'''
  let α := min a₁ (min a₂ a₃)
  let C := max C₁ (max C₂ C₃)
  refine ⟨α,C,max b₁ (max b₂ b₃),lt_min ha₁ (lt_min ha₂ ha₃),hC₁.trans_le (le_max_left _ _),
    hb₁.trans (le_max_left _ _),?_⟩
  intro β hβ f
  simp only [max_le_iff] at hβ
  have hβ' := zero_le_one.trans (hb₁.trans hβ.1)
  have cap₁ := Exact.smaller_cap (show α ≤ a₁ from min_le_left _ _) hβ'
  have cap₂ := Exact.smaller_cap (show α ≤ a₂ from
    (min_le_right _ _).trans (min_le_left _ _)) hβ'
  have ha : α ≤ a₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hC : C₃ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨?_,?_,?_⟩
  · intro ρ hρ hρ' t ht hd N hN Λ hΛ u hu hc hw
    exact Exact.increase (le_max_left _ _) hβ' (bn_pos _ hu).le
      (hh β hβ.1 t ht ρ hρ hρ' hd N hN Λ hΛ u hu (hc.trans cap₁) hw)
  · intro N hN v w hd u hu hc hw
    exact Exact.increase ((le_max_left _ _).trans (le_max_right _ _)) hβ' (bn_pos _ hu).le
      (hp β hβ.2.1 N hN v w hd u hu (hc.trans cap₂) hw)
  intro t ht S hS Λ hΛm hΛ u hu ℓ E lower
  have hE : 0 ≤ E := add_nonneg (bn_pos _ hu).le (by positivity)
  constructor
  · intro hc
    exact Exact.increase hC hβ' (add_nonneg hE (by positivity))
      (hf β hβ.2.2 t ht S hS Λ hΛm hΛ false u hu (hc.trans (Exact.smaller_cap ha hβ')))
  · intro hc
    have h := hf β hβ.2.2 t ht S hS Λ hΛm hΛ true u hu
      (hc.trans (Exact.smaller_cap ha (Real.sqrt_nonneg _)))
    simp only [Exact.error,ite_true,add_zero] at h
    exact Exact.increase hC hβ' hE h

end LJ.Exp.Finite
