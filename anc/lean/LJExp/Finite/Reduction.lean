import LJExp.Finite.Frozen
import LJExp.Finite.Periodic
import LJExp.Finite.Reward

/-!
# Quantifiers and scales in Theorem 1.10

`HardEstimates`, `PeriodicEstimates` and `FrozenEstimates` are the remaining
canonical estimates of Section 12. They are only needed for errors below
`thermal β = (1 + log β)/β`. The implications below do not assert the estimates.
-/

open MeasureTheory Set Filter

namespace LJ.Exp.Finite

open Low (Site)
open LowStatement (confs partition)

lemma thermal_le_one {β : ℝ} (hb : 1 ≤ β) : thermal β ≤ 1 := by
  have hb0 : 0 < β := by linarith
  exact (div_le_one hb0).mpr (by linarith [Real.log_le_sub_one_of_pos hb0])

/-- Section 12 after subtracting the tilt. The reference `f` is per particle:
`β (P_t / r_t - m_t)`. Below, one value must serve *all* particle numbers,
domains, and grid lengths at the specified thermodynamic parameters. -/
structure Matched (β θ C f E : ℝ) (Λ : Set Plane) {N : ℕ} (U H : (Fin N → Plane) → ℝ) : Prop where
  trial : Real.exp (N * f - C * β * N * E) ≤ partition β Λ U
  upper : Real.log (partition β Λ U) + θ * β * canonMean β Λ U H ≤ N * f + C * β * N * E

lemma Matched.compare {β θ C f E : ℝ} {Λ : Set Plane} {N : ℕ} {U H : (Fin N → Plane) → ℝ}
    (h : Matched β θ C f E Λ U H) : Comparison β θ C E Λ U H :=
  ⟨N * f, h.trial, h.upper⟩

lemma Matched.of_reward {β θ C f E : ℝ} {Λ : Set Plane} {N : ℕ} {U H : (Fin N → Plane) → ℝ}
    (hβ : 0 ≤ β) (hθ : 0 ≤ θ) (hH : Measurable H) (hh : ∀ x, 0 ≤ H x ∧ H x ≤ N)
    (hl : Real.exp (N * f - C * β * N * E) ≤ partition β Λ U)
    (hu : rewarded β θ Λ U H ≤ ENNReal.ofReal (Real.exp (N * f + C * β * N * E))) :
    Matched β θ C f E Λ U H := by
  have h := (reward_jensen hβ hθ hH hh ((Real.exp_pos _).trans_le hl)).trans hu
  exact ⟨hl, Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h)⟩

def HardEstimates : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ k τ : ℝ, 0 < k → 0 < τ → τ ≤ 1 / 50 →
    ∃ α θ C β₀ : ℝ, 0 < α ∧ 0 < θ ∧ 0 < C ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∃ f : ℝ,
    ∀ N : ℕ, 1 ≤ N → ∀ Λ : Set Plane, Local.HardBox ρ k N Λ →
    ∀ u : ℝ, 1 ≤ u → u ≤ cap α β → u ≤ √N → bn n u < thermal β →
      Matched β θ C f (bn n u) Λ (N := N) (Gen.energy m n) (wallHex m n τ)

def PeriodicEstimates : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 50 →
    ∃ α θ C β₀ : ℝ, 0 < α ∧ 0 < θ ∧ 0 < C ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∃ f : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ b₁ b₂ : Site,
    (b₁.1 * b₂.2 - b₁.2 * b₂.1).natAbs = N →
    ∀ u : ℝ, 1 ≤ u → u ≤ cap α β → u ≤ wPer m n b₁ b₂ → bn n u < thermal β →
      Matched β θ C f (bn n u) (perDom m n b₁ b₂) (N := N)
        (perE m n b₁ b₂) (torusHex m n τ b₁ b₂)

def FrozenEstimates : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ tp τ : ℝ, 1 < tp → 0 < τ → τ ≤ 1 / 50 →
    ∃ α α₁ θ C β₀ : ℝ, 0 < α ∧ 0 < α₁ ∧ 0 < θ ∧ 0 < C ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ t ∈ Icc 1 tp, ∃ f : ℝ, ∀ S : Finset Site, S.Nonempty →
    ∀ Λ : Set Plane, MeasurableSet Λ → Local.FrozenBox (ell m n t) S Λ →
    ∀ u : ℝ, 1 ≤ u → u ≤ cap α β →
    let ℓ := ell m n t
    let E := bn n u + u ^ 2 * bdry S / S.card
    let cmp := fun e => Matched β θ C f e Λ (N := S.card) (frozenE m n ℓ S) (frozenHex ℓ τ S)
    (E + hLam ℓ S Λ / S.card < thermal β → cmp (E + hLam ℓ S Λ / S.card)) ∧
    (u ≤ cap α₁ √β → E < thermal β → cmp E)

theorem finiteHard_of_estimates (h : HardEstimates) : FiniteHard := by
  intro m n hn hm k R ε hk hR hε
  obtain ⟨τ, K, ht, ht', hK, he⟩ := propagate_hard (Gen.spacing_pos hn hm) hR hε
  obtain ⟨α, θ, C, β₀, ha, hθ, hC, hb, hall⟩ := h m n hn hm k τ hk ht ht'
  obtain ⟨D, β₁, hD, -, hgeo⟩ := hard_geometric hn hm hk hR hε
  refine ⟨α, max (K * (2 * C / θ)) D, max β₀ β₁, ha, by positivity, by positivity,
    fun β hβ₀ ρ hρ hρ' N hN Λ hΛ => ?_⟩
  obtain ⟨hβ, hβ₁⟩ := max_le_iff.mp hβ₀
  have hb' := hb.trans_le hβ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set u := min (cap α β) √N
  have hu : 1 ≤ u := le_min (one_le_cap ha hb') (Real.one_le_sqrt.mpr (by exact_mod_cast hN))
  by_cases hE : bn n u < thermal β
  swap
  · exact (hgeo β hβ₁ ρ hρ hρ' N hN Λ hΛ α ha (le_of_not_gt hE)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (bn_pos n hu).le)
  obtain ⟨f, hf⟩ := hall β hβ ρ hρ hρ'
  have hcmp := (hf N hN Λ hΛ u hu (min_le_left _ _) (min_le_right _ _) hE).compare
  have hmeas : Measurable (wallHex m n τ (N := N)) :=
    measurable_hexCount τ (fun x => Gen.resc (Gen.spacing m n) x)
      (fun i => by unfold Gen.resc; fun_prop) id
  refine (hcmp.mean (B := 0) hθ hb' hN hK.le hmeas
    (fun x => ⟨hexCount_nonneg _ _ _, hexCount_le _ _ _⟩)
    (fun x => by positivity) (Eventually.of_forall fun x => ?_)).trans ?_
  · rw [div_mul_cancel₀ _ hN'.ne', add_zero]; exact he x
  rw [zero_div, add_zero]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (bn_pos n hu).le

theorem finitePeriodic_of_estimates (h : PeriodicEstimates) : FinitePeriodic := by
  intro m n hn hm R ε hR hε
  obtain ⟨τ, K, ht, ht', hK, he⟩ := propagate_periodic (Gen.spacing_pos hn hm) hR hε
  obtain ⟨α, θ, C, β₀, ha, hθ, hC, hb, hall⟩ := h m n hn hm τ ht ht'
  obtain ⟨D, β₁, hD, h₁, hgeo⟩ := periodic_uniform hn hm hR hε
  refine ⟨α, max (K * (2 * C / θ)) D, max β₀ β₁, ha, by positivity, by positivity,
    fun β hβ₀ N hN b₁ b₂ hdet => ?_⟩
  obtain ⟨hβ, hβ₁⟩ := max_le_iff.mp hβ₀
  have hb' := hb.trans_le hβ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let w := wPer m n b₁ b₂
  let u := min (cap α β) (max 1 w)
  have hu : 1 ≤ u := le_min (one_le_cap ha hb') (le_max_left _ _)
  by_cases hE : bn n u < thermal β
  swap
  · exact (hgeo β hβ₁ N hN b₁ b₂ hdet).trans (mul_le_mul (le_max_right _ _)
      (le_of_not_gt hE) (thermal_pos (h₁.trans hβ₁)).le (by positivity))
  have hw : 1 ≤ w := by
    by_contra! h'
    have hu1 : u = 1 := hu.antisymm' ((min_le_right _ _).trans (max_le le_rfl h'.le))
    exact (hE.trans_le (thermal_le_one (h₁.trans hβ₁))).ne (by rw [hu1, bn_one])
  have huw : u ≤ w := (min_le_right _ _).trans (max_le hw le_rfl)
  obtain ⟨f, hf⟩ := hall β hβ
  have hcmp := (hf N hN b₁ b₂ hdet u hu (min_le_left _ _) huw hE).compare
  have hmeas : Measurable (torusHex m n τ b₁ b₂ (N := N)) :=
    measurable_hexCount τ (fun x => Gen.resc (Gen.spacing m n) (lift m n b₁ b₂ x))
      (fun i => by unfold Gen.resc lift; fun_prop) (fun i => (i, 0))
  refine (hcmp.mean (B := 0) hθ hb' hN hK.le hmeas
    (fun x => ⟨hexCount_nonneg _ _ _, hexCount_le _ _ _⟩)
    (fun x => by positivity) (Eventually.of_forall fun x => ?_)).trans ?_
  · rw [div_mul_cancel₀ _ hN'.ne', add_zero]; exact he b₁ b₂ x
  rw [zero_div, add_zero]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (bn_pos n hu).le

theorem finiteFrozen_of_estimates (h : FrozenEstimates) : FiniteFrozen := by
  intro m n hn hm tp R ε htp hR hε
  obtain ⟨τ, K, L, ht, ht', hK, hL, he⟩ := propagate_frozen (Gen.spacing_pos hn hm) hR hε
  obtain ⟨α, α₁, θ, C, β₀, ha, ha₁, hθ, hC, hb, hall⟩ := h m n hn hm tp τ htp ht ht'
  obtain ⟨D, β₁, hD, h₁, hgeo⟩ := frozen_uniform hn hm htp hR hε
  let C' := max (K * (2 * C / θ) + L) D
  refine ⟨α, min α₁ α, C', max β₀ β₁, ha, lt_min ha₁ ha, by unfold C'; positivity,
    by positivity, fun β hβ t htr S hS Λ hmΛ hΛ u hu => ?_⟩
  have hb₀ := (le_max_left _ _).trans hβ
  have hb' := hb.trans_le hb₀
  have hβ₁ := (le_max_right _ _).trans hβ
  have hβ1 := h₁.trans hβ₁
  let ℓ := ell m n t
  have hℓ : 0 < ℓ := ell_pos hn hm (zero_lt_one.trans_le htr.1)
  have hN : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hN' : (0 : ℝ) < S.card := by exact_mod_cast hN
  let E := bn n u + u ^ 2 * bdry S / S.card
  have hbd : (bdry S : ℝ) / S.card ≤ E := by
    have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu
    exact (div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hu2) hN'.le).trans
      (le_add_of_nonneg_left (bn_pos n hu).le)
  have hmeas : Measurable (frozenHex ℓ τ S (N := S.card)) :=
    measurable_hexCount τ (fun x => Gen.resc ℓ (Local.withFrozen ℓ S x)) (fun i => by
      rcases i with i | p <;> simp only [Gen.resc, Local.withFrozen, Sum.elim_inl, Sum.elim_inr] <;>
        fun_prop) Sum.inl
  have hmΩ : MeasurableSet (confs Λ S.card) := by
    rw [Low.confs_eq_pi]; exact MeasurableSet.univ_pi fun _ => hmΛ
  obtain ⟨f, hf⟩ := hall β hb₀ t htr
  have main : ∀ e : ℝ, E ≤ e →
      (e < thermal β → Matched β θ C f e Λ (N := S.card) (frozenE m n ℓ S) (frozenHex ℓ τ S)) →
      canonMean β Λ (N := S.card) (frozenE m n ℓ S) (frozenDef m n ℓ R ε S) ≤ C' * e := by
    intro e he' hc
    by_cases hsmall : e < thermal β
    swap
    · exact (hgeo β hβ₁ t htr S hS Λ hmΛ hΛ).trans
        (mul_le_mul (le_max_right _ _) (le_of_not_gt hsmall) (thermal_pos hβ1).le
          (by unfold C'; positivity))
    have hde := hbd.trans he'
    have he0 : 0 ≤ e := le_trans (by positivity) hde
    refine ((hc hsmall).compare.mean (B := L * bdry S) hθ hb' hN hK.le hmeas
      (fun x => ⟨hexCount_nonneg _ _ _, hexCount_le _ _ _⟩)
      (fun x => by unfold frozenDef; positivity) ?_).trans ?_
    · filter_upwards [ae_restrict_mem hmΩ] with x hx
      rw [frozenDef, div_mul_cancel₀ _ hN'.ne']
      exact he ℓ hℓ S Λ hΛ x hx
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) he0)
    rw [add_mul, mul_div_assoc L]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hde hL)
  have hh := hf S hS Λ hmΛ hΛ u hu
  constructor
  · intro hu'
    exact main _ (le_add_of_nonneg_right (by positivity)) (hh hu').1
  · intro hu'
    have hs := Real.sqrt_nonneg β
    have hu₁ : u ≤ cap α₁ √β := hu'.trans (Nat.cast_le.mpr (Nat.floor_mono
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) hs))))
    have hu₂ : u ≤ cap α β := hu'.trans (Nat.cast_le.mpr (Nat.floor_mono
      (Real.exp_le_exp.mpr (mul_le_mul (min_le_right _ _)
        (Real.sqrt_le_iff.mpr ⟨hb'.le, by nlinarith⟩) hs ha.le))))
    exact main E le_rfl ((hh hu₂).2 hu₁)

end LJ.Exp.Finite
