import LJExp.Finite.Comparisons

/-!
# Reduction to the restricted reward integrals

Only geometric errors below `1 / β` occur in these three hypotheses.
The integral in `Core` is over configurations whose excess is at most
`L N/β` but whose number of failed mobile hexagons is greater than `N E`.
For the hard and periodic problems only the actual length in Theorem 1.10
is tested. The two frozen cutoffs have separate hypotheses.
-/

open MeasureTheory Set Filter
open scoped Real

namespace LJ.Exp.Finite

open Low (Site)
open LowStatement (confs)

def HardCore : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ k τ : ℝ, 0 < k → 0 < τ → τ ≤ 1 / 50 →
    ∀ θ₀ L : ℝ, 0 < θ₀ → 0 < L →
    ∃ α θ C β₀ : ℝ, 0 < α ∧ 0 < θ ∧ θ ≤ θ₀ ∧ 0 < C ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N →
    ∀ Λ : Set Plane, Local.HardBox ρ k N Λ →
      let E := bn n (min (cap α β) √N)
      E < 1 / β → Core β θ L C E (N * Gen.e m n) Λ (N := N) (Gen.energy m n) (wallHex m n τ)

def PeriodicCore : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 50 →
    ∀ θ₀ L : ℝ, 0 < θ₀ → 0 < L →
    ∃ α θ C β₀ : ℝ, 0 < α ∧ 0 < θ ∧ θ ≤ θ₀ ∧ 0 < C ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ N : ℕ, 1 ≤ N → ∀ b₁ b₂ : Site, (Low.dt b₁ b₂).natAbs = N →
      let E := bn n (min (cap α β) (max 1 (wPer m n b₁ b₂)))
      E < 1 / β → Core β θ L C E (N * Gen.e m n) (perDom m n b₁ b₂) (N := N)
        (perE m n b₁ b₂) (torusHex m n τ b₁ b₂)

def FrozenCore : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ tp τ : ℝ, 1 < tp → 0 < τ → τ ≤ 1 / 50 →
    ∀ θ₀ L : ℝ, 0 < θ₀ → 0 < L →
    ∃ α α₁ θ C β₀ : ℝ, 0 < α ∧ 0 < α₁ ∧ 0 < θ ∧ θ ≤ θ₀ ∧ 0 < C ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ t ∈ Icc 1 tp, ∀ S : Finset Site, S.Nonempty →
    ∀ Λ : Set Plane, MeasurableSet Λ → Local.FrozenBox (ell m n t) S Λ →
    ∀ u : ℝ, 1 ≤ u →
      let ℓ := ell m n t
      let E := bn n u + u ^ 2 * bdry S / S.card
      let test := fun e => e < 1 / β → Core β θ L C e (frozenRef m n ℓ S) Λ
        (N := S.card) (frozenE m n ℓ S) (frozenHex ℓ τ S)
      (u ≤ cap α β → test (E + hLam ℓ S Λ / S.card)) ∧ (u ≤ cap α₁ √β → test E)

theorem finiteHard_of_core (hc : HardCore) : FiniteHard := by
  intro m n hn hm k R ε hk hR hε
  obtain ⟨τ, K, ht, ht', hK, hp⟩ := propagate_hard (Gen.spacing_pos hn hm) hR hε
  obtain ⟨θ₀, A, β₁, ht0, hA, hb, hall⟩ := hard_comparison hn hm hk ht ht'
  let L := 4 * (4 * A + 1)
  obtain ⟨α, θ, C, β₀, ha, hθ, hθ', hC, hb0, h⟩ :=
    hc m n hn hm k τ hk ht ht' θ₀ L ht0 (by unfold L; positivity)
  refine ⟨α, K * (2 * (4 * A + C + θ + 2) / θ), max β₀ β₁,
    ha, by positivity, by positivity, fun β hβ ρ hρ hd N hN Λ hΛ => ?_⟩
  obtain ⟨hb1, hb2⟩ := max_le_iff.mp hβ
  have hb' := hb.trans hb2
  have hb'0 := hb0.trans_le hb1
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let u := min (cap α β) √N
  have hu : 1 ≤ u := le_min (one_le_cap ha hb'0) (Real.one_le_sqrt.mpr hN')
  have hw : u ≤ √N := min_le_right _ _
  have hn' := zero_lt_one.trans_le hN'
  have hu0 := zero_lt_one.trans_le hu
  have hsize : 1 ≤ β * N * bn n u := by
    have h1 : u ≤ β * N := hw.trans ((Real.sqrt_le_iff.mpr ⟨hn'.le, by nlinarith⟩).trans
      (le_mul_of_one_le_left hn'.le hb'))
    exact (show (1 : ℝ) = u * (1 / u) by field_simp).le.trans
      (mul_le_mul h1 (inv_le_bn n hu) (by positivity) (by positivity))
  have ht2 := hall β hb2 ρ hρ hd N hN Λ hΛ u hu hw
  have cmp := ht2.compare_core hθ hθ' hC (L := L) le_rfl hsize (h β hb1 ρ hρ hd N hN Λ hΛ)
  have h1 := cmp.mean (B := 0) (f := fun x => (Gen.nDefective (Gen.spacing m n) R ε x : ℝ) / N)
    hθ hb'0 hN hK.le ht2.meas ht2.bounds (fun _ => by positivity) (ae_of_all _ fun x => by
      rw [div_mul_cancel₀ _ hn'.ne', add_zero]; exact hp x)
  rw [zero_div, add_zero] at h1
  exact h1

theorem finitePeriodic_of_core (hc : PeriodicCore) : FinitePeriodic := by
  intro m n hn hm R ε hR hε
  have hma := Gen.spacing_pos hn hm
  obtain ⟨τ, K, ht, ht', hK, hp⟩ := propagate_periodic hma hR hε
  obtain ⟨θ₀, A, β₁, ht0, hA, hb, hall⟩ := periodic_comparison hn hm ht ht'
  let L := 4 * (4 * A + 1)
  obtain ⟨α, θ, C, β₀, ha, hθ, hθ', hC, hb0, h⟩ :=
    hc m n hn hm τ ht ht' θ₀ L ht0 (by unfold L; positivity)
  refine ⟨α, K * (2 * (4 * A + C + θ + 2) / θ), max β₀ β₁,
    ha, by positivity, by positivity, fun β hβ N hN b₁ b₂ hd => ?_⟩
  obtain ⟨hb1, hb2⟩ := max_le_iff.mp hβ
  have hb'0 := hb0.trans_le hb1
  have hn' : (0 : ℝ) < N := by exact_mod_cast hN
  let u := min (cap α β) (max 1 (wPer m n b₁ b₂))
  have hu : 1 ≤ u := le_min (one_le_cap ha hb'0) (le_max_left _ _)
  have hw : u ≤ max 1 (wPer m n b₁ b₂) := min_le_right _ _
  have hsize : 1 ≤ β * N * bn n u := (period_size hma hN hd hu hw).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb.trans hb2) hn'.le) (bn_pos n hu).le)
  have ht2 := hall β hb2 N hN b₁ b₂ hd u hu hw
  have cmp := ht2.compare_core hθ hθ' hC (L := L) le_rfl hsize (h β hb1 N hN b₁ b₂ hd)
  have h1 := cmp.mean (B := 0) (f := fun x => (Nat.card {i : Fin N //
    ¬ Gen.Regular (Gen.spacing m n) R ε (lift m n b₁ b₂ x) (i, 0)} : ℝ) / N)
    hθ hb'0 hN hK.le ht2.meas ht2.bounds (fun _ => by positivity) (ae_of_all _ fun x => by
      rw [div_mul_cancel₀ _ hn'.ne', add_zero]; exact hp b₁ b₂ x)
  rw [zero_div, add_zero] at h1
  exact h1

theorem finiteFrozen_of_core (hc : FrozenCore) : FiniteFrozen := by
  intro m n hn hm tp R ε htp hR hε
  have ha0 := ell_pos hn hm (show 0 < tp by linarith)
  obtain ⟨τ, K, B, ht, ht', hK, hB, hp⟩ := propagate_frozen (Gen.spacing_pos hn hm) hR hε
  obtain ⟨θ₀, A, β₁, ht0, hA, hb, hall⟩ := frozen_comparison hn hm ha0 ht ht'
  let L := 4 * (4 * A + 1)
  obtain ⟨α, α₁, θ, C, β₀, ha, ha₁, hθ, hθ', hC, hb0, h⟩ :=
    hc m n hn hm tp τ htp ht ht' θ₀ L ht0 (by unfold L; positivity)
  let D := K * (2 * (4 * A + C + θ + 2) / θ)
  refine ⟨α, α₁, D + B, max β₀ β₁, ha, ha₁, by unfold D; positivity, by positivity,
    fun β hβ t htr S hS Λ hmΛ hΛ u hu => ?_⟩
  obtain ⟨hb1, hb2⟩ := max_le_iff.mp hβ
  have hb' := hb.trans hb2
  have hb'0 := hb0.trans_le hb1
  let ℓ := ell m n t
  have hl : ell m n tp ≤ ℓ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith [htr.1]) htr.2 (neg_nonpos.mpr (by positivity)))
    (Gen.spacing_pos hn hm).le
  have hN := Finset.card_pos.mpr hS
  have hn' : (0 : ℝ) < S.card := by exact_mod_cast hN
  have hd : (1 : ℝ) ≤ bdry S := by exact_mod_cast bdry_pos hS
  have hg : (bdry S : ℝ) / S.card ≤ bn n u + u ^ 2 * bdry S / S.card :=
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ hu))
      hn'.le).trans (le_add_of_nonneg_left (bn_pos n hu).le)
  have main (E : ℝ) (he : (bdry S : ℝ) / S.card ≤ E)
      (hr : E < 1 / β → Core β θ L C E (frozenRef m n ℓ S) Λ (N := S.card)
        (frozenE m n ℓ S) (frozenHex ℓ τ S)) :
      canonMean β Λ (N := S.card) (frozenE m n ℓ S) (frozenDef m n ℓ R ε S) ≤ (D + B) * E := by
    have hsize : 1 ≤ β * S.card * E := by
      rw [mul_assoc]
      exact one_le_mul_of_one_le_of_one_le hb' (hd.trans (by rw [mul_comm]; exact (div_le_iff₀ hn').mp he))
    have ht2 := hall β hb2 ℓ hl (ell_le hn hm htr.1) S hS Λ hmΛ hΛ E (le_trans (by positivity) he)
    have cmp := ht2.compare_core hθ hθ' hC le_rfl hsize hr
    refine (cmp.mean (B := B * bdry S) hθ hb'0 hN hK.le ht2.meas ht2.bounds
      (fun x => by unfold frozenDef; positivity) ?_).trans ?_
    · filter_upwards [ae_restrict_mem ht2.ens.measBox] with x hx
      rw [frozenDef, div_mul_cancel₀ _ hn'.ne']
      exact hp ℓ (ha0.trans_le hl) S Λ hΛ x hx
    rw [add_mul, mul_div_assoc B]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he hB)
  have hs := h β hb1 t htr S hS Λ hmΛ hΛ u hu
  exact ⟨fun h1 => main _ (hg.trans (le_add_of_nonneg_right (by positivity))) (hs.1 h1),
    fun h1 => main _ hg (hs.2 h1)⟩

end LJ.Exp.Finite
