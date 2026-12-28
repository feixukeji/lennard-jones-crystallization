import LJExp.Finite.VolumeScale

/-!
# Upper bounds for the hard-wall and frozen canonical integrals

The hard-wall cell count follows from the two widths, uniformly in density.
For frozen domains the change of variables takes the exterior to the optimal
lattice; `cost_compare` controls the energy change with an absolute factor two.
-/

open MeasureTheory Set Filter
open scoped ENNReal Real

namespace LJ.Exp.Finite

open Low (Site SPair IsCfg LZ HB sites)
open Local (Lab Lb pts withFrozen HardBox FrozenBox)

variable {N : ℕ} {m n a ℓ k ρ β c : ℝ} {S : Finset Site} {Λ : Set Plane}

private lemma flat_transport {Γ : AddSubgroup Plane} {F : Set Plane} {κ : Type}
    {x : Fin N → Plane} {y : κ → Plane} (e : κ → ↥(Lab Γ F : Set (Lb N)))
    (he : Function.Bijective e) (hy : Function.Injective y)
    (hp : ∀ i, physical a (pts Γ F x (e i)) = y i) :
    Function.Injective (pts Γ F x) ∧ range (physical a ∘ pts Γ F x) = range y := by
  refine ⟨?_, ?_⟩
  · intro i j h
    obtain ⟨i, rfl⟩ := he.surjective i
    obtain ⟨j, rfl⟩ := he.surjective j
    exact congrArg e (hy (by rw [← hp, ← hp, h]))
  · rw [← he.surjective.range_comp (physical a ∘ pts Γ F x)]
    exact congrArg range (funext hp)

lemma free_control (hn : 2 < n) (hm : n < m) :
    ∃ A : ℝ, 0 < A ∧ ∀ {N : ℕ} (x : Fin N → Plane), Function.Injective x →
      VolBounds ⊥ (triPoint aLJ '' (∅ : Set Site)) x
        (A * Gen.excess m n (physical (Gen.spacing m n) ∘ x)) := by
  have ha := Gen.spacing_pos hn hm
  obtain ⟨P, h0, -⟩ := Low.exists_good hn hm ha le_rfl
  obtain ⟨c, hc, h⟩ := Low.isCfg_free hn hm P (h0 rfl)
  obtain ⟨A, hA, h1⟩ := bounds_of_cfg (P := P) ha hc
  refine ⟨A, hA, fun {N} x hx => ?_⟩
  have hi := (physical_inj ha).comp hx
  obtain ⟨h2, h3⟩ := flat_transport (x := x) _ Local.bL_bijective hi
    (a := Gen.spacing m n) (fun i => by rw [Local.pts_bL]; rfl)
  exact h1 h2 (by rw [h3]; exact h _ _ hi)

lemma frozen_control (hn : 2 < n) (hm : n < m) :
    ∃ A : ℝ, 0 < A ∧ ∀ (S : Finset Site) (x : Fin S.card → Plane),
      Function.Injective (withFrozen aLJ S x) →
      VolBounds ⊥ (triPoint aLJ '' {p | p ∉ S}) x
        (A * frozenCost m n (Gen.spacing m n) S (physical (Gen.spacing m n) ∘ x)) := by
  have ha := Gen.spacing_pos hn hm
  obtain ⟨P, -, c, hc, h⟩ := Low.exists_good hn hm ha le_rfl
  obtain ⟨A, hA, h1⟩ := bounds_of_cfg (P := P) ha hc
  refine ⟨A, hA, fun S x hx => ?_⟩
  let a := Gen.spacing m n
  let y := physical a ∘ x
  have he : physical a ∘ withFrozen aLJ S x = withFrozen a S y := by
    funext i
    rcases i with j | p
    · rfl
    · exact phys_lattice _ _
  have hi : Function.Injective (withFrozen a S y) := by
    rw [← he]; exact (physical_inj ha).comp hx
  have hp (i) : physical a (pts ⊥ (triPoint aLJ '' {p | p ∉ S}) x (Local.eFr S i)) =
      withFrozen a S y i := by rw [Local.pts_eFr, ← he]; rfl
  obtain ⟨h2, h3⟩ := flat_transport _ (Local.eFr_bijective hx) hi hp
  have h4 := h S y hi
  rw [SPair.dB, Fintype.card_fin, sub_self, mul_zero, sub_zero] at h4
  exact h1 h2 (by rw [h3]; exact h4)

lemma wall_cells (ha : 0 < a) (hk : 0 < k) :
    ∃ B : ℝ, 0 < B ∧ ∀ (ρ : ℝ), 0 < ρ → ∀ N : ℕ, 1 ≤ N →
      ∀ Λ : Set Plane, HardBox ρ k N Λ → ∃ M : Finset Site,
        (∀ z ∈ rescaledBox a Λ, Local.cellIdx (aLJ / 2) z ∈ M) ∧ (M.card : ℝ) ≤ B * N := by
  have ha' := aLJ_pos
  let K := aLJ / a * k + aLJ
  have hK : 0 < K := by unfold K; positivity
  refine ⟨π * K ^ 2 / (aLJ / 2) ^ 2, by positivity, fun ρ hρ N hN Λ hΛ => ?_⟩
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs := Real.one_le_sqrt.mpr hn1
  have hv : volume Λ ≠ 0 := by rw [hΛ.area]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨d, hw⟩ := Local.hard_widths hΛ.compact hΛ.convex hv (by positivity) hΛ.perimeter
  obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero hv
  let z' := (aLJ / a) • z
  have hball : ∀ w ∈ rescaledBox a Λ, ‖w - z'‖ ≤ aLJ / a * (k * √N) := by
    intro w hw'
    have hcoord (i) : (physical a w i - z i) ^ 2 ≤ (k * √N / 2) ^ 2 := by
      have h1 := hw (physical a w) hw' i
      have h2 := hw z hz i
      exact sq_le_sq' (by linarith [h1.1, h2.2]) (by linarith [h1.2, h2.1])
    have hdist : ‖physical a w - z‖ ≤ k * √N := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [Low.norm_two, PiLp.sub_apply, PiLp.sub_apply]
      nlinarith [hcoord 0, hcoord 1, sq_nonneg (k * √N)]
    have he : w - z' = (aLJ / a) • (physical a w - z) := by
      rw [smul_sub, physical, smul_smul, show aLJ / a * (a / aLJ) = 1 by field_simp, one_smul]
    rw [he, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hdist (by positivity)
  have hc : ∀ w ∈ rescaledBox a Λ, Local.cellSet (Local.cellIdx (aLJ / 2) w) ⊆
      Metric.closedBall z' (K * √N) := by
    intro w hw' p hp
    have hd : ‖p - w‖ ≤ aLJ := le_of_sq_le_sq
      ((Local.norm_sq_lt_of_cellIdx_eq (half_pos ha') hp).le.trans (by nlinarith [sq_nonneg aLJ])) ha'.le
    rw [mem_closedBall_iff_norm]
    refine (norm_sub_le_norm_sub_add_norm_sub p w z').trans ?_
    unfold K; linarith [hball _ hw', mul_le_mul_of_nonneg_left hs ha'.le]
  obtain ⟨M, hm, hM⟩ := Local.cells_of_vol (by positivity)
    (Local.volume_disc (show 0 ≤ K * √N by positivity) z').le hc
  refine ⟨M, hm, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hM
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- The upper logarithmic partition bound, uniform in `ρ`, with no restriction on `N`. -/
theorem hard_upper (hn : 2 < n) (hm : n < m) (hk : 0 < k) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ ρ : ℝ, 0 < ρ →
    ∀ N : ℕ, 1 ≤ N → ∀ Λ : Set Plane, HardBox ρ k N Λ →
    LZ Λ (N := N) (Gen.energy m n) (N * Gen.e m n) (β / 2) ≤ N * (C - Real.log β) := by
  let a := Gen.spacing m n
  have ha : 0 < a := Gen.spacing_pos hn hm
  have ha' := aLJ_pos
  obtain ⟨A, hA, h⟩ := free_control hn hm
  obtain ⟨D, hD, hw⟩ := wall_cells ha hk
  let B := D * (2 * 65 ^ 6 * 1.545 / 2)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨(a / aLJ) ^ 2 * B * (2 * A) + 1, max 1 (2e10 * (2 * A)),
    by positivity, le_max_left _ _, fun β hβ ρ hρ N hN Λ hΛ => ?_⟩
  obtain ⟨M, hM, hcount⟩ := hw ρ hρ N hN Λ hΛ
  have he := Low.hard_ens hn hm hρ hN hΛ (N * Gen.e m n)
  let d := fun x : Fin N → Plane => A * Gen.excess m n (physical a ∘ x)
  have hd : Measurable d :=
    (((he.mU.comp (phys_measurable a)).sub_const _).const_mul A)
  have hb : 0 < β := zero_lt_one.trans_le ((le_max_left _ _).trans hβ)
  have hu := half_scale hA ((le_max_right _ _).trans hβ)
  have hv := plane_volume hM hcount ∅ hd (Local.volume_not_injective N) h hu
  have hcomp : ∀ᵐ x : Fin N → Plane, d (Gen.resc a x) ≤ A * (Gen.energy m n x - N * Gen.e m n) := by
    refine ae_of_all _ fun x => ?_
    have e : physical a ∘ Gen.resc a x = x := funext (physical_resc ha x)
    unfold d; rw [e]; exact le_rfl
  simpa only [add_zero] using lz_upper he hb hA hB ha le_rfl hcomp hv

theorem frozen_upper (hn : 2 < n) (hm : n < m) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ Gen.spacing m n → ∀ S : Finset Site, S.Nonempty →
    ∀ Λ : Set Plane, MeasurableSet Λ → FrozenBox ℓ S Λ →
    LZ Λ (N := S.card) (HB m n ℓ S) (HB m n ℓ S (sites ℓ S)) (β / 2) ≤
      S.card * (C - Real.log β) := by
  let a := Gen.spacing m n
  have ha : 0 < a := Gen.spacing_pos hn hm
  have ha' := aLJ_pos
  obtain ⟨A, hA, h⟩ := frozen_control hn hm
  let B : ℝ := 16 * (2 * 65 ^ 6 * 1.545 / 2)
  have hB : 0 < B := by unfold B; positivity
  have hA' : 0 < A * 2 := by positivity
  refine ⟨(a / aLJ) ^ 2 * B * (2 * (A * 2)) + 1, max 1 (2e10 * (2 * (A * 2))),
    by positivity, le_max_left _ _, fun β hβ ℓ hℓ hle S hS Λ hmΛ hΛ => ?_⟩
  obtain ⟨M, hM, hcount⟩ := Local.box_cells hℓ hΛ.2
  have hcount' : (M.card : ℝ) ≤ 16 * S.card := by exact_mod_cast hcount
  have he := (frozen_ensemble hn hm hℓ hle hS hmΛ hΛ).1
  let d := fun x : Fin S.card → Plane => A * frozenCost m n a S (physical a ∘ x)
  have hd : Measurable d :=
    (((Low.measurable_HB hn hm ha S).comp (phys_measurable a)).sub_const _).const_mul A
  have hb : 0 < β := zero_lt_one.trans_le ((le_max_left _ _).trans hβ)
  have hu := half_scale hA' ((le_max_right _ _).trans hβ)
  have hv := plane_volume (scaled_cells hℓ hM) hcount' {p | p ∉ S} hd
    (Local.volume_not_frozen_inj aLJ_pos S) (h S) hu
  have hcomp : ∀ᵐ x : Fin S.card → Plane, d (Gen.resc ℓ x) ≤ A * 2 * frozenCost m n ℓ S x := by
    filter_upwards [show ∀ᵐ x : Fin S.card → Plane, Function.Injective (withFrozen ℓ S x)
      from Local.volume_not_frozen_inj hℓ S] with x hx
    have e : physical a ∘ Gen.resc ℓ x = (a / ℓ) • x := by
      funext i
      rw [Function.comp_apply, physical, Gen.resc, smul_smul, Pi.smul_apply,
        show a / aLJ * (aLJ / ℓ) = a / ℓ by field_simp]
    have h1 := cost_compare hn hm hℓ ((one_le_div hℓ).mpr hle) hle hx
    rw [div_mul_cancel₀ _ hℓ.ne'] at h1
    unfold d
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hA.le
  simpa only [add_zero] using lz_upper he hb hA' hB hℓ hle hcomp hv

end LJ.Exp.Finite
