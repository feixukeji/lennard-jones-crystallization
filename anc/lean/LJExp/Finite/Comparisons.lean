import LJExp.Finite.RewardBand
import LJExp.Finite.WallAll

/-!
# Two temperatures with a fixed positive reward in all three geometries

The periodic zero-mode cost is paid using `u ≤ max 1 wPer` and the
shortest-vector bound. No restriction on the aspect ratio is required.
For frozen domains the estimates relative to the actual reference energy
hold even with `E = 0`.
-/

open MeasureTheory Set Filter
open scoped Real

namespace LJ.Exp.Finite

open Low (Site HB sites LZ)
open LowStatement (torusEnergy)

variable {N : ℕ} {m n k a τ β u : ℝ} {b₁ b₂ : Site}

private lemma pay {K d H : ℝ} (hK : 0 < K) (hh : H ≤ K * d) :
    4 * (1 / (4 * K)) * H ≤ d := by
  rw [show 4 * (1 / (4 * K)) * H = H / K by field_simp, div_le_iff₀ hK, mul_comm]
  exact hh

private lemma wall_static (hn : 2 < n) (hm : n < m) (ht : 0 < τ) (ht' : τ ≤ 1 / 50) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ} (x : Fin N → Plane), Function.Injective x →
      wallHex m n τ x ≤ K * (Gen.energy m n x - N * Gen.e m n) := by
  classical
  obtain ⟨K, hK, h⟩ := Local.card_nonhex_gen (Gen.pair hn hm)
  have ha := Gen.spacing_pos hn hm
  refine ⟨K * (τ ^ 2)⁻¹, by positivity, fun {N} x hx => ?_⟩
  have h1 := h τ ht ht' _ _ (Gen.resc_injective ha hx)
  rw [Gen.sq_resc ha, ← Gen.excess_eq hn hm hx] at h1
  rw [wallHex, hexCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h1

theorem hard_comparison (hn : 2 < n) (hm : n < m) (hk : 0 < k)
    (ht : 0 < τ) (ht' : τ ≤ 1 / 50) :
    ∃ θ A β₀ : ℝ, 0 < θ ∧ 0 < A ∧ 1 ≤ β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N →
    ∀ Λ : Set Plane, Local.HardBox ρ k N Λ → ∀ u : ℝ, 1 ≤ u → u ≤ √N →
      TwoTemps β θ A (bn n u) (N * Gen.e m n) Λ (N := N) (Gen.energy m n) (wallHex m n τ) := by
  obtain ⟨K, hK, hk'⟩ := wall_static hn hm ht ht'
  obtain ⟨A, β₁, hA, hb, hu⟩ := hard_upper hn hm hk
  obtain ⟨B, β₂, hB, -, hl⟩ := hard_lower_all hn hm hk
  refine ⟨1 / (4 * K), A + B, max β₁ β₂, by positivity, by positivity, hb.trans (le_max_left _ _),
    fun β hβ ρ hρ hd N hN Λ hΛ u h1 h2 => ?_⟩
  obtain ⟨hb1, hb2⟩ := max_le_iff.mp hβ
  have hb0 := zero_lt_one.trans_le (hb.trans hb1)
  have hE := bn_pos n h1
  refine ⟨Low.hard_ens hn hm hρ hN hΛ _, hb0, by positivity, by positivity, hE.le,
    measurable_hexCount τ (fun x => Gen.resc (Gen.spacing m n) x)
      (fun i => by unfold Gen.resc; fun_prop) id,
    fun x => ⟨hexCount_nonneg _ _ _, hexCount_le _ _ _⟩, ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae Low.ae_injective] with x hx
    exact pay hK (hk' x hx)
  · refine le_trans ?_ (hl β hb2 ρ hρ hd N hN Λ hΛ)
    linarith only [mul_le_mul_of_nonneg_left (bn_antitone hn h1 h2)
      (show 0 ≤ B * β * N by positivity), show 0 ≤ A * (N + β * N * bn n u) by positivity]
  · refine (hu β hb1 ρ hρ N hN Λ hΛ).trans ?_
    linarith only [show 0 ≤ B * N + (A + B) * β * N * bn n u by positivity]

noncomputable def frozenRef (m n ℓ : ℝ) (S : Finset Site) := HB m n ℓ S (sites ℓ S)

theorem frozen_comparison (hn : 2 < n) (hm : n < m) (ha : 0 < a)
    (ht : 0 < τ) (ht' : τ ≤ 1 / 50) :
    ∃ θ A β₀ : ℝ, 0 < θ ∧ 0 < A ∧ 1 ≤ β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ ℓ : ℝ, a ≤ ℓ → ℓ ≤ Gen.spacing m n →
    ∀ S : Finset Site, S.Nonempty → ∀ Λ : Set Plane, MeasurableSet Λ → Local.FrozenBox ℓ S Λ →
    ∀ E : ℝ, 0 ≤ E → TwoTemps β θ A E (frozenRef m n ℓ S) Λ (N := S.card)
      (frozenE m n ℓ S) (frozenHex ℓ τ S) := by
  classical
  obtain ⟨K, hK, hk'⟩ := static_frozen_all hn hm ht ht'
  obtain ⟨A, β₁, hA, hb, hu⟩ := frozen_upper hn hm
  obtain ⟨B, β₂, hB, -, hl⟩ := frozen_lower_even hn hm ha
  refine ⟨1 / (4 * K), A + B, max β₁ β₂, by positivity, by positivity, hb.trans (le_max_left _ _),
    fun β hβ ℓ hℓ hle S hS Λ hmΛ hΛ E hE => ?_⟩
  obtain ⟨hb1, hb2⟩ := max_le_iff.mp hβ
  have hb0 := zero_lt_one.trans_le (hb.trans hb1)
  have h0 := ha.trans_le hℓ
  have e : frozenE m n ℓ S (N := S.card) = HB m n ℓ S := by
    funext x; rw [frozenE, ← Low.HF_energy hn hm]; rfl
  rw [e, frozenRef]
  refine ⟨(frozen_ensemble hn hm h0 hle hS hmΛ hΛ).1, hb0, by positivity, by positivity, hE,
    measurable_hexCount τ (fun x => Gen.resc ℓ (Local.withFrozen ℓ S x)) (fun i => by
      rcases i with i | p <;> simp only [Gen.resc, Local.withFrozen, Sum.elim_inl, Sum.elim_inr] <;>
        fun_prop) Sum.inl,
    fun x => ⟨hexCount_nonneg _ _ _, hexCount_le _ _ _⟩, ?_, ?_, ?_⟩
  · filter_upwards [frozen_ae h0 hmΛ hΛ] with x hx
    refine pay hK ?_
    let T := Finset.univ.filter fun i : Fin S.card =>
      ¬ Local.Hexagonal τ (Gen.resc ℓ (Local.withFrozen ℓ S x)) (Sum.inl i)
    have h1 := hk' ℓ h0 hle S x hx (T.image Sum.inl) (by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hj).2)
    rw [Finset.card_image_of_injective _ Sum.inl_injective] at h1
    rw [frozenHex, hexCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact h1
  · refine le_trans ?_ (hl β hb2 ℓ hℓ hle S hS Λ hmΛ hΛ)
    linarith only [show 0 ≤ A * S.card + (A + B) * β * S.card * E by positivity]
  · refine (hu β hb1 ℓ h0 hle S hS Λ hmΛ hΛ).trans ?_
    linarith only [show 0 ≤ B * S.card + (A + B) * β * S.card * E by positivity]

lemma period_size (ha : 0 < Gen.spacing m n)
    (hN : 1 ≤ N) (hd : (Low.dt b₁ b₂).natAbs = N)
    (hu : 1 ≤ u) (hw : u ≤ max 1 (wPer m n b₁ b₂)) :
    1 ≤ (1 + Gen.spacing m n) * N * bn n u := by
  have hd' : Low.dt b₁ b₂ ≠ 0 := by omega
  have h1 := (wPer_bounds ha hd').2
  rw [hd] at h1
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : √(N : ℝ) ≤ N := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have h2 : u ≤ (1 + Gen.spacing m n) * N := hw.trans
    (max_le (by nlinarith) (h1.trans (by nlinarith)))
  exact (show (1 : ℝ) = u * (1 / u) by have := zero_lt_one.trans_le hu; field_simp).le.trans
    (mul_le_mul h2 (inv_le_bn n hu) (by have := zero_lt_one.trans_le hu; positivity) (by positivity))

theorem periodic_comparison (hn : 2 < n) (hm : n < m) (ht : 0 < τ) (ht' : τ ≤ 1 / 50) :
    ∃ θ A β₀ : ℝ, 0 < θ ∧ 0 < A ∧ 1 + Gen.spacing m n ≤ β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ N : ℕ, 1 ≤ N → ∀ b₁ b₂ : Site, (Low.dt b₁ b₂).natAbs = N →
    ∀ u : ℝ, 1 ≤ u → u ≤ max 1 (wPer m n b₁ b₂) →
      TwoTemps β θ A (bn n u) (N * Gen.e m n) (perDom m n b₁ b₂) (N := N)
        (perE m n b₁ b₂) (torusHex m n τ b₁ b₂) := by
  let a := Gen.spacing m n
  have ha : 0 < a := Gen.spacing_pos hn hm
  obtain ⟨K, hK, hk'⟩ := torus_static hn hm ht ht'
  obtain ⟨A, β₁, hA, hb, hu⟩ := periodic_upper hn hm
  obtain ⟨B, β₂, hB, -, hl⟩ := torus_lower_even hn hm ha
  let D := 2 * (1 + a)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨1 / (4 * K), A + B + D, max (1 + a) (max β₁ β₂), by positivity, by positivity,
    le_max_left _ _, fun β hβ N hN b₁ b₂ hd u h1 h2 => ?_⟩
  obtain ⟨hb1, hb2⟩ := max_le_iff.mp ((le_max_right _ _).trans hβ)
  have hb0 := zero_lt_one.trans_le (hb.trans hb1)
  have hE := bn_pos n h1
  have hd' : Low.dt b₁ b₂ ≠ 0 := by omega
  have h3 := period_size ha hN hd h1 h2
  have h4 := hu β hb1 N hN b₁ b₂ hd
  let Γ := periods b₁ b₂
  have hi : Γ.index = N := (periods_index hd').trans hd
  have hΓ : Γ.index ≠ 0 := by omega
  clear hd
  subst N
  have hΛ := per_cell ha hd'
  obtain ⟨S, hS⟩ := Low.exists_reps_any Γ hΓ
  have he := Low.torus_ens hn hm ha hΓ hS hΛ (Γ.index * Gen.e m n)
  have hU : (perE m n b₁ b₂ (N := Γ.index)) = torusEnergy m n a Γ := funext (perE_torus hn hm hd')
  rw [← hU] at he
  refine ⟨he, hb0, by positivity, by positivity, hE.le,
    measurable_hexCount τ (fun x => Gen.resc a (lift m n b₁ b₂ x))
      (fun i => by unfold Gen.resc lift; fun_prop) (fun i => (i, 0)),
    fun x => ⟨hexCount_nonneg _ _ _, hexCount_le _ _ _⟩, ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae Low.ae_injective, ae_restrict_mem he.measBox] with x hx hxΛ
    exact pay hK (hk' hN b₁ b₂ hd' x hx hxΛ)
  · have h5 := hl β hb2 Γ hΓ _ hΛ
    rw [← hU, show Gen.latEnergy m n a = Gen.e m n from rfl] at h5
    linarith only [h5, show 0 ≤ (A + D) * Γ.index + (A + B + D) * β * Γ.index * bn n u by positivity]
  · have h5 : 2 * Real.log β ≤ D * β * Γ.index * bn n u := by
      unfold D a
      linarith only [Real.log_le_sub_one_of_pos hb0, mul_le_mul_of_nonneg_left h3 hb0.le]
    linarith only [h4, h5,
      show 0 ≤ (B + D) * Γ.index + (A + B) * β * Γ.index * bn n u by positivity]

end LJ.Exp.Finite
