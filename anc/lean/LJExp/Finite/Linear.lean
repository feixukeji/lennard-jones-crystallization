import LJExp.Finite.WallTrial
import LJExp.Finite.TorusVolume
import LJExp.Finite.SmallCount

/-!
# The finite-size bounds with thermal error `C/β`

`hard_linear` is proved in `WallTrial`. For frozen and periodic boundaries
we also obtain an exponential bound when `N ≤ α β`. In the hard-wall
estimate the surface term is essential even in the limit of zero temperature.
-/

open MeasureTheory Set Filter

namespace LJ.Exp.Finite

open Low (Site HB sites LZ)
open LowStatement (torusEnergy)
open Local (withFrozen FrozenBox)

variable {m n tp R ε : ℝ}

private lemma subtype_card_le (N : ℕ) (P : Fin N → Prop) : Nat.card {i // P i} ≤ N := by
  exact Nat.cast_le (α := ℝ) |>.mp (card_le P)

/-- Uniform in `t`, container, shape of the set of sites, and particle number. -/
theorem frozen_linear (hn : 2 < n) (hm : n < m) (htp : 1 < tp) (hR : 0 < R) (hε : 0 < ε) :
    ∃ C α r β₀ : ℝ, 0 < C ∧ 0 < α ∧ 0 < r ∧ 1 ≤ β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ t ∈ Icc 1 tp, ∀ S : Finset Site, S.Nonempty →
    ∀ Λ : Set Plane, MeasurableSet Λ → FrozenBox (ell m n t) S Λ →
      let M := canonMean β Λ (N := S.card) (frozenE m n (ell m n t) S)
        (frozenDef m n (ell m n t) R ε S)
      M ≤ C / β ∧ ((S.card : ℝ) ≤ α * β → M ≤ Real.exp (-r * β)) := by
  let a := ell m n tp
  have ha : 0 < a := ell_pos hn hm (by linarith)
  obtain ⟨K, hK, h⟩ := static_frozen hn hm hR hε
  obtain ⟨A, β₁, hA, hb₁, hu⟩ := frozen_upper hn hm
  obtain ⟨D, β₂, hD, hb₂, hl⟩ := frozen_lower_even hn hm ha
  obtain ⟨C, α, r, β₃, hC, hα, hr, hb₃, hrate⟩ := count_rates (show 0 < A + D by positivity) hK
  refine ⟨C, α, r, max β₁ (max β₂ β₃), hC, hα, hr, hb₁.trans (le_max_left _ _),
    fun β hβ t ht S hS Λ hmΛ hΛ => ?_⟩
  obtain ⟨hb, hb'⟩ := max_le_iff.mp hβ
  obtain ⟨hb2, hb3⟩ := max_le_iff.mp hb'
  let ℓ := ell m n t
  have hℓ : a ≤ ℓ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (neg_nonpos.mpr (by positivity)))
    (Gen.spacing_pos hn hm).le
  have h0 := ha.trans_le hℓ
  have hle := ell_le hn hm ht.1
  have he := (frozen_ensemble hn hm h0 hle hS hmΛ hΛ).1
  let d := fun x : Fin S.card → Plane => Nat.card
    {i : Fin S.card // ¬ Gen.Regular (Gen.spacing m n) R ε
      (fun j => (Gen.spacing m n / ℓ) • withFrozen ℓ S x j) (Sum.inl i)}
  have hN := Finset.card_pos.mpr hS
  have hN' : (0 : ℝ) < S.card := by exact_mod_cast hN
  have e : frozenE m n ℓ S (N := S.card) = HB m n ℓ S := by
    funext x; rw [frozenE, ← Low.HF_energy hn hm]; rfl
  dsimp only
  rw [e]
  refine hrate β hb3 hN he ?_ d (fun x => subtype_card_le _ _) ?_
  · have h1 := hu β hb ℓ h0 hle S hS Λ hmΛ hΛ
    have h2 := hl β hb2 ℓ hℓ hle S hS Λ hmΛ hΛ
    linarith only [h1, h2, Real.log_nonneg (hb₁.trans hb)]
  · filter_upwards [frozen_ae h0 hmΛ hΛ] with x hx
    have h1 := h ℓ h0 hle S x hx
    rw [frozenDef, div_mul_cancel₀ _ hN'.ne'] at h1
    exact h1

/-- Uniform over all period bases at index `N`, with no condition on the
shortest period. All self-images are included in `perE`. -/
theorem periodic_linear (hn : 2 < n) (hm : n < m) (hR : 0 < R) (hε : 0 < ε) :
    ∃ C α r β₀ : ℝ, 0 < C ∧ 0 < α ∧ 0 < r ∧ 1 ≤ β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ N : ℕ, 1 ≤ N → ∀ b₁ b₂ : Site,
    (b₁.1 * b₂.2 - b₁.2 * b₂.1).natAbs = N →
      let M := canonMean β (perDom m n b₁ b₂) (N := N) (perE m n b₁ b₂)
        (fun x => (Nat.card {i : Fin N // ¬ Gen.Regular (Gen.spacing m n) R ε
          (lift m n b₁ b₂ x) (i, 0)} : ℝ) / N)
      M ≤ C / β ∧ ((N : ℝ) ≤ α * β → M ≤ Real.exp (-r * β)) := by
  let a := Gen.spacing m n
  have ha : 0 < a := Gen.spacing_pos hn hm
  obtain ⟨τ, K, ht, ht', hK, h⟩ := propagate_periodic ha hR hε
  obtain ⟨K', hK', h'⟩ := torus_static hn hm ht ht'
  obtain ⟨A, β₁, hA, hb₁, hu⟩ := periodic_upper hn hm
  obtain ⟨D, β₂, hD, hb₂, hl⟩ := torus_lower_even hn hm ha
  obtain ⟨C, α, r, β₃, hC, hα, hr, hb₃, hrate⟩ :=
    count_rates (show 0 < A + D by positivity) (mul_pos hK hK')
  refine ⟨C, α, r, max β₁ (max β₂ β₃), hC, hα, hr, hb₁.trans (le_max_left _ _),
    fun β hβ N hN b₁ b₂ hdet => ?_⟩
  obtain ⟨hb, hb'⟩ := max_le_iff.mp hβ
  obtain ⟨hb2, hb3⟩ := max_le_iff.mp hb'
  have hd : Low.dt b₁ b₂ ≠ 0 := by unfold Low.dt; omega
  have h1 := hu β hb N hN b₁ b₂ hdet
  let Γ := periods b₁ b₂
  have hi : Γ.index = N := (periods_index hd).trans hdet
  have hΓ : Γ.index ≠ 0 := by omega
  clear hdet
  subst N
  have hΛ := per_cell ha hd
  obtain ⟨S, hS⟩ := Low.exists_reps_any Γ hΓ
  have he := Low.torus_ens hn hm ha hΓ hS hΛ (Γ.index * Gen.e m n)
  have hU : (perE m n b₁ b₂ (N := Γ.index)) = torusEnergy m n a Γ := funext (perE_torus hn hm hd)
  let d := fun x : Fin Γ.index → Plane => Nat.card
    {i : Fin Γ.index // ¬ Gen.Regular a R ε (lift m n b₁ b₂ x) (i, 0)}
  dsimp only
  rw [hU] at h1 ⊢
  refine hrate β hb3 hN he ?_ d (fun x => subtype_card_le _ _) ?_
  · have h2 := hl β hb2 Γ hΓ _ hΛ
    rw [show Gen.latEnergy m n a = Gen.e m n from rfl] at h2
    linarith only [h1, h2]
  · filter_upwards [ae_restrict_of_ae Low.ae_injective, ae_restrict_mem he.measBox] with x hx hxΛ
    have h2 := h' hN b₁ b₂ hd x hx hxΛ
    rw [hU] at h2
    rw [mul_assoc]
    exact (h b₁ b₂ x).trans (mul_le_mul_of_nonneg_left h2 hK.le)

end LJ.Exp.Finite
