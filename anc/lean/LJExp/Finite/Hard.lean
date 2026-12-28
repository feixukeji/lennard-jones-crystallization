import LJExp.Finite.DiscTrial
import LJExp.Finite.HardSites
import LJExp.Finite.Perturb
import LJExp.Finite.Tests
import LJLocal.GenInf

/-!
# Unconditional hard-wall estimates

There is a geometric term with the three orders of `bn`, plus a thermal term
`(1 + log β) / β`. In the range where the geometric term dominates we get
the bound of Theorem 1.10 at the prescribed scale.
-/

open MeasureTheory Filter Set
open scoped Real ENNReal

namespace LJ.Exp.Finite

open Low (Site Ens LZ HF)
open LowStatement (confs)

variable {m n k R ε ρ β : ℝ} {N : ℕ} {Λ : Set Plane}

private lemma hard_density (hρ : 0 < ρ) (hρ' : ρ ≤ rT m n 1) :
    √3 / 2 * Gen.spacing m n ^ 2 ≤ 1 / ρ := by
  unfold rT ell at hρ'
  rw [Real.one_rpow, mul_one] at hρ'
  rw [one_div]
  simpa using one_div_le_one_div_of_le hρ hρ'

private lemma hard_lz (hn : 2 < n) (hm : n < m) (hρ : 0 < ρ) (hN : 1 ≤ N)
    (hΛ : Local.HardBox ρ k N Λ) (hb : 0 < β)
    {S : Finset Site} (hS : S.card = N) {y : S → Plane} {d : ℝ}
    (hy : ∀ i u, ‖u‖ ≤ β⁻¹ → y i + u ∈ Λ)
    (hs : ∀ i j, i ≠ j → 2 * β⁻¹ < ‖y i - y j‖)
    (he : ∀ v : S → Plane, (∀ i, ‖v i‖ ≤ β⁻¹) →
      HF m n (y + v) - N * Gen.e m n ≤ N * d) :
    -(2 * N * Real.log β) - β * (N * d) ≤
      LZ Λ (N := N) (Gen.energy m n) (N * Gen.e m n) β := by
  have hc : Fintype.card S = N := by rw [Fintype.card_coe, hS]
  have h := discs_lower hb hc (HF m n) y (fun σ x => Low.HF_comp _ _ σ x) hy hs he
  have heq : Fintype.card S = Fintype.card (Fin N) := hc.trans (Fintype.card_fin _).symm
  have h1 := Low.lint_equiv (Fintype.equivOfCardEq heq) Λ (fun x : Fin N → Plane =>
    ENNReal.ofReal (Real.exp (-β * (HF m n x - N * Gen.e m n))))
  simp only [Low.HF_comp] at h1
  rw [← h1] at h
  simp only [Low.HF_energy hn hm] at h
  exact (Low.hard_ens hn hm hρ hN hΛ _).le_LZ hb.le h

/-- Lower bound from the `N` disjoint discs. The size threshold and the
constant are uniform over the admissible `ρ` and `Λ`. -/
theorem hard_trial (hn : 2 < n) (hm : n < m) (hk : 0 < k) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ Λ : Set Plane, Local.HardBox ρ k N Λ →
    ∀ β : ℝ, 0 < β → β⁻¹ ≤ Gen.spacing m n / 8 →
      -(2 * N * Real.log β) - β * (N * (D * (bn n √N + β⁻¹))) ≤
        LZ Λ (N := N) (Gen.energy m n) (N * Gen.e m n) β := by
  let a := Gen.spacing m n
  have ha : 0 < a := Gen.spacing_pos hn hm
  obtain ⟨c, L, hc, hL, hsites⟩ := hard_sites ha hk
  obtain ⟨C, hC, hbnd⟩ := exterior hn ha
  obtain ⟨A, hA, hcr⟩ := Low.HF_crystal_le hn hm ha
  obtain ⟨K, hK, hpert⟩ := free_perturb hn hm ha
  let D := A * C * (1 + 2 * L) + K * c + K * (2 / a) + 1
  refine ⟨D, by unfold D; positivity, ?_⟩
  filter_upwards [hsites, eventually_ge_atTop 1] with N h hN ρ hρ hρ' Λ hΛ β hb hω
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hs0 : 0 < √(N : ℝ) := by positivity
  obtain ⟨τ, S, hSN, -, hball, h₁, h₂⟩ := h.2 ρ hρ (hard_density hρ hρ') Λ hΛ
  let t := c / √N
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 / 2 := h.1
  have hω' : β⁻¹ ≤ a / 8 := hω
  let b := a * (1 - t)
  have hab : a / 2 ≤ b := by unfold b; nlinarith
  have hb0 : 0 < b := by linarith
  let y := fun i : S => τ + triPoint b i.1
  refine hard_lz hn hm hρ hN hΛ hb hSN (y := y) ?_ ?_ ?_
  · intro i u hu
    exact hball i.1 i.2 (mem_closedBall_iff_norm.mpr (by
      change ‖y i + u - y i‖ ≤ a / 4
      rw [add_sub_cancel_left]; linarith))
  · intro i j hij
    rw [show y i - y j = triPoint b (i.1 - j.1) by
      rw [Low.triPoint_sub']; unfold y; abel]
    exact lt_of_lt_of_le (by linarith : 2 * β⁻¹ < b)
      (Low.norm_triPoint_pos hb0 (sub_ne_zero.mpr fun e => hij (Subtype.ext e)))
  intro v hv
  have h3 := hbnd a le_rfl S _ (by positivity) h₁ h₂ _ hs1
  have h4 := hcr S τ a (by linarith)
  have h5 := hpert S τ t β⁻¹ ht ht' (by positivity) hω' v hv
  change HF m n (y + v) ≤ _ at h5
  rw [hSN, show (N : ℝ) + 2 * √N * (L * √N) = N * (1 + 2 * L) by
    linear_combination (2 * L) * Real.mul_self_sqrt hN'.le] at h3
  rw [hSN, show Gen.latEnergy m n a = Gen.e m n from rfl] at h4
  rw [hSN, show 2 * β⁻¹ / a = 2 / a * β⁻¹ by ring] at h5
  have h6 : t ≤ c * bn n √N := by
    rw [show t = c * (1 / √N) by unfold t; ring]
    exact mul_le_mul_of_nonneg_left (inv_le_bn n hs1) hc.le
  have h7 := mul_le_mul_of_nonneg_left h3 hA
  have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ K * N by positivity)
  have hp := bn_pos n hs1
  have h9 : 0 ≤ (A * C * (1 + 2 * L) + K * c + 1) * N * β⁻¹ := by positivity
  have h10 : 0 ≤ (K * (2 / a) + 1) * N * bn n √N := by positivity
  unfold D
  linarith only [h4, h5, h7, h8, h9, h10]

noncomputable def thermal (β : ℝ) : ℝ := (1 + Real.log β) / β

lemma thermal_pos (hb : 1 ≤ β) : 0 < thermal β :=
  div_pos (by linarith [Real.log_nonneg hb]) (by linarith)

lemma inv_le_thermal (hb : 1 ≤ β) : β⁻¹ ≤ thermal β := by
  rw [← one_div]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.log_nonneg hb)) (by linarith)

lemma thermal_bound {A : ℝ} (hA : 0 ≤ A) (hb : 1 ≤ β) :
    (A + 1 + 2 * Real.log β) / β ≤ (A + 2) * thermal β := by
  rw [thermal, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith [Real.log_nonneg hb]) (by linarith)

lemma unit_defects (hn : 2 < n) (hm : n < m) (hR : 0 < R) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x →
      (Gen.nDefective (Gen.spacing m n) R ε x : ℝ) ≤ K * Gen.excess m n x := by
  obtain ⟨K, hK, h⟩ := Gen.localOrder m n hn hm
  have ha := Gen.spacing_pos hn hm
  let ε' := min ε (Gen.spacing m n / 4)
  have hε' : 0 < ε' := by unfold ε'; positivity
  refine ⟨K * max R (Gen.spacing m n) ^ 6 * (ε' ^ 2)⁻¹, by positivity, fun N x hx => ?_⟩
  refine le_trans ?_ (h R ε' hR hε' (min_le_right _ _) N x hx)
  let f : {i // ¬ Gen.Regular (Gen.spacing m n) R ε x i} →
      {i // ¬ Gen.Regular (Gen.spacing m n) R ε' x i} :=
    fun i => ⟨i.1, fun h' => i.2 (Gen.Regular.mono (min_le_left _ _) h')⟩
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective f (fun _ _ e =>
    Subtype.ext (congrArg (fun i : {i // ¬ Gen.Regular (Gen.spacing m n) R ε' x i} => i.1) e)))

/-- All particle numbers and all temperatures above a fixed inverse-temperature
threshold, with a separate thermal error. -/
theorem hard_uniform (hn : 2 < n) (hm : n < m) (hk : 0 < k) (hR : 0 < R) (hε : 0 < ε) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N → ∀ Λ : Set Plane, Local.HardBox ρ k N Λ →
      canonMean β Λ (N := N) (Gen.energy m n)
        (fun x => (Gen.nDefective (Gen.spacing m n) R ε x : ℝ) / N) ≤
        C * (bn n √N + thermal β) := by
  have ha := Gen.spacing_pos hn hm
  obtain ⟨D, hD, hd⟩ := hard_trial hn hm hk
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hd
  obtain ⟨K, hK, h⟩ := unit_defects hn hm hR hε
  let C := max (K * (D + (k ^ 2 + 2))) (√N₀)
  refine ⟨C, max 1 (8 / Gen.spacing m n), by unfold C; positivity, le_max_left _ _,
    fun β hβ ρ hρ hρ' N hN Λ hΛ => ?_⟩
  have hb := (le_max_left _ _).trans hβ
  have hb0 : 0 < β := by linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hp := bn_pos n hs
  have ht := thermal_pos hb
  by_cases hlarge : N₀ ≤ N
  swap
  · refine (canonMean_le_one β Λ _ (fun x => ⟨by positivity, fraction_le_one _⟩)).trans ?_
    have hlt : √(N : ℝ) ≤ C := (Real.sqrt_le_sqrt
      (Nat.cast_le.mpr (le_of_not_ge hlarge))).trans (le_max_right _ _)
    have h1 := (inv_le_bn n hs).trans (le_add_of_nonneg_right ht.le)
    exact (show (1 : ℝ) = √N * (1 / √N) by field_simp).le.trans
      (mul_le_mul hlt h1 (by positivity) (by linarith))
  have hω : β⁻¹ ≤ Gen.spacing m n / 8 := by
    rw [inv_le_iff_one_le_mul₀ hb0]
    linarith [(div_le_iff₀ ha).mp ((le_max_right _ _).trans hβ)]
  have he := Low.hard_ens hn hm hρ hN hΛ (N * Gen.e m n)
  have h1 := excess_mean he (sq_pos_of_pos hk) (hard_area hk hρ hN hΛ)
    hb0 (hN₀ N hlarge ρ hρ hρ' Λ hΛ β hb0 hω)
  refine (defects_of_excess he hb0 hN hK.le (fun x => by positivity) ?_ h1).trans ?_
  · filter_upwards [ae_restrict_of_ae Low.ae_injective] with x hx
    rw [div_mul_cancel₀ _ hN'.ne']
    exact h N x hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hp.le ht.le))
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (inv_le_thermal hb)) hD.le)
    (thermal_bound (sq_nonneg k) hb)) hK.le).trans ?_
  linarith [show 0 ≤ K * (k ^ 2 + 2) * bn n √N by positivity]

/-- The exact right-hand side of `FiniteHard` throughout the regime in which
the finite-size error absorbs the thermal error. -/
theorem hard_geometric (hn : 2 < n) (hm : n < m) (hk : 0 < k) (hR : 0 < R) (hε : 0 < ε) :
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N → ∀ Λ : Set Plane, Local.HardBox ρ k N Λ →
    ∀ α : ℝ, 0 < α → thermal β ≤ bn n (min (cap α β) √N) →
      canonMean β Λ (N := N) (Gen.energy m n)
        (fun x => (Gen.nDefective (Gen.spacing m n) R ε x : ℝ) / N) ≤
        C * bn n (min (⌊Real.exp (α * β)⌋₊ : ℝ) √N) := by
  obtain ⟨C, β₀, hC, hb, h⟩ := hard_uniform hn hm hk hR hε
  refine ⟨2 * C, β₀, by positivity, by linarith, fun β hβ ρ hρ hρ' N hN Λ hΛ α hα ht => ?_⟩
  have hs := le_min (one_le_cap hα (by linarith : 0 < β))
    (Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ N by exact_mod_cast hN))
  refine (h β hβ ρ hρ hρ' N hN Λ hΛ).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (bn_antitone hn hs (min_le_right _ _)) ht)
    hC.le).trans (le_of_eq (by unfold cap; ring))

end LJ.Exp.Finite
