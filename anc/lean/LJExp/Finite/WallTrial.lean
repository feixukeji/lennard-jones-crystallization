import LJExp.Finite.EvenTrial
import LJExp.Finite.PlaneVolume

/-!
# Hard walls: the leading logarithms cancel

The unperturbed crystal is compressed by `c / √N` and contains exactly `N`
sites. Its energy error includes the full, exponent-dependent boundary sum.
The fluctuations add a bounded error per site to the log partition function.
-/

open MeasureTheory Set Filter
open scoped Real ENNReal

namespace LJ.Exp.Finite

open Low (Site HF LZ)
open Local (HardBox)

variable {m n k ρ β R ε : ℝ} {N : ℕ} {Λ : Set Plane}

lemma hard_reference_energy (hn : 2 < n) (hm : n < m) (hk : 0 < k) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ N : ℕ in atTop, ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 →
    ∀ Λ : Set Plane, HardBox ρ k N Λ → ∃ (S : Finset Site) (b : ℝ) (τ : Plane),
      S.card = N ∧ Gen.spacing m n / 2 ≤ b ∧
      (∀ i ∈ S, Metric.closedBall (τ + triPoint b i) (Gen.spacing m n / 4) ⊆ Λ) ∧
      HF m n (fun i : S => τ + triPoint b i.1) - N * Gen.e m n ≤ N * (L * bn n √N) := by
  let a := Gen.spacing m n
  have ha : 0 < a := Gen.spacing_pos hn hm
  obtain ⟨c, L, hc, hL, hsites⟩ := hard_sites ha hk
  obtain ⟨C, hC, hbnd⟩ := exterior hn ha
  obtain ⟨A, hA, hcr⟩ := Low.HF_crystal_le hn hm ha
  obtain ⟨K, hK, hpert⟩ := free_perturb hn hm ha
  refine ⟨A * C * (1 + 2 * L) + K * c + 1, by positivity, ?_⟩
  filter_upwards [hsites, eventually_ge_atTop 1] with N h hN ρ hρ hρ' Λ hΛ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hd : √3 / 2 * a ^ 2 ≤ 1 / ρ := by
    unfold rT ell at hρ'
    rw [Real.one_rpow, mul_one] at hρ'
    simpa [a] using one_div_le_one_div_of_le hρ hρ'
  obtain ⟨τ, S, hSN, -, hball, h₁, h₂⟩ := h.2 ρ hρ hd Λ hΛ
  let t := c / √N
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 / 2 := h.1
  refine ⟨S, a * (1 - t), τ, hSN, by change a / 2 ≤ _; nlinarith, hball, ?_⟩
  have h3 := hbnd a le_rfl S _ (by positivity) h₁ h₂ _ hs
  have h4 := hcr S τ a (by linarith)
  have h5 := hpert S τ t 0 ht ht' le_rfl (by positivity) 0 (by simp)
  simp only [Pi.zero_apply, add_zero, mul_zero, zero_div, hSN] at h5
  rw [hSN, show (N : ℝ) + 2 * √N * (L * √N) = N * (1 + 2 * L) by
    linear_combination (2 * L) * Real.mul_self_sqrt hN'.le] at h3
  rw [hSN, show Gen.latEnergy m n a = Gen.e m n from rfl] at h4
  have h6 : t ≤ c * bn n √N := by
    rw [show t = c * (1 / √N) by unfold t; ring]
    exact mul_le_mul_of_nonneg_left (inv_le_bn n hs) hc.le
  linarith only [h4, h5, mul_le_mul_of_nonneg_left h3 hA,
    mul_le_mul_of_nonneg_left h6 (show 0 ≤ K * N by positivity),
    mul_nonneg hN'.le (bn_pos n hs).le]

lemma hard_lower_even (hn : 2 < n) (hm : n < m) (hk : 0 < k) :
    ∃ D L β₀ : ℝ, 0 ≤ D ∧ 0 < L ∧ 1 ≤ β₀ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ β : ℝ, β₀ ≤ β → ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 →
    ∀ Λ : Set Plane, HardBox ρ k N Λ →
      N * (-(Real.log β) - D) - β * (N * (L * bn n √N)) ≤
        LZ Λ (N := N) (Gen.energy m n) (N * Gen.e m n) β := by
  let a := Gen.spacing m n
  have ha : 0 < a := Gen.spacing_pos hn hm
  obtain ⟨L, hL, href⟩ := hard_reference_energy hn hm hk
  obtain ⟨D, hD, h⟩ := even_free hn hm (half_pos ha)
  obtain ⟨β₀, hβ₀, ht⟩ := disc_threshold ha
  refine ⟨D / 2, L, β₀, by positivity, hL, hβ₀, ?_⟩
  filter_upwards [href, eventually_ge_atTop 1] with N h1 hN β hβ ρ hρ hρ' Λ hΛ
  obtain ⟨S, b, τ, hSN, hb, hball, he⟩ := h1 ρ hρ hρ' Λ hΛ
  obtain ⟨hβ', hw⟩ := ht β hβ
  have hb' : 0 < b := (half_pos ha).trans_le hb
  let y := fun i : S => τ + triPoint b i.1
  have hc : Fintype.card S = N := (Fintype.card_coe _).trans hSN
  have h2 := even_discs (Λ := Λ) (D := D) hβ' hc (HF m n) y
    (Low.measurable_HF m n) (fun σ x => Low.HF_comp _ _ σ x)
    (fun i u hu => hball i.1 i.2 (mem_closedBall_iff_norm.mpr (by
      change ‖y i + u - y i‖ ≤ a / 4; rw [add_sub_cancel_left]; linarith)))
    (fun i j hij => by
      rw [show y i - y j = triPoint b (i.1 - j.1) by rw [Low.triPoint_sub']; unfold y; abel]
      exact lt_of_lt_of_le (by linarith : 2 * √(β⁻¹) < b)
        (Low.norm_triPoint_pos hb' (sub_ne_zero.mpr fun e => hij (Subtype.ext e))))
    he (fun v hv => by
      have h3 := h b hb S τ _ (by positivity) (by linarith) v hv
      rwa [hSN] at h3)
  have e := Low.lint_equiv (Fintype.equivOfCardEq (hc.trans (Fintype.card_fin N).symm))
    Λ (fun x : Fin N → Plane => ENNReal.ofReal (Real.exp (-β * (HF m n x - N * Gen.e m n))))
  simp only [Low.HF_comp] at e
  rw [← e] at h2
  simp only [Low.HF_energy hn hm] at h2
  exact (Low.hard_ens hn hm hρ hN hΛ _).le_LZ hβ'.le h2

/-- Uniform in all admissible densities, containers and particle numbers.
The error is `C/β` plus the geometric term, with no logarithm in temperature. -/
theorem hard_linear (hn : 2 < n) (hm : n < m) (hk : 0 < k) (hR : 0 < R) (hε : 0 < ε) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N → ∀ Λ : Set Plane, HardBox ρ k N Λ →
      canonMean β Λ (N := N) (Gen.energy m n)
        (fun x => (Gen.nDefective (Gen.spacing m n) R ε x : ℝ) / N) ≤
        C * (bn n √N + 1 / β) := by
  obtain ⟨A, β₁, hA, hb₁, hup⟩ := hard_upper hn hm hk
  obtain ⟨D, L, β₂, hD, hL, hb₂, hdown⟩ := hard_lower_even hn hm hk
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hdown
  obtain ⟨K, hK, h⟩ := unit_defects hn hm hR hε
  let M := 2 * (A + D + L)
  have hM : 0 < M := by unfold M; positivity
  let C := max (K * M) (√N₀)
  refine ⟨C, max β₁ β₂, by unfold C; positivity, hb₁.trans (le_max_left _ _),
    fun β hβ ρ hρ hρ' N hN Λ hΛ => ?_⟩
  obtain ⟨hb, hb'⟩ := max_le_iff.mp hβ
  have hb0 := zero_lt_one.trans_le (hb₁.trans hb)
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hp := bn_pos n hs
  by_cases hlarge : N₀ ≤ N
  swap
  · refine (canonMean_le_one β Λ _ (fun x => ⟨by positivity, fraction_le_one _⟩)).trans ?_
    have hlt : √(N : ℝ) ≤ C := (Real.sqrt_le_sqrt
      (Nat.cast_le.mpr (le_of_not_ge hlarge))).trans (le_max_right _ _)
    have h1 : 1 / √N ≤ bn n √N + 1 / β := (inv_le_bn n hs).trans
      (le_add_of_nonneg_right (by positivity))
    exact (show (1 : ℝ) = √N * (1 / √N) by field_simp).le.trans
      (mul_le_mul hlt h1 (by positivity) (by linarith))
  have he := Low.hard_ens hn hm hρ hN hΛ (N * Gen.e m n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show K * M ≤ C from le_max_left _ _)
    (show 0 ≤ bn n √N + 1 / β by positivity))
  rw [mul_assoc]
  refine defects_of_excess he hb0 hN hK.le (fun x => by positivity) ?_ ?_
  · filter_upwards [ae_restrict_of_ae Low.ae_injective] with x hx
    rw [div_mul_cancel₀ _ hn0.ne']; exact h N x hx
  have h1 := he.jensen hb0 (γ := β / 2) (by positivity)
  have h2 := hup β hb ρ hρ N hN Λ hΛ
  have h3 := hN₀ N hlarge β hb' ρ hρ hρ' Λ hΛ
  refine le_of_mul_le_mul_left ?_ hb0
  rw [show β * (N * (M * (bn n √N + 1 / β))) = N * M * (β * bn n √N + 1) by field_simp]
  unfold M
  linarith only [h1, h2, h3, show 0 ≤ N * (A + D) * β * bn n √N by positivity,
    show 0 ≤ L * N by positivity]

end LJ.Exp.Finite
