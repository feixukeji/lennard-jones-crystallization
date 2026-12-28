import LJExp.Finite.WallTrial

/-!
# A partition function trial also for small hard-wall systems

Eroding by a sufficiently small constant leaves enough area for a fixed
denser lattice, even for `N = 1`. We use this bound only up to the
threshold for the nearly optimal spacing trial.
-/

open MeasureTheory Set Filter
open scoped Real ENNReal

namespace LJ.Exp.Finite

open Local
open Low (Site HF LZ)

variable {m n a k ρ : ℝ} {N : ℕ} {Λ : Set Plane}

lemma dense_sites (ha : 0 < a) (hk : 0 < k) :
    ∃ b : ℝ, 0 < b ∧ ∀ ρ : ℝ, 0 < ρ → √3 / 2 * a ^ 2 ≤ 1 / ρ →
    ∀ N : ℕ, 1 ≤ N → ∀ Λ : Set Plane, HardBox ρ k N Λ →
    ∃ (τ : Plane) (S : Finset Site), S.card = N ∧
    ∀ i ∈ S, Metric.closedBall (τ + triPoint b i) (b / 4) ⊆ Λ := by
  let ω := √3 / 2 * a ^ 2
  have hw : 0 < ω := by unfold ω; positivity
  let b := min (a / 2) (ω / (2 * k))
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b, hb, fun ρ hρ hd N hN Λ hΛ => ?_⟩
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : √(N : ℝ) ≤ N := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hv : volume Λ ≠ 0 := by rw [hΛ.area]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨c, hc⟩ := hard_widths hΛ.compact hΛ.convex hv (by positivity) hΛ.perimeter
  let A := erode (2 * (b / 4)) Λ
  have hAc : IsCompact A := hΛ.compact.of_isClosed_subset (erode_closed hΛ.compact.isClosed _)
    (erode_sub hΛ.convex _)
  have hAt : volume A ≠ ∞ := hAc.measure_lt_top.ne
  have hAv := vol_erode hΛ.compact hΛ.convex hc (fun _ => by positivity) (s := 2 * (b / 4)) (by positivity)
  have h1 : ENNReal.ofReal (N * (√3 / 2 * b ^ 2)) ≤ volume A := by
    rw [hΛ.area, ← ENNReal.ofReal_toReal hAt, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hAv
    refine (ENNReal.ofReal_le_iff_le_toReal hAt).mpr ?_
    have harea : N * ω ≤ N / ρ := by rw [← mul_one_div]; gcongr
    have hb2 : √3 / 2 * b ^ 2 ≤ ω / 2 := by
      have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le
        (show b ≤ a / 2 from min_le_left _ _) 2) (show 0 ≤ √3 / 2 by positivity)
      unfold ω at hw ⊢; linarith
    have hk' : b * (2 * k) ≤ ω := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith only [harea, hAv, mul_le_mul_of_nonneg_left hb2 (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul hk' hs (Real.sqrt_nonneg _) hw.le]
  obtain ⟨τ, hτ⟩ := exists_translate hb hAc hN h1
  have hfin := finite_lattice hb hAc.isBounded τ
  have hcard : N ≤ hfin.toFinset.card := by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hτ
  obtain ⟨S, hS, hSN⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨τ, S, hSN, fun i hi => ?_⟩
  rw [add_comm]
  exact erode_ball hΛ.convex (by positivity) (hfin.mem_toFinset.mp (hS hi))

private lemma dense_trial (hn : 2 < n) (hm : n < m) (hk : 0 < k) :
    ∃ D L β₀ : ℝ, 0 ≤ D ∧ 0 < L ∧ 1 ≤ β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N →
    ∀ Λ : Set Plane, HardBox ρ k N Λ →
      N * (-(Real.log β) - D) - β * (N * L) ≤
        LZ Λ (N := N) (Gen.energy m n) (N * Gen.e m n) β := by
  have ha := Gen.spacing_pos hn hm
  obtain ⟨b, hb, href⟩ := dense_sites ha hk
  obtain ⟨K, hK, hdcy⟩ := Low.exists_dcy_bound hb hn
  obtain ⟨A, hA, hV⟩ := Low.SPair.abs_V_le hn hm hb
  obtain ⟨D, hD, h⟩ := even_free hn hm hb
  obtain ⟨β₀, hβ₀, ht⟩ := disc_threshold hb
  let L := 1 + A * K + |Gen.e m n|
  refine ⟨D / 2, L, β₀, by positivity, by unfold L; positivity, hβ₀,
    fun β hβ ρ hρ hρ' N hN Λ hΛ => ?_⟩
  have hd : √3 / 2 * Gen.spacing m n ^ 2 ≤ 1 / ρ := by
    unfold rT ell at hρ'
    rw [Real.one_rpow, mul_one] at hρ'
    simpa using one_div_le_one_div_of_le hρ hρ'
  obtain ⟨τ, S, hSN, hball⟩ := href ρ hρ hd N hN Λ hΛ
  obtain ⟨hβ', hw⟩ := ht β hβ
  let y := fun i : S => τ + triPoint b i.1
  have hc : Fintype.card S = N := (Fintype.card_coe _).trans hSN
  have hy (i j : S) (hij : i ≠ j) : b ≤ ‖y i - y j‖ := by
    simp only [y, add_sub_add_left_eq_sub, ← Low.triPoint_sub']
    exact Low.norm_triPoint_pos hb (sub_ne_zero.mpr fun e => hij (Subtype.ext e))
  have he : HF m n y - N * Gen.e m n ≤ N * L := by
    have hrow (i : S) : ∑ j : S, Gen.V m n ‖y i - y j‖ ≤ A * K := by
      have h1 := ((Low.summable_dcy hb hn (triPoint b i.1)).sum_le_tsum S
        (fun _ _ => (Low.dcy_pos _ _).le)).trans (hdcy _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hA)
      rw [← Finset.sum_coe_sort S (fun j => Low.dcy n (triPoint b i.1 - triPoint b j)), Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · rw [hij, sub_self, Low.V_zero hn hm]
        exact mul_nonneg hA (Low.dcy_pos _ _).le
      have h2 := (le_abs_self _).trans (hV _ (hy i j hij))
      simpa only [y, add_sub_add_left_eq_sub] using h2
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i
    rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul] at h1
    unfold HF L
    linarith only [h1, mul_le_mul_of_nonneg_left (neg_le_abs (Gen.e m n))
      (Nat.cast_nonneg (α := ℝ) N), show 0 ≤ N * (1 + A * K / 2) by positivity]
  have h2 := even_discs (Λ := Λ) (D := D) hβ' hc (HF m n) y
    (Low.measurable_HF m n) (fun σ x => Low.HF_comp _ _ σ x)
    (fun i u hu => hball i.1 i.2 (mem_closedBall_iff_norm.mpr (by
      change ‖y i + u - y i‖ ≤ b / 4; rw [add_sub_cancel_left]; linarith)))
    (fun i j hij => by linarith [hy i j hij]) he (fun v hv => by
      have h3 := h b le_rfl S τ _ (by positivity) (by linarith) v hv
      rwa [hSN] at h3)
  have e := Low.lint_equiv (Fintype.equivOfCardEq (hc.trans (Fintype.card_fin N).symm))
    Λ (fun x : Fin N → Plane => ENNReal.ofReal (Real.exp (-β * (HF m n x - N * Gen.e m n))))
  simp only [Low.HF_comp] at e
  rw [← e] at h2
  simp only [Low.HF_energy hn hm] at h2
  exact (Low.hard_ens hn hm hρ hN hΛ _).le_LZ hβ'.le h2

theorem hard_lower_all (hn : 2 < n) (hm : n < m) (hk : 0 < k) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N →
    ∀ Λ : Set Plane, HardBox ρ k N Λ →
      -(N * Real.log β) - C * (N + β * N * bn n √N) ≤
        LZ Λ (N := N) (Gen.energy m n) (N * Gen.e m n) β := by
  obtain ⟨D, L, β₁, hD, hL, hb₁, h1⟩ := hard_lower_even hn hm hk
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h1
  obtain ⟨A, B, β₂, hA, hB, -, h2⟩ := dense_trial hn hm hk
  let C := D + L + A + B * √N₀
  refine ⟨C, max β₁ β₂, by unfold C; positivity, hb₁.trans (le_max_left _ _),
    fun β hβ ρ hρ hd N hN Λ hΛ => ?_⟩
  obtain ⟨hb, hb'⟩ := max_le_iff.mp hβ
  have hb0 := zero_lt_one.trans_le (hb₁.trans hb)
  have hs := Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  have he := bn_pos n hs
  have hp := show 0 ≤ B * √N₀ by positivity
  by_cases hN' : N₀ ≤ N
  · refine le_trans ?_ (hN₀ N hN' β hb ρ hρ hd Λ hΛ)
    linarith only [mul_le_mul_of_nonneg_right (show D ≤ C by unfold C; linarith)
      (Nat.cast_nonneg (α := ℝ) N), mul_le_mul_of_nonneg_right (show L ≤ C by unfold C; linarith)
      (show 0 ≤ β * N * bn n √N by positivity)]
  refine le_trans ?_ (h2 β hb' ρ hρ hd N hN Λ hΛ)
  have hc : B ≤ C * bn n √N := by
    have hle := Real.sqrt_le_sqrt (Nat.cast_le.mpr (le_of_not_ge hN'))
    have hc' : B * √N ≤ C := by unfold C; linarith [mul_le_mul_of_nonneg_left hle hB.le]
    have hs' := zero_lt_one.trans_le hs
    exact (show B = B * √N * (1 / √N) by field_simp).le.trans
      (mul_le_mul hc' (inv_le_bn n hs) (by positivity) (by unfold C; positivity))
  linarith only [mul_le_mul_of_nonneg_right (show A ≤ C by unfold C; linarith)
    (Nat.cast_nonneg (α := ℝ) N), mul_le_mul_of_nonneg_left hc (show 0 ≤ β * N by positivity)]

end LJ.Exp.Finite
