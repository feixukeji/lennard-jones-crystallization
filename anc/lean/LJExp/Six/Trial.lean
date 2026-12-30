import LJExp.Finite.DiscTrial
import LJExp.Finite.HardSites
import LJExp.Finite.Perturb
import LJExp.Six.Probability

/-! # A uniform rough pressure lower bound

Adapt the disjoint-disc construction of `LJ.Exp.Finite.hard_trial` in
`LJExp/Finite/Hard.lean` to every compressed spacing using
`LJExp.Finite.DiscTrial`. Only the displacement term needs a uniform constant:
the boundary and finite-size compression go to zero for each fixed spacing
as the side of the trial square tends to infinity.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal Real
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Low LJ.LowStatement

variable {m n l ℓ β ρ : ℝ}

/- The summation argument is adapted from `LJExp.Finite.Perturb.free_perturb`,
using the common envelope at the lower endpoint `l`. -/
lemma perturb (hn : 2 < n) (hm : n < m) (hl : 0 < l) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ℓ : ℝ, l ≤ ℓ → ∀ (S : Finset Site) (τ : Plane) (t ω : ℝ),
    0 ≤ t → t ≤ 1 / 2 → 0 ≤ ω → ω ≤ l / 8 →
    ∀ v : S → Plane, (∀ i, ‖v i‖ ≤ ω) →
      HF m n (fun i : S => τ + triPoint (ℓ * (1 - t)) i.1 + v i) ≤
      HF m n (fun i : S => τ + triPoint ℓ i.1) + K * S.card * (t + 2 * ω / ℓ) := by
  obtain ⟨g, hg, hg0, h⟩ := Finite.bond_kernel hn hm hl
  refine ⟨1 / 2 * ∑' d, g d, mul_nonneg (by norm_num) (tsum_nonneg hg0),
    fun ℓ hℓ S τ t ω ht ht' hw hw' v hv => ?_⟩
  have hℓ' := hl.trans_le hℓ
  let δ := t + 2 * ω / ℓ
  have hδ : δ ≤ 3 / 4 := by
    have : 2 * ω / ℓ ≤ 1 / 4 := (div_le_iff₀ hℓ').mpr (by linarith)
    unfold δ; linarith
  have hδ0 : 0 ≤ δ := by unfold δ; positivity
  let x := fun i : S => τ + triPoint ℓ i.1
  let y := fun i : S => τ + triPoint (ℓ * (1 - t)) i.1 + v i
  have row (i : S) : ∑ j : S, Gen.V m n ‖y i - y j‖ ≤
      (∑ j : S, Gen.V m n ‖x i - x j‖) + δ * ∑' d, g d := by
    have pair (j : S) : Gen.V m n ‖y i - y j‖ ≤
        Gen.V m n ‖x i - x j‖ + δ * g (i.1 - j.1) := by
      by_cases hij : i = j
      · rw [hij, sub_self, sub_self]
        exact le_add_of_nonneg_right (mul_nonneg hδ0 (hg0 _))
      have hd : i.1 - j.1 ≠ 0 := sub_ne_zero.mpr fun e => hij (Subtype.ext e)
      have hz : ‖v i - v j‖ ≤ 2 * ω := (norm_sub_le _ _).trans (by linarith [hv i, hv j])
      rw [show y i - y j = triPoint (ℓ * (1 - t)) (i.1 - j.1) + (v i - v j) by
        rw [Low.triPoint_sub']; unfold y; abel,
        show x i - x j = triPoint ℓ (i.1 - j.1) by rw [Low.triPoint_sub']; unfold x; abel]
      exact h ℓ hℓ _ hd _ δ (Finite.perturbed_dist hℓ' ht hw hd hz) hδ
    refine (Finset.sum_le_sum (fun j _ => pair j)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hδ0)
    rw [← Low.tsum_site_sub g i.1, Finset.sum_coe_sort S fun j => g (i.1 - j)]
    exact ((Equiv.subLeft i.1).summable_iff.mpr hg).sum_le_tsum S fun j _ => hg0 _
  have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at h1
  change HF m n y ≤ HF m n x + _ * δ
  unfold HF; linarith

lemma bn_limit (hn : 2 < n) : Tendsto (bn n) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero (𝕜 := ℝ)
  unfold bn
  split_ifs with h1 h2
  · rw [show 2 - n = -(n - 2) by ring]
    exact tendsto_rpow_neg_atTop (by linarith)
  · have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
    simpa only [add_div, one_div, Real.rpow_one, add_zero] using h.add hl
  · simpa only [one_div] using h

lemma trial (hn : 2 < n) (hm : n < m) (hl : 0 < l) :
    ∃ K : ℝ, 0 < K ∧ ∀ ℓ : ℝ, l ≤ ℓ →
      ∀ ρ : ℝ, 0 < ρ → √3 / 2 * ℓ ^ 2 ≤ 1 / ρ →
      ∀ β : ℝ, 0 < β → β⁻¹ ≤ l / 8 → ∀ᶠ N : ℕ in atTop,
        -(2 * N * Real.log β) - β * (N * (K / β)) ≤
          LZ (squareBox √(N / ρ)) (N := N) (Gen.energy m n) (N * Gen.latEnergy m n ℓ) β := by
  obtain ⟨K, hK, hp⟩ := perturb hn hm hl
  refine ⟨1 + K * (2/l), by positivity, fun ℓ hℓ ρ hρ hρ' β hb hw => ?_⟩
  have hℓ' := hl.trans_le hℓ
  obtain ⟨c, L, hc, hL, hsites⟩ := Finite.hard_sites hℓ' (show 0 < 4 / √ρ by positivity)
  obtain ⟨C, hC, hbnd⟩ := Finite.exterior hn hl
  obtain ⟨A, hA, hcr⟩ := Low.HF_crystal_le hn hm hl
  let M := A * C * (1 + 2 * L) + K * c
  have hs : Tendsto (fun i : ℕ => √(i:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hh := ((bn_limit hn).comp hs).const_mul M
  rw [mul_zero] at hh
  filter_upwards [hsites, eventually_ge_atTop 1, hh.eventually (gt_mem_nhds (inv_pos.mpr hb))]
    with N h hN hmN
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hs1 : 1 ≤ √(N:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  let Λ := squareBox √(N / ρ)
  have hΛ := hardBox_square hρ hN
  obtain ⟨τ, S, hSN, -, hball, h₁, h₂⟩ := h.2 ρ hρ hρ' Λ hΛ
  let t := c / √N
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 / 2 := h.1
  let b := ℓ * (1 - t)
  have hab : ℓ / 2 ≤ b := by unfold b; nlinarith
  have hb0 : 0 < b := by linarith
  let y := fun i : S => τ + triPoint b i.1
  have hy (i : S) (u : Plane) (hu : ‖u‖ ≤ β⁻¹) : y i + u ∈ Λ := by
    exact hball i.1 i.2 (mem_closedBall_iff_norm.mpr (by
      change ‖y i + u - y i‖ ≤ ℓ / 4
      rw [add_sub_cancel_left]; linarith))
  have hsep (i j : S) (hij : i ≠ j) : 2 * β⁻¹ < ‖y i-y j‖ := by
    rw [show y i - y j = triPoint b (i.1 - j.1) by rw [Low.triPoint_sub']; unfold y; abel]
    exact lt_of_lt_of_le (by linarith : 2 * β⁻¹ < b)
      (Low.norm_triPoint_pos hb0 (sub_ne_zero.mpr fun e => hij (Subtype.ext e)))
  have hE (v : S → Plane) (hv : ∀ i, ‖v i‖ ≤ β⁻¹) :
      HF m n (y + v) - N * Gen.latEnergy m n ℓ ≤ N * ((1 + K * (2/l))/β) := by
    have h3 := hbnd l le_rfl S _ (by positivity) h₁ h₂ _ hs1
    have h4 := hcr S τ ℓ (by linarith)
    have h5 := hp ℓ hℓ S τ t β⁻¹ ht ht' (by positivity) hw v hv
    change HF m n (y + v) ≤ _ at h5
    rw [hSN, show (N : ℝ) + 2 * √N * (L * √N) = N * (1 + 2 * L) by
      linear_combination (2 * L) * Real.mul_self_sqrt hN'.le] at h3
    rw [hSN] at h4 h5
    have h6 : t ≤ c * bn n √N := by
      rw [show t = c * (1 / √N) by unfold t; ring]
      exact mul_le_mul_of_nonneg_left (Finite.inv_le_bn n hs1) hc.le
    have h7 : 2 * β⁻¹ / ℓ ≤ (2/l) * β⁻¹ :=
      (div_le_div_of_nonneg_left (by positivity) hl hℓ).trans (le_of_eq (by ring))
    have h8 := mul_le_mul_of_nonneg_left (add_le_add h6 h7) (show 0 ≤ K * N by positivity)
    change M * bn n √N < β⁻¹ at hmN
    unfold M at hmN
    rw [div_eq_mul_inv (1 + _)]
    linarith only [h4, h5, h8, mul_le_mul_of_nonneg_left h3 hA,
      mul_le_mul_of_nonneg_left hmN.le hN'.le]
  have hc' : Fintype.card S = N := by rw [Fintype.card_coe, hSN]
  have hd := Finite.discs_lower hb hc' (HF m n) y (fun σ x => Low.HF_comp _ _ σ x) hy hsep hE
  have heq : Fintype.card S = Fintype.card (Fin N) := hc'.trans (Fintype.card_fin _).symm
  have h1 := Low.lint_equiv (Fintype.equivOfCardEq heq) Λ (fun x : Fin N → Plane =>
    ENNReal.ofReal (Real.exp (-β * (HF m n x - N * Gen.latEnergy m n ℓ))))
  simp only [Low.HF_comp] at h1
  rw [← h1] at hd
  simp only [Low.HF_energy hn hm] at hd
  exact (Low.hard_ens hn hm hρ hN hΛ _).le_LZ hb.le hd

end LJ.Exp.Six
