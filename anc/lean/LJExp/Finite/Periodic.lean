import LJExp.Finite.Periods
import LJExp.Finite.Hard

/-!
# An unconditional periodic bound, uniform in the period lattice

The small-displacement trial gives `O((1 + log β)/β)`, sufficient for the
geometric regime. The energy has all periodic images, including self-images.
-/

open MeasureTheory Set Filter
open scoped Real ENNReal

namespace LJ.Exp.Finite

open Low (Site Reps Ens LZ sites rp)
open LowStatement (torusEnergy TorusCell confs pot mean)

variable {m n a β R ε : ℝ} {Γ : AddSubgroup Site}

lemma periodic_motion (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (Γ : AddSubgroup Site) (S : Finset Site), Reps Γ S →
      ∀ ω : ℝ, 0 ≤ ω → ω ≤ a / 8 → ∀ v : S → Plane, (∀ i, ‖v i‖ ≤ ω) →
      torusEnergy m n a Γ (sites a S + v) - Γ.index * Gen.latEnergy m n a ≤
        Γ.index * (D * ω) := by
  obtain ⟨g, hg, hg0, h⟩ := bond_kernel hn hm ha
  let G := ∑' d, g d
  have hG : 0 ≤ G := tsum_nonneg hg0
  refine ⟨G / a, by positivity, fun Γ S hS ω hw hw' v hv => ?_⟩
  let x := sites a S
  let y := x + v
  let F := fun (u : S → Plane) (i : S) (q : Site) =>
    pot m n (u i - (u (rp hS q) + triPoint a (q - (rp hS q).1)))
  have he : ∀ i q, y i - (y (rp hS q) + triPoint a (q - (rp hS q).1)) =
      triPoint a (i.1 - q) + (v i - v (rp hS q)) := by
    intro i q
    simp only [y, x, sites, Pi.add_apply, Low.triPoint_sub']; abel
  have he' : ∀ i : S, ∀ q, x i - (x (rp hS q) + triPoint a (q - (rp hS q).1)) =
      triPoint a (i.1 - q) := by
    intro i q
    simp only [x, sites, Low.triPoint_sub']; abel
  let δ := 2 * ω / a
  have hδ : δ ≤ 3 / 4 := (div_le_iff₀ ha).mpr (by linarith)
  have hδ' : 0 ≤ δ := by unfold δ; positivity
  have hrow : ∀ i : S, ∑' q, F y i q ≤ (∑' q, F x i q) + δ * G := by
    intro i
    have hs : Summable fun q => g (i.1 - q) := (Equiv.subLeft _).summable_iff.mpr hg
    have hs' : Summable (F x i) := Low.summable_row hn hm ha hS x i
    rw [show G = ∑' q, g (i.1 - q) from (Low.tsum_site_sub g _).symm, ← tsum_mul_left,
      ← hs'.tsum_add (hs.mul_left _)]
    refine Summable.tsum_le_tsum (fun q => ?_) (Low.summable_row hn hm ha hS y i)
      (hs'.add (hs.mul_left _))
    simp only [F, pot, he, he']
    by_cases hq : i.1 = q
    · subst q
      rw [Low.rp_mem, sub_self (v i), add_zero]
      exact le_add_of_nonneg_right (mul_nonneg hδ' (hg0 _))
    have hd := sub_ne_zero.mpr hq
    have hv' : ‖v i - v (rp hS q)‖ ≤ 2 * ω := (norm_sub_le _ _).trans (by linarith [hv i, hv (rp hS q)])
    refine h a le_rfl _ hd _ δ ?_ hδ
    simpa only [sub_zero, mul_one, zero_add] using perturbed_dist ha le_rfl hw hd hv'
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Low.card_reps hS,
    nsmul_eq_mul] at hsum
  rw [← Low.torus_sites hn hm ha hS, Low.torus_eq hn hm ha hS, Low.torus_eq hn hm ha hS]
  change 1 / 2 * (∑ i, ∑' q, F y i q) - 1 / 2 * (∑ i, ∑' q, F x i q) ≤ _
  rw [show Γ.index * (G / a * ω) = Γ.index * (δ * G) / 2 by unfold δ; ring]
  linarith

lemma periodic_trial (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Γ : AddSubgroup Site, Γ.index ≠ 0 →
    ∀ Λ : Set Plane, TorusCell a Γ Λ → ∀ β : ℝ, 0 < β → β⁻¹ ≤ a / 8 →
      mean β Λ (N := Γ.index) (torusEnergy m n a Γ)
        (fun x => torusEnergy m n a Γ x - Γ.index * Gen.latEnergy m n a) ≤
        Γ.index * (D * β⁻¹ + (π * a ^ 2 + 1 + 2 * Real.log β) / β) := by
  obtain ⟨D, hD, h⟩ := periodic_motion hn hm ha
  refine ⟨D, hD, fun Γ hΓ Λ hΛ β hb hw => ?_⟩
  obtain ⟨S, hS⟩ := Low.exists_reps_any Γ hΓ
  have hc := Low.card_reps hS
  let c := (Γ.index : ℝ) * Gen.latEnergy m n a
  have he := Low.torus_ens hn hm ha hΓ hS hΛ c
  have hΛ' : TorusCell a Γ (Low.fundD a S) := ⟨Low.measurableSet_fundD _ _, Low.fundD_unique ha S hS⟩
  have hv : volume Λ ≤ ENNReal.ofReal (π * a ^ 2 * Γ.index) := by
    rw [Low.volume_fund hΛ.meas hΛ'.meas hΛ.rep hΛ'.rep, mul_comm _ (Γ.index : ℝ)]
    have h1 := Low.volume_fundD ha S
    rwa [Local.volume_disc ha.le, ENNReal.toReal_ofReal (by positivity), hc] at h1
  refine excess_mean he (by positivity) hv hb (he.le_LZ hb.le ?_)
  have hc' : Fintype.card S = Γ.index := (Fintype.card_coe _).trans hc
  have h1 := discs_lower (Λ := Low.fundD a S) hb hc' (torusEnergy m n a Γ) (sites a S)
    (fun σ x => Low.torus_comp _ σ x) (fun i u hu => Low.fundD_near ha S i.2 (by linarith))
    (fun i j hij => by
      unfold sites
      rw [← Low.triPoint_sub']
      exact lt_of_lt_of_le (by linarith : 2 * β⁻¹ < a)
        (Low.norm_triPoint_pos ha (sub_ne_zero.mpr fun e => hij (Subtype.ext e))))
    (h Γ S hS β⁻¹ (by positivity) hw)
  have e := Low.lint_equiv (Fintype.equivOfCardEq (hc'.trans (Fintype.card_fin Γ.index).symm))
    (Low.fundD a S) (fun x : Fin Γ.index → Plane =>
      ENNReal.ofReal (Real.exp (-β * (torusEnergy m n a Γ x - c))))
  simp only [Low.torus_comp] at e
  rw [Low.torus_int hΛ hΛ']
  rw [← e] at h1
  exact h1

theorem periodic_uniform (hn : 2 < n) (hm : n < m) (hR : 0 < R) (hε : 0 < ε) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ N : ℕ, 1 ≤ N → ∀ b₁ b₂ : Site, (b₁.1 * b₂.2 - b₁.2 * b₂.1).natAbs = N →
      canonMean β (perDom m n b₁ b₂) (N := N) (perE m n b₁ b₂)
        (fun x => (Nat.card {i : Fin N // ¬ Gen.Regular (Gen.spacing m n) R ε
          (lift m n b₁ b₂ x) (i, 0)} : ℝ) / N) ≤ C * thermal β := by
  let a := Gen.spacing m n
  have ha : 0 < a := Gen.spacing_pos hn hm
  obtain ⟨τ, K, ht, ht', hK, h⟩ := propagate_periodic ha hR hε
  obtain ⟨K', hK', h'⟩ := torus_static hn hm ht ht'
  obtain ⟨D, hD, htrial⟩ := periodic_trial hn hm ha
  refine ⟨K * K' * (D + (π * a ^ 2 + 2)), max 1 (8 / a), by positivity, le_max_left _ _,
    fun β hβ N hN b₁ b₂ hdet => ?_⟩
  have hd : Low.dt b₁ b₂ ≠ 0 := by unfold Low.dt; omega
  let Γ := periods b₁ b₂
  have hi : Γ.index = N := (periods_index hd).trans hdet
  have hΓ : Γ.index ≠ 0 := by omega
  clear hdet
  subst N
  have hb := (le_max_left _ _).trans hβ
  have hb0 : 0 < β := by linarith
  have hw : β⁻¹ ≤ a / 8 := by
    rw [inv_le_iff_one_le_mul₀ hb0]
    linarith [(div_le_iff₀ ha).mp ((le_max_right _ _).trans hβ)]
  have hΛ := per_cell ha hd
  obtain ⟨S, hS⟩ := Low.exists_reps_any Γ hΓ
  have he := Low.torus_ens hn hm ha hΓ hS hΛ (Γ.index * Gen.latEnergy m n a)
  have hU : (perE m n b₁ b₂ (N := Γ.index)) = torusEnergy m n a Γ :=
    funext (perE_torus hn hm hd)
  rw [hU]
  refine (defects_of_excess he hb0 hN (mul_nonneg hK.le hK'.le) (fun x => by positivity) ?_
    (htrial Γ hΓ _ hΛ β hb0 hw)).trans ?_
  · filter_upwards [ae_restrict_of_ae Low.ae_injective, ae_restrict_mem he.measBox] with x hx hxΛ
    have hN' : (0 : ℝ) < Γ.index := by exact_mod_cast hN
    rw [div_mul_cancel₀ _ hN'.ne', mul_assoc]
    have h1 := h' hN b₁ b₂ hd x hx hxΛ
    rw [hU] at h1
    exact (h b₁ b₂ x).trans (mul_le_mul_of_nonneg_left h1 hK.le)
  rw [mul_assoc (K * K'), add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (inv_le_thermal hb) hD)
    (thermal_bound (by positivity) hb)) (by positivity)

theorem periodic_geometric (hn : 2 < n) (hm : n < m) (hR : 0 < R) (hε : 0 < ε) :
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ N : ℕ, 1 ≤ N → ∀ b₁ b₂ : Site, (b₁.1 * b₂.2 - b₁.2 * b₂.1).natAbs = N →
    ∀ α : ℝ, 0 < α → thermal β ≤ bn n (min (cap α β) (max 1 (wPer m n b₁ b₂))) →
      canonMean β (perDom m n b₁ b₂) (N := N) (perE m n b₁ b₂)
        (fun x => (Nat.card {i : Fin N // ¬ Gen.Regular (Gen.spacing m n) R ε
          (lift m n b₁ b₂ x) (i, 0)} : ℝ) / N) ≤
        C * bn n (min (⌊Real.exp (α * β)⌋₊ : ℝ) (max 1 (wPer m n b₁ b₂))) := by
  obtain ⟨C, β₀, hC, hb, h⟩ := periodic_uniform hn hm hR hε
  exact ⟨C, β₀, hC, by linarith, fun β hβ N hN b₁ b₂ hd _ _ ht =>
    (h β hβ N hN b₁ b₂ hd).trans (mul_le_mul_of_nonneg_left ht hC.le)⟩

end LJ.Exp.Finite
