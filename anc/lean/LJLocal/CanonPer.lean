import LJLocal.CanonFrozen

/-!
# Theorem 1.6 (c): the periodic ensemble
-/

open MeasureTheory
open scoped Real ENNReal

namespace LJ.Local

open LJ

variable {N : ℕ}

lemma const_per : 4 * (2 * 49 ^ 6 * 1.545) * Real.exp 1 ^ 2 * 150 / π ≤ Real.exp 32 := by
  have h1 := exp_one_sq_le
  have h2 := Real.pi_gt_d6
  have h3 : Real.exp 32 = Real.exp 1 ^ 32 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : (7.4e13 : ℝ) ≤ Real.exp 1 ^ 32 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num)
      (show (2.718 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 32)
    norm_num
  rw [h3, div_le_iff₀ Real.pi_pos]
  have h5 := mul_le_mul h4 h2.le (by norm_num) (by positivity)
  have h6 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * (2 * 49 ^ 6 * 1.545) * 150 by
    norm_num)
  norm_num at h5 h6 ⊢
  linarith

section

variable {β : ℝ} {b1 b2 : ℤ × ℤ}

lemma perGibbs_eq (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) (β : ℝ) :
    perGibbs β b1 b2 N = boltz (volume.restrict (Set.univ.pi fun _ : Fin N => perCell b1 b2))
      (fun x => perExcess b1 b2 x) β := by
  have h1 : (fun x : Fin N → Plane => perEnergy b1 b2 x) =
      fun x => perExcess b1 b2 x + N * eTri := by
    funext x; unfold perExcess; ring
  unfold perGibbs perWeight
  rw [boltz_eq _ (fun x => perEnergy b1 b2 x), h1, boltz_shift (measurable_perExcess hdet)]

/-- The logarithm of the ratio of the partition functions. -/
noncomputable def perL (N : ℕ) (β : ℝ) : ℝ := 32 * N + Real.log (1.5 * (β / 2) ^ (3 / 2 : ℝ))

lemma perL_ge (hβ : 4e10 ≤ β) (hN : 1 ≤ N) : 1 ≤ perL N β := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 1 ≤ (β / 2) ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow (by norm_num at hβ ⊢; linarith) (by norm_num)
  have h2 : 0 ≤ Real.log (1.5 * (β / 2) ^ (3 / 2 : ℝ)) :=
    Real.log_nonneg (by norm_num; linarith)
  unfold perL; linarith

lemma perL_le (hβ : 4e10 ≤ β) : 2 * perL N β ≤ 64 * N + 3 * Real.log β + 1 := by
  have hβ0 : 0 < β := by norm_num at hβ; linarith
  have h1 : Real.log (1.5 * (β / 2) ^ (3 / 2 : ℝ)) =
      Real.log 1.5 + 3 / 2 * (Real.log β - Real.log 2) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by positivity),
      Real.log_div hβ0.ne' two_ne_zero]
  have h2 : Real.log 1.5 ≤ 1.5 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold perL
  rw [h1]
  norm_num at h2 ⊢
  linarith

lemma per_ratio (hβ : 4e10 ≤ β) (hN : 1 ≤ N) (hdetN : (b1.1 * b2.2 - b1.2 * b2.1).natAbs = N) :
    partZ (volume.restrict (Set.univ.pi fun _ : Fin N => perCell b1 b2))
      (fun x => perExcess b1 b2 x) β ≠ 0 ∧
    partZ (volume.restrict (Set.univ.pi fun _ : Fin N => perCell b1 b2))
      (fun x => perExcess b1 b2 x) β ≠ ⊤ ∧
    partZ (volume.restrict (Set.univ.pi fun _ : Fin N => perCell b1 b2))
      (fun x => perExcess b1 b2 x) (β / 2) ≤ ENNReal.ofReal (Real.exp (perL N β)) *
        partZ (volume.restrict (Set.univ.pi fun _ : Fin N => perCell b1 b2))
          (fun x => perExcess b1 b2 x) β := by
  have hβ0 : 0 < β := by norm_num at hβ; linarith
  have hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0 := by
    intro h; rw [h] at hdetN; simp at hdetN; omega
  obtain ⟨D⟩ := exists_localData
  obtain ⟨reps, hbij⟩ := exists_reps hN hdetN
  obtain ⟨hFm, hFu⟩ := perCell_unique (b1 := b1) (b2 := b2) hdet
  have hdom : ∀ s, partZ (volume.restrict (Set.univ.pi fun _ : Fin N => perCell b1 b2))
      (fun x => perExcess b1 b2 x) s = partZ (volume.restrict (Set.univ.pi fun _ : Fin N =>
        repDom reps)) (fun x => perExcess b1 b2 x) s := by
    intro s
    refine lintegral_domain _ _ hFm (measurableSet_repDom reps) hFu (repDom_unique hbij)
      _ (measurable_weight (measurable_perExcess hdet) s) (fun x g => ?_)
    have e : perExcess b1 b2 (x + fun i => lv b1 b2 (g i)) = perExcess b1 b2 x := by
      unfold perExcess; rw [perEnergy_shift]
    change ENNReal.ofReal (Real.exp (-s * perExcess b1 b2 (x + fun i => lv b1 b2 (g i)))) = _
    rw [e]
  have hlow := per_lower hdet hbij (C := 150) (β := β) (by norm_num) C2_a_le hβ0
    (by norm_num at hβ ⊢; linarith)
  have hup : partZ (volume.restrict (Set.univ.pi fun _ : Fin N => repDom reps))
      (fun x => perExcess b1 b2 x) (β / 2) ≤ _ :=
    per_volume_le (u := β / 2) (by norm_num at hβ ⊢; linarith) hdet reps
  rw [← hdom] at hlow hup
  have hpos : 0 < (N.factorial : ℝ) * (π / (Real.exp 1 * 150 * β)) ^ N := by
    have := Nat.factorial_pos N
    have := Real.pi_pos
    positivity
  have hnn : ∀ᵐ x ∂((volume : Measure (Fin N → Plane)).restrict
      (Set.univ.pi fun _ : Fin N => perCell b1 b2)), 0 ≤ perExcess b1 b2 x := by
    filter_upwards [ae_restrict_of_ae (ae_iff.mpr (volume_not_incongruent hdet))] with x hx
    exact perExcess_nonneg D.toAuxData hdet x hx
  refine ⟨fun h => ?_, ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup)
    (partZ_anti hnn (by linarith)), hup.trans ?_⟩
  · rw [h] at hlow
    exact absurd (le_antisymm hlow zero_le) (ENNReal.ofReal_pos.mpr hpos).ne'
  · have h1 := pow_ratio (N := N) (A := 4 * (2 * 49 ^ 6 * 1.545)) (C := 150) (β := β)
      (by norm_num) (by norm_num) hβ0 const_per
    have e1 : 4 * (N : ℝ) * (2 * 49 ^ 6 * (1.545 / (2 * (β / 2)))) =
        4 * (2 * 49 ^ 6 * 1.545) * N / β := by
      rw [show 2 * (β / 2) = β by ring]; ring
    have hF : 0 < 1.5 * (β / 2) ^ (3 / 2 : ℝ) := by positivity
    have e2 : Real.exp (perL N β) = Real.exp (N * 32) * (1.5 * (β / 2) ^ (3 / 2 : ℝ)) := by
      rw [perL, Real.exp_add, Real.exp_log hF, mul_comm (32 : ℝ)]
    rw [e1, e2]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 hF.le)).trans ?_
    rw [show Real.exp (N * 32) * ((N.factorial : ℝ) * (π / (Real.exp 1 * 150 * β)) ^ N) *
      (1.5 * (β / 2) ^ (3 / 2 : ℝ)) = Real.exp (N * 32) * (1.5 * (β / 2) ^ (3 / 2 : ℝ)) *
        ((N.factorial : ℝ) * (π / (Real.exp 1 * 150 * β)) ^ N) by ring,
      ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right hlow _

end

/-- The Boltzmann measure of a permutation invariant energy in a product container is permutation
invariant. -/
lemma boltz_perm {F : Set Plane} (hF : MeasurableSet F) {δ : (Fin N → Plane) → ℝ}
    (hδ : Measurable δ) (hperm : ∀ (σ : Equiv.Perm (Fin N)) x, δ (fun k => x (σ k)) = δ x) (β : ℝ)
    (σ : Equiv.Perm (Fin N)) {g : (Fin N → Plane) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (fun k => x (σ k))
        ∂(boltz (volume.restrict (Set.univ.pi fun _ : Fin N => F)) δ β) =
      ∫⁻ x, g x ∂(boltz (volume.restrict (Set.univ.pi fun _ : Fin N => F)) δ β) := by
  have hmp := volume_preserving_perm σ
  have hΩ : MeasurableSet (Set.univ.pi fun _ : Fin N => F) := MeasurableSet.univ_pi fun _ => hF
  have hr := hmp.restrict_preimage hΩ
  have e : (fun x : Fin N → Plane => fun k => x (σ k)) ⁻¹' (Set.univ.pi fun _ : Fin N => F) =
      Set.univ.pi fun _ : Fin N => F := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h k
      have := h (σ.symm k)
      rwa [σ.apply_symm_apply] at this
    · exact fun h k => h (σ k)
  rw [e] at hr
  have hgσ : Measurable fun x : Fin N → Plane => g (fun k => x (σ k)) := hg.comp hmp.measurable
  rw [lintegral_boltz hδ hgσ, lintegral_boltz hδ hg]
  congr 1
  rw [← hr.lintegral_comp (show Measurable fun x => ENNReal.ofReal (Real.exp (-β * δ x)) * g x from
    (measurable_weight hδ β).mul hg)]
  refine lintegral_congr fun x => ?_
  rw [hperm]

/-- Theorem 1.6 (c). -/
theorem canonicalPeriodic : CanonicalPeriodic := by
  classical
  intro β hβ N hN b1 b2 hdetN
  have hβ0 : 0 < β := by norm_num at hβ; linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0 := by
    intro h; rw [h] at hdetN; simp at hdetN; omega
  obtain ⟨D⟩ := exists_localData
  obtain ⟨h0, htop, hr⟩ := per_ratio hβ hN hdetN
  have hm := measurable_perExcess (N := N) hdet
  have hinj : ∀ᵐ x ∂((volume : Measure (Fin N → Plane)).restrict
      (Set.univ.pi fun _ : Fin N => perCell b1 b2)), Function.Injective (lifted b1 b2 x) :=
    ae_restrict_of_ae (ae_iff.mpr (volume_not_incongruent hdet))
  have hnn : ∀ᵐ x ∂((volume : Measure (Fin N → Plane)).restrict
      (Set.univ.pi fun _ : Fin N => perCell b1 b2)), 0 ≤ perExcess b1 b2 x := by
    filter_upwards [hinj] with x hx using perExcess_nonneg D.toAuxData hdet x hx
  rw [perGibbs_eq hdet]
  set μ := boltz (volume.restrict (Set.univ.pi fun _ : Fin N => perCell b1 b2))
    (fun x => perExcess b1 b2 x) β with hμ
  have hE : ∫⁻ x, ENNReal.ofReal (perExcess b1 b2 x) ∂μ ≤
      ENNReal.ofReal ((64 * N + 3 * Real.log β + 1) * (1 / β)) := by
    refine (expect_le hm hnn hβ0 h0 htop (perL_ge hβ hN) hr).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (perL_le hβ) (by positivity)
  refine ⟨boltz_prob hm h0 htop, hE, fun R ε hR hε hεa i => ?_⟩
  have hC := Creg_pos R ε
  set T : Fin N → Set (Fin N → Plane) := fun j => {x | ¬ Good R ε (lifted b1 b2 x) (j, 0)} with hT
  have hTm : ∀ j, MeasurableSet (T j) := fun j =>
    (measurableSet_good_of R ε (fun x => lifted b1 b2 x)
      (fun q => (continuous_apply q.1).add continuous_const) (j, 0)).compl
  have hsym : ∀ j, μ (T j) = μ (T i) := by
    intro j
    set σ : Equiv.Perm (Fin N) := Equiv.swap i j with hσ
    rw [← lintegral_indicator_one (hTm j), ← lintegral_indicator_one (hTm i), hμ,
      ← boltz_perm (perCell_unique hdet).1 hm
        (fun σ x => by unfold perExcess; rw [perEnergy_perm x σ]) β σ
        (measurable_one.indicator (hTm i))]
    refine lintegral_congr fun x => ?_
    have hiff : (fun k => x (σ k)) ∈ T i ↔ x ∈ T j := by
      simp only [hT, Set.mem_setOf_eq]
      refine not_congr ?_
      set eσ : Fin N × (ℤ × ℤ) ≃ Fin N × (ℤ × ℤ) := σ.prodCongr (Equiv.refl _) with heσ
      have e : lifted b1 b2 (fun k => x (σ k)) = lifted b1 b2 x ∘ eσ := rfl
      rw [e, good_reindex]
      have : eσ (i, 0) = (j, 0) := by simp [heσ, hσ]
      rw [this]
    simp only [Set.indicator_apply, hiff, Pi.one_apply]
  have hsum : ∑ j, μ (T j) ≤
      ENNReal.ofReal (Creg R ε * ((64 * N + 3 * Real.log β + 1) * (1 / β))) := by
    have e1 : ∑ j, μ (T j) = ∫⁻ x, ∑ j, (T j).indicator (1 : (Fin N → Plane) → ℝ≥0∞) x ∂μ := by
      rw [lintegral_finsetSum _ fun j _ => measurable_one.indicator (hTm j)]
      exact Finset.sum_congr rfl fun j _ => (lintegral_indicator_one (hTm j)).symm
    rw [e1]
    have h1 : ∀ᵐ x ∂μ, ∑ j, (T j).indicator (1 : (Fin N → Plane) → ℝ≥0∞) x ≤
        ENNReal.ofReal (Creg R ε) * ENNReal.ofReal (perExcess b1 b2 x) := by
      filter_upwards [boltz_ac.ae_le hinj] with x hx
      have h2 := localOrderPeriodicExplicit R ε hR hε hεa N b1 b2 hdet x hx
      have e2 : ∑ j, (T j).indicator (1 : (Fin N → Plane) → ℝ≥0∞) x =
          (Nat.card {j : Fin N // ¬ Good R ε (lifted b1 b2 x) (j, 0)} : ℝ≥0∞) := by
        have e3 : ∀ j, (T j).indicator (1 : (Fin N → Plane) → ℝ≥0∞) x =
            if ¬ Good R ε (lifted b1 b2 x) (j, 0) then 1 else 0 := fun j => by
          simp only [Set.indicator_apply, hT, Set.mem_setOf_eq, Pi.one_apply]
        simp only [e3]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card,
          Fintype.card_subtype]
      rw [e2, ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal h2
    refine (lintegral_mono_ae h1).trans ?_
    rw [lintegral_const_mul _ hm.ennreal_ofReal, ENNReal.ofReal_mul hC.le]
    exact mul_le_mul_right hE _
  rw [Finset.sum_congr rfl (fun j _ => hsym j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hN1 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  change μ (T i) ≤ _
  refine (ENNReal.mul_le_mul_iff_right hN1 (ENNReal.natCast_ne_top N)).mp
    (hsum.trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  field_simp
  ring

end LJ.Local
