import LJExp.Vibration.Stress.Partition

/-! # Response of the massive torus and the limiting free energy

Use a larger interval of spacings for differentiation at the endpoints.
The finite-volume response is an average of the compression. Its uniform
bounds pass to differences of the limiting free energy.
-/

open Filter Set MeasureTheory Topology
noncomputable section
namespace LJ.Exp.Vibration
open LJ
variable {m n tp : ℝ} {χ : ℝ → ℝ}

namespace Stress

lemma spacing_interval (m n : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    Icc (ell m n t) (ell m n s) ⊆ ell m n '' Icc s t :=
  intermediate_value_Icc' hst fun _ hr =>
    (ell_cont m n (hs.trans_le hr.1)).continuousWithinAt

lemma spacing_nhds (hn : 2 < n) (hm : n < m) {s t r : ℝ}
    (hs : 0 < s) (hst : s < t) (htr : t < r) :
    ell m n '' Icc s r ∈ 𝓝 (ell m n t) := by
  have hn' : 0 < n := by linarith
  have he {x y : ℝ} (hx : 0 < x) (hxy : x < y) : ell m n y < ell m n x :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx hxy (by simp [hn']))
      (Gen.spacing_pos hn hm)
  exact mem_of_superset (Icc_mem_nhds (he (hs.trans hst) htr) (he hs hst))
    (spacing_interval m n hs (hst.trans htr).le)

lemma spacing_difference {a x y C : ℝ} (ha : 0 < a) (hx : a ≤ x) (hxy : x ≤ y)
    {f : ℝ → ℝ} (h : ∀ r ∈ Icc x y, DifferentiableAt ℝ f r ∧ r * deriv f r ∈ Icc 0 C) :
    f y - f x ∈ Icc 0 (C / a * (y - x)) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  obtain ⟨r, hr, hd⟩ := exists_deriv_eq_slope f hxy
    (fun z hz => (h z hz).1.continuousAt.continuousWithinAt)
    (fun z hz => (h z (Ioo_subset_Icc_self hz)).1.differentiableWithinAt)
  have har := hx.trans hr.1.le
  obtain ⟨h₁, h₂⟩ := (h r (Ioo_subset_Icc_self hr)).2
  have h₀ := nonneg_of_mul_nonneg_right h₁ (ha.trans_le har)
  have hu : deriv f r ≤ C / a := by
    rw [le_div_iff₀ ha, mul_comm]
    exact (mul_le_mul_of_nonneg_right har h₀).trans h₂
  rw [← (eq_div_iff (sub_pos.mpr hxy).ne').mp hd]
  exact ⟨mul_nonneg h₀ (sub_nonneg.mpr hxy.le),
    mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hxy.le)⟩

end Stress

theorem torus_response (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η C : ℝ, 0 < κ₀ ∧ 0 < η ∧ η ≤ 1/2 ∧ 0 < C ∧
      ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] {κ β t : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < β →
        t ∈ Icc (1-η) tp →
          let ℓ := ell m n t
          let T := energy m n χ κ β ℓ M
          Integrable (compression m n χ κ β ℓ) (Pinned.density T) ∧
          DifferentiableAt ℝ (fun a => free m n χ κ β a M) ℓ ∧
          ℓ * deriv (fun a => free m n χ κ β a M) ℓ =
            Pinned.average T (compression m n χ κ β ℓ) / (M:ℝ)^2 ∧
          ℓ * deriv (fun a => free m n χ κ β a M) ℓ ∈ Icc 0 C := by
  have hp : 1 < tp + 1 := by linarith
  obtain ⟨k₁, e₁, c, A, hk₁, hk₁', he₁, he₁', hc, -, h₁⟩ := torus_coercive hn hm hχ hp
  obtain ⟨k₂, e₂, d, _, hk₂, -, he₂, -, hd, -, h₂⟩ := torus_strong hn hm hχ hp
  obtain ⟨k₃, e₃, b, D, hk₃, he₃, -, hb, hD, h₃⟩ := compression_bounds hn hm hχ hp
  let e := min e₁ (min e₂ e₃)
  have he : 0 < e := lt_min he₁ (lt_min he₂ he₃)
  have he' : e ≤ 1/2 := (min_le_left _ _).trans he₁'
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨min k₁ (min k₂ k₃), e / 2, 4 * (D / c) * Real.log 2,
    by positivity, half_pos he, by linarith, by positivity, ?_⟩
  filter_upwards [h₁, h₂, h₃] with M hM hM' hM''
  intro inst κ β t hk hk' hβ ht ℓ T
  obtain ⟨hk₁₀, hk₂₃⟩ := le_min_iff.mp hk'
  obtain ⟨hk₂₀, hk₃₀⟩ := le_min_iff.mp hk₂₃
  have hl : 0 < ℓ := ell_pos hn hm (by linarith [ht.1])
  have hs : ell m n '' Icc (1-e) (tp+1) ∈ 𝓝 ℓ :=
    Stress.spacing_nhds hn hm (by linarith) (by linarith [ht.1]) (by linarith [ht.2])
  have hle₁ : e ≤ e₁ := min_le_left _ _
  have hle₂ : e ≤ e₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hle₃ : e ≤ e₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine Stress.local_response hχ hk (hk₁₀.trans hk₁') hβ hl (div_pos hD hc) ?_ ?_
  · filter_upwards [hs] with a ha
    obtain ⟨r, hr, rfl⟩ := ha
    intro u
    have hK := (hM hk hk₁₀ hβ (t := r) ⟨by linarith [hr.1], hr.2⟩ u).1
    obtain ⟨hder, hlo, hhi⟩ := hM'' hk hk₃₀ hβ (t := r) ⟨by linarith [hr.1], hr.2⟩ u
    refine ⟨hder, (mul_nonneg hb.le (gradSq_nonneg u)).trans hlo, hhi.trans ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_left hK hD.le]
  · exact Stress.half_energy hd
      (fun u => (hM hk hk₁₀ hβ (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ u).2)
      (fun u v => (hM' hk hk₂₀ hβ (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ u v).1)

theorem limit_response (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η C : ℝ, 0 < κ₀ ∧ 0 < η ∧ η ≤ 1/2 ∧ 0 < C ∧
      ∀ {κ β s t : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < β → 1-η ≤ s → s ≤ t → t ≤ tp →
          fBeta m n χ κ β (ell m n s) - fBeta m n χ κ β (ell m n t) ∈
            Icc 0 (C * (ell m n s - ell m n t)) := by
  obtain ⟨k₁, e₁, C, hk₁, he₁, he₁', hC, h⟩ := torus_response hn hm hχ htp
  obtain ⟨k₂, e₂, _, hk₂, he₂, -, -, _, hf⟩ := fB_limit hn hm hχ htp
  have he := lt_min he₁ he₂
  have he' : min e₁ e₂ ≤ 1/2 := (min_le_left _ _).trans he₁'
  have ha := ell_pos hn hm (one_pos.trans htp)
  refine ⟨min k₁ k₂, min e₁ e₂, C / ell m n tp, lt_min hk₁ hk₂, he, he', div_pos hC ha, ?_⟩
  intro κ β s t hk hk' hb hs hst ht
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hk'
  have hlim := (hf hk h₂ he (min_le_right _ _) hb).1
  have hs' : 0 < s := by linarith
  refine isClosed_Icc.mem_of_tendsto
    ((hlim.tendsto_at (show s ∈ Icc (1-min e₁ e₂) tp from ⟨hs, hst.trans ht⟩)).sub
      (hlim.tendsto_at (show t ∈ Icc (1-min e₁ e₂) tp from ⟨hs.trans hst, ht⟩))) ?_
  filter_upwards [period_tendsto.eventually h] with k hM
  rw [fB_eq, fB_eq]
  refine Stress.spacing_difference ha (ell_lower hn hm (hs'.trans_le hst) ht)
    (ell_lower hn hm hs' hst) (f := fun r => free m n χ κ β r (100 * (k+1))) ?_
  intro r hr
  obtain ⟨z, hz, rfl⟩ := Stress.spacing_interval m n hs' hst hr
  have hz' : z ∈ Icc (1-e₁) tp :=
    ⟨(sub_le_sub_left (min_le_left _ _) 1).trans (hs.trans hz.1), hz.2.trans ht⟩
  obtain ⟨-, hd, -, hbound⟩ := hM hk h₁ hb hz'
  exact ⟨hd, hbound⟩

end LJ.Exp.Vibration
