import LJExp.Vibration.Limit
import LJExp.Vibration.EnergyMoment

/-!
# The vibrational limit and the reference maximum in Theorem 1.8

`vibrational_reference` has the cutoff and interval quantifiers of the theorem.
It holds at every positive inverse temperature, and gives the limit of `fB`
at the periods `100*(k+1)` with mass `(k+1)⁻¹` from the statement.
-/

open Set Filter Topology MeasureTheory

namespace LJ.Exp

open LJ

variable {m n κ β η tp : ℝ} {χ : ℝ → ℝ}

namespace Vibration

theorem ref_continuous (hn : 2 < n) (hm : n < m) (hη : η ≤ 1 / 2)
    (hf : ContinuousOn (fun t => fBeta m n χ κ β (ell m n t)) (Icc (1 - η) tp)) (μ : ℝ) :
    ContinuousOn (refBranch m n χ κ β μ) (Icc (1 - η) tp) := by
  have ht (t : ℝ) (h : t ∈ Icc (1 - η) tp) : 0 < t := by linarith [h.1]
  have hr : ContinuousOn (rT m n) (Icc (1 - η) tp) := by
    intro t h
    have hl := ell_pos hn hm (ht t h)
    exact (((ell_cont m n (ht t h)).pow 2).const_mul (√3 / 2) |>.inv₀
      (show √3 / 2 * ell m n t ^ 2 ≠ 0 by positivity)).continuousWithinAt
  have he : ContinuousOn (eT m n) (Icc (1 - η) tp) := fun t h =>
    (hasDerivAt_eT hn hm (ht t h)).continuousAt.continuousWithinAt
  exact hr.mul ((continuousOn_const.sub he).add ((hf.sub continuousOn_const).const_mul _))

/-- Every maximiser, without a uniqueness assumption, gives the value defining `pRef`. -/
theorem pRef_eq {μ t : ℝ} (ht : t ∈ Icc (1 - η) tp)
    (h : IsMaxOn (refBranch m n χ κ β μ) (Icc (1 - η) tp) t) :
    pRef m n χ κ η tp β μ = refBranch m n χ κ β μ t := by
  refine IsGreatest.csSup_eq ⟨mem_image_of_mem _ ht, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact h hs

end Vibration

open Vibration

/-- The reference-integral part of Theorem 1.8: uniform convergence, continuity,
and attainment for every chemical potential. -/
theorem vibrational_reference (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∀ β : ℝ, 0 < β →
          TendstoUniformlyOn (fun k t => fB m n χ κ β k (ell m n t))
            (fun t => fBeta m n χ κ β (ell m n t)) atTop (Icc (1 - η) tp) ∧
          ContinuousOn (fun t => fBeta m n χ κ β (ell m n t)) (Icc (1 - η) tp) ∧
          ∀ μ : ℝ, ContinuousOn (refBranch m n χ κ β μ) (Icc (1 - η) tp) ∧
            ∃ t ∈ Icc (1 - η) tp, IsMaxOn (refBranch m n χ κ β μ) (Icc (1 - η) tp) t := by
  obtain ⟨k₁, e₁, _, hk₁, he₁, he', -, _, hlim⟩ := fB_limit hn hm hχ htp
  obtain ⟨k₂, hk₂, hc⟩ := finite_continuity hn hm hχ htp
  refine ⟨min k₁ k₂, lt_min hk₁ hk₂, ?_⟩
  intro κ hk hk'
  obtain ⟨hk₁', hk₂'⟩ := le_min_iff.mp hk'
  obtain ⟨e₂, he₂, h⟩ := hc κ hk hk₂'
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  intro η he he₀ β hb
  obtain ⟨he₁', he₂'⟩ := le_min_iff.mp he₀
  have hu := (hlim hk hk₁' he he₁' hb).1
  have hv := hu.continuousOn ((h η he he₂').mono fun _ h' => h' β hb).frequently
  refine ⟨hu, hv, fun μ => ?_⟩
  have hμ := ref_continuous hn hm (he₁'.trans he') hv μ
  exact ⟨hμ, isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith)) hμ⟩

/-- The same uniform limit and continuity in the spacing variable itself. -/
theorem vibration_spacing (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∀ β : ℝ, 0 < β →
          let S := ell m n '' Icc (1 - η) tp
          TendstoUniformlyOn (fB m n χ κ β) (fBeta m n χ κ β) atTop S ∧
          UniformContinuousOn (fBeta m n χ κ β) S := by
  obtain ⟨k, hk, h⟩ := vibrational_reference hn hm hχ htp
  refine ⟨k, hk, fun κ hκ hκ' => ?_⟩
  obtain ⟨e, he, he'⟩ := h κ hκ hκ'
  refine ⟨min e (1/2), lt_min he (by norm_num), ?_⟩
  intro η hη hη' β hb S
  obtain ⟨h₁, h₂, -⟩ := he' η hη (hη'.trans (min_le_left _ _)) β hb
  constructor
  · rw [Metric.tendstoUniformlyOn_iff] at h₁ ⊢
    intro ε hε
    filter_upwards [h₁ ε hε] with i hi
    rintro _ ⟨t, ht, rfl⟩
    exact hi t ht
  have ha := Gen.spacing_pos hn hm
  have hn' : 0 < n := by linarith
  let g := fun l : ℝ => (l / Gen.spacing m n) ^ (-n)
  have ht (t) (h : t ∈ Icc (1 - η) tp) : 0 < t := by
    linarith [h.1, hη'.trans (min_le_right _ _)]
  have inv (t) (h : t ∈ Icc (1 - η) tp) : g (ell m n t) = t := by
    unfold g ell
    rw [mul_div_cancel_left₀ _ ha.ne', ← Real.rpow_mul (ht t h).le,
      show -(1 / n) * -n = 1 by field_simp, Real.rpow_one]
  have hg : ContinuousOn g S := by
    refine (continuousOn_id.div_const (Gen.spacing m n)).rpow_const ?_
    rintro _ ⟨t, ht', rfl⟩
    exact Or.inl (div_pos (ell_pos hn hm (ht t ht')) ha).ne'
  have hs : IsCompact S := isCompact_Icc.image_of_continuousOn
    (fun t h => (ell_cont m n (ht t h)).continuousWithinAt)
  have hm' : MapsTo g S (Icc (1 - η) tp) := by
    rintro _ ⟨t, h, rfl⟩
    rwa [inv t h]
  refine hs.uniformContinuousOn_of_continuous ((h₂.comp hg hm').congr ?_)
  rintro _ ⟨t, h, rfl⟩
  simp only [Function.comp_apply, inv t h]

/-- Directly usable with the two corresponding conjuncts of `ExponentialBounds`. -/
theorem vibration (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∀ β : ℝ, 0 < β →
          (∀ t ∈ Icc (1 - η) tp, ∃ y : ℝ,
            Tendsto (fun k : ℕ => fB m n χ κ β k (ell m n t)) atTop (𝓝 y)) ∧
          ∀ μ : ℝ, ∃ t ∈ Icc (1 - η) tp,
            IsMaxOn (refBranch m n χ κ β μ) (Icc (1 - η) tp) t := by
  obtain ⟨k, hk, h⟩ := vibrational_reference hn hm hχ htp
  refine ⟨k, hk, fun κ hκ hκ' => ?_⟩
  obtain ⟨e, he, he'⟩ := h κ hκ hκ'
  refine ⟨e, he, fun η hη hη' β hb => ?_⟩
  obtain ⟨h₁, -, h₂⟩ := he' η hη hη' β hb
  exact ⟨fun _ ht => ⟨_, h₁.tendsto_at ht⟩, fun μ => (h₂ μ).2⟩

end LJ.Exp
