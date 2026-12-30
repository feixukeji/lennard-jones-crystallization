import LJExp.Finite.Exact.Endpoint

/-! # A uniform vibration factor on a closed interval of compressions -/

open Filter Set Topology MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open Pinned (ee ee_mono)

variable {m n t tp β L κ σ J B α : ℝ} {χ : ℝ → ℝ}

/-- The stress coefficient may be selected separately at each spacing.
The supremum uses only strictly compressed boxes. -/
def uniformRatio (m n tp β L : ℝ) (p : Geometry) (χ : ℝ → ℝ) (κ B J : ℝ) : ℝ≥0∞ :=
  max 1 (⨆ t ∈ Ioo 1 tp, ⨅ σ ∈ Icc 0 J,
    vibrationRatio (canonical m n β t L) p χ κ B J σ)

private lemma approach (h : 1 ≤ t) (ht : t < tp) (m n β L : ℝ) (p : Geometry)
    (χ : ℝ → ℝ) (κ B J : ℝ) (hr : uniformRatio m n tp β L p χ κ B J ≠ ⊤) :
    ∃ (v w : ℕ → ℝ) (σ : ℝ), σ ∈ Icc 0 J ∧ Tendsto v atTop (𝓝 t) ∧ Tendsto w atTop (𝓝 σ) ∧
      ∀ i, v i ∈ Ioo t tp ∧ w i ∈ Icc 0 J ∧
        vibrationRatio (canonical m n β (v i) L) p χ κ B J (w i) ≤
          ee 1 * uniformRatio m n tp β L p χ κ B J := by
  let R := uniformRatio m n tp β L p χ κ B J
  have hR : 1 ≤ R := le_max_left _ _
  have h₁ : R < ee 1 * R := by
    have h₂ : 1 < ee 1 := by
      rw [ee,← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (Real.one_lt_exp_iff.mpr one_pos)
    simpa only [one_mul] using ENNReal.mul_lt_mul_left (one_pos.trans_le hR).ne' hr h₂
  obtain ⟨u,-,hu,hu'⟩ := exists_seq_strictAnti_tendsto' ht
  have h₂ (i : ℕ) : ∃ σ ∈ Icc 0 J,
      vibrationRatio (canonical m n β (u i) L) p χ κ B J σ ≤ ee 1 * R := by
    have h₃ : (⨅ σ ∈ Icc 0 J, vibrationRatio (canonical m n β (u i) L) p χ κ B J σ) ≤ R :=
      by
        apply le_trans _ (le_max_right _ _)
        apply le_iSup_of_le (u i)
        apply le_iSup_of_le (show u i ∈ Ioo 1 tp from ⟨h.trans_lt (hu i).1,(hu i).2⟩)
        exact le_rfl
    obtain ⟨σ,hσ⟩ := iInf_lt_iff.mp (h₃.trans_lt h₁)
    obtain ⟨hs,hσ⟩ := iInf_lt_iff.mp hσ
    exact ⟨σ,hs,hσ.le⟩
  choose w hw hw' using h₂
  obtain ⟨σ,hσ,φ,hφ,hwφ⟩ := isCompact_Icc.tendsto_subseq hw
  exact ⟨u ∘ φ,w ∘ φ,σ,hσ,hu'.comp hφ.tendsto_atTop,hwφ,fun i => ⟨hu _,hw _,hw' _⟩⟩

theorem closed_clipped_reward (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ b : ℝ, 0 < b → b ≤ 1/50 → ∃ r : ℝ, 10 ≤ r ∧
    ∀ p : Geometry, p.τ₀ = b → r ≤ p.r → p.δ/(1-p.δ) ≤ κ →
    ∀ J : ℝ, 0 < J → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ β : ℝ in atTop, ∀ t ∈ Ico 1 tp, ∀ L : ℝ, 1 ≤ L → L ≤ Real.exp (α*β) →
    ∃ σ ∈ Icc 0 J, ∀ Q : Set Plane, Convex ℝ Q → MeasurableSet Q → Q ⊆ Local.square 0 L →
      max 1 (clippedSum (canonical m n β t L) p.τ α (field m n χ κ β t L σ) Q) ≤
        ee (clippedPressure m n β t L σ Q + L + 1) * uniformRatio m n tp β L p χ κ (Real.exp (α*β)) J := by
  obtain ⟨k,hk,h⟩ := clipped_reward hn hm hχ htp
  obtain ⟨k',hk',h'⟩ := vibrational_reference hn hm hχ htp
  refine ⟨min k k',lt_min hk hk',?_⟩
  intro κ hκ hκ' b hb hb'
  obtain ⟨r,hr,h₁⟩ := h κ hκ (hκ'.trans (min_le_left _ _)) b hb hb'
  obtain ⟨η,hη,h₂⟩ := h' κ hκ (hκ'.trans (min_le_right _ _))
  refine ⟨r,hr,?_⟩
  intro p hp hpr hpk J hJ
  obtain ⟨a,ha,h₃⟩ := h₁ p hp hpr hpk J hJ
  refine ⟨a,ha,?_⟩
  intro α hα hα'
  filter_upwards [h₃ α hα hα',eventually_gt_atTop 0] with β h₄ hβ t ht L hL hL'
  let R := uniformRatio m n tp β L p χ κ (Real.exp (α*β)) J
  by_cases hR : R = ⊤
  · refine ⟨0,⟨le_rfl,hJ.le⟩,?_⟩
    intro Q _ _ _
    unfold R at hR
    rw [hR,ENNReal.mul_top (show ee _ ≠ 0 from (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')]
    exact le_top
  obtain ⟨v,w,σ,hσ,hv,hw,hs⟩ := approach ht.1 ht.2 _ _ _ _ _ _ _ _ _ hR
  have ht' := zero_lt_one.trans_le ht.1
  have hr₀ := rT_pos hn hm ht'
  have hg := gT_nonneg hn hm ht.1
  refine ⟨σ,hσ,?_⟩
  intro Q hQ hQm hsub
  refine max_le ?_ ?_
  · have hσ' := hσ.1
    have h₅ : 0 ≤ clippedPressure m n β t L σ Q + L + 1 := by unfold clippedPressure; positivity
    have h₆ : 1 ≤ ee (clippedPressure m n β t L σ Q + L + 1) := by
      simpa only [ee,Real.exp_zero,ENNReal.ofReal_one] using ee_mono h₅
    exact one_le_mul_of_one_le_of_one_le h₆ (le_max_left _ _)
  let P := fun t σ => clippedPressure m n β t L σ Q + L + 1
  let F := fun t σ => field m n χ κ β t L σ
  have he := (hasDerivAt_eT hn hm ht').continuousAt.tendsto.comp hv
  have hg' : Tendsto (fun i => gT m n (v i)) atTop (𝓝 (gT m n t)) := by
    have h₅ := (hasDerivAt_muT hn hm ht').continuousAt.tendsto.comp hv
    simpa only [Function.comp_def,muT,add_sub_cancel_left] using h₅.sub he
  have hf := (h₂ η hη le_rfl β hβ).2.1 t (show t ∈ Icc (1-η) tp from
    ⟨by linarith [ht.1],ht.2.le⟩)
  have hf' : Tendsto (fun i => fBeta m n χ κ β (ell m n (v i))) atTop
      (𝓝 (fBeta m n χ κ β (ell m n t))) :=
    hf.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hv,Eventually.of_forall fun i =>
      ⟨by linarith [ht.1,(hs i).1.1],(hs i).1.2.le⟩⟩)
  have hF : Tendsto (fun i => F (v i) (w i)) atTop (𝓝 (F t σ)) :=
    (((hg'.const_mul _).add hw).sub ((hf'.sub_const _).sub (he.const_mul _))).sub_const _
  have hl := ell_pos hn hm ht'
  have hd : Tendsto (fun i => rT m n (v i)) atTop (𝓝 (rT m n t)) :=
    ((((Vibration.ell_cont m n ht').tendsto.comp hv).pow 2).const_mul (√3/2)).inv₀
      (show √3/2*ell m n t^2 ≠ 0 by positivity)
  have hP : Tendsto (fun i => P (v i) (w i)) atTop (𝓝 (P t σ)) :=
    ((((hg'.const_mul β).mul (hd.mul_const _)).add (hw.mul (hd.mul_const _))).add_const _).add_const _
  have h₅ : Tendsto (fun i => ee (P (v i) (w i)) * R) atTop (𝓝 (ee (P t σ) * R)) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp hP))
      (.inr hR)
  refine (clipped_lsc hn hm ht' (fun i => (hs i).1.1.le) hv hF hQ hQm β L p.τ α).trans
    ((liminf_le_liminf (Eventually.of_forall fun i => ?_)).trans_eq h₅.liminf_eq)
  have hi := h₄ (v i) ⟨ht.1.trans_lt (hs i).1.1,(hs i).1.2⟩ L hL hL' (w i) (hs i).2.1 Q hQ hQm hsub
  exact hi.trans ((mul_le_mul_right (hs i).2.2 _).trans_eq (by rw [← mul_assoc,← ee_add]))

theorem closed_reward (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ b : ℝ, 0 < b → b ≤ 1/50 → ∃ r : ℝ, 10 ≤ r ∧
    ∀ p : Geometry, p.τ₀ = b → r ≤ p.r → p.δ/(1-p.δ) ≤ κ →
    ∀ J : ℝ, 0 < J → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ β : ℝ in atTop, ∀ t ∈ Ico 1 tp, ∀ L : ℝ, 1 ≤ L → L ≤ Real.exp (α*β) →
    ∃ σ ∈ Icc 0 J,
      max 1 (squareSum (canonical m n β t L) p.τ α (field m n χ κ β t L σ)) ≤
        ee (pressureTerm m n β t L σ + L + 1) * uniformRatio m n tp β L p χ κ (Real.exp (α*β)) J := by
  obtain ⟨k,hk,h⟩ := closed_clipped_reward hn hm hχ htp
  refine ⟨k,hk,?_⟩
  intro κ hκ hκ' b hb hb'
  obtain ⟨r,hr,hh⟩ := h κ hκ hκ' b hb hb'
  refine ⟨r,hr,?_⟩
  intro p hp hpr hpk J hJ
  obtain ⟨a,ha,hh'⟩ := hh p hp hpr hpk J hJ
  refine ⟨a,ha,?_⟩
  intro α hα hα'
  filter_upwards [hh' α hα hα'] with β hβ t ht L hL hL'
  obtain ⟨σ,hσ,h₁⟩ := hβ t ht L hL hL'
  refine ⟨σ,hσ,(h₁ _ (convex_square _ _) (Local.measurableSet_square _ _) Subset.rfl).trans ?_⟩
  exact mul_le_mul_left (ee_mono (add_le_add (add_le_add (pressure_full hn hm
    (zero_lt_one.trans_le ht.1) (zero_le_one.trans hL) hσ.1) le_rfl) le_rfl)) _

end LJ.Exp.Finite.Exact
