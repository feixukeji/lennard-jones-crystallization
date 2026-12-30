import LJExp.Finite.Exact.Bands

/-! # Exact form of the remaining estimate for a single side length -/

open Set
open scoped ENNReal Classical
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open Pinned (ee ee_mono)

variable {m n tp β L κ α J B : ℝ} {χ : ℝ → ℝ} {p : Geometry}

lemma uniform_le_iff {D : ℝ} (hd : 0 ≤ D) :
    uniformRatio m n tp β L p χ κ B J ≤ ee D ↔
      ∀ t ∈ Ioo 1 tp, ∀ η : ℝ, 0 < η → ∃ σ ∈ Icc 0 J,
        vibrationRatio (canonical m n β t L) p χ κ B J σ ≤ ee (D+η) := by
  have h₁ : 1 ≤ ee D := by simpa only [ee,Real.exp_zero,ENNReal.ofReal_one] using ee_mono hd
  simp only [uniformRatio,max_le_iff,h₁,true_and,iSup_le_iff]
  constructor
  · intro h t ht η hη
    have h₂ : ee D < ee (D+η) :=
      (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (Real.exp_lt_exp.mpr (by linarith))
    obtain ⟨σ,hσ⟩ := iInf_lt_iff.mp ((h t ht).trans_lt h₂)
    obtain ⟨hs,hσ⟩ := iInf_lt_iff.mp hσ
    exact ⟨σ,hs,hσ.le⟩
  intro h t ht
  let X := ⨅ σ ∈ Icc 0 J, vibrationRatio (canonical m n β t L) p χ κ B J σ
  have hx (η : ℝ) (hη : 0 < η) : X ≤ ee (D+η) := by
    obtain ⟨σ,hs,hσ⟩ := h t ht η hη
    exact iInf_le_of_le σ (iInf_le_of_le hs hσ)
  have hf : X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hx 1 one_pos)
  change X ≤ ee D
  rw [ee,← ENNReal.toReal_le_toReal hf ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rcases ENNReal.toReal_nonneg (a := X) |>.eq_or_lt with h₀|h₀
  · exact h₀.symm.le.trans (Real.exp_pos _).le
  rw [← Real.log_le_iff_le_exp h₀]
  refine le_of_forall_pos_le_add fun η hη => ?_
  exact (Real.log_le_iff_le_exp h₀).mpr
    (ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hx η hη))

/-- Exact criterion for the dimensionless loss to be at most `D`.
When `u` is small or when a class uses enough fixed sites or strain,
the zero field already pays for the whole integral. -/
theorem surface_iff (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k₀ A : ℝ, 0 < k₀ ∧ 0 < A ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k₀ →
    ∃ R q : ℝ, 10 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧ ∀ p : Geometry, R ≤ p.r → p.q ≤ q →
    ∀ J α β u D : ℝ, 0 < J → 0 < α → 0 < β → 1 ≤ u → 0 ≤ D →
    let B := Real.exp (α*β)
    let E := D*(β*u^2*bn n u)
    relativeLoss m n tp β p χ κ α J u ≤ D ↔
      ∀ t ∈ Ioo 1 tp, ∀ η : ℝ, 0 < η → ∃ σ ∈ Icc 0 J,
        let d := canonical m n β t u
        ∀ N : ℕ, ∀ c : Fiber N, c.Facts d p →
          E+η+J*Real.log (2*B)*Comparison.strainCost c d p < (A+J)*c.l →
          ∀ z ∈ c.sites d p, ∀ M : ℕ, ∀ e : Fin M ≃ c.Survivors d p z,
            (⨅ b, c.keptTilt d p χ κ (Subtype.val ∘ e) b) ≤
              ee (allowance d p χ κ B J σ c z + (E+η)) := by
  obtain ⟨k₁,A,hk₁,hA,h₁⟩ := residual_price hn hm hχ htp
  obtain ⟨k₂,hk₂,h₂⟩ := finite_ratio hn hm hχ htp
  refine ⟨min k₁ k₂,A,lt_min hk₁ hk₂,hA,?_⟩
  intro κ hκ hκ'
  obtain ⟨R₁,q₁,hR₁,hq₁,hq₁',h₃⟩ := h₁ κ hκ (hκ'.trans (min_le_left _ _))
  obtain ⟨R₂,q₂,_,hq₂,_,h₄⟩ := h₂ κ hκ (hκ'.trans (min_le_right _ _))
  refine ⟨max R₁ R₂,min q₁ q₂,hR₁.trans (le_max_left _ _),lt_min hq₁ hq₂,
    (min_le_left _ _).trans hq₁',?_⟩
  intro p hr hq J α β u D hJ hα hβ hu hD B E
  have hB : 1 ≤ B := Real.one_le_exp (mul_pos hα hβ).le
  have hb := bn_pos n hu
  have hE : 0 ≤ E := by unfold E; positivity
  let X := uniformRatio m n tp β u p χ κ B J
  obtain ⟨C,_,hC⟩ := h₄ p ((le_max_right _ _).trans hr) (hq.trans (min_le_right _ _)) J hJ
  have hf : X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC hβ hu hB).2
  have hx : 0 < X.toReal := ENNReal.toReal_pos (one_pos.trans_le
    (show 1 ≤ X from le_max_left _ _)).ne' hf
  have he : relativeLoss m n tp β p χ κ α J u ≤ D ↔ X ≤ ee E := by
    change Real.log X.toReal / (β*u^2*bn n u) ≤ D ↔ X ≤ ee E
    rw [div_le_iff₀ (by positivity),Real.log_le_iff_le_exp hx,ee,
      ← ENNReal.toReal_le_toReal hf ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [he]
  unfold X
  rw [uniform_le_iff hE]
  constructor
  · intro h t ht η hη
    obtain ⟨σ,hσ,hv⟩ := h t ht η hη
    exact ⟨σ,hσ,fun N c f _ => (ratio_le_iff _ _ _ _ _ _ _ (add_nonneg hE hη.le)).mp hv N c f⟩
  intro h t ht η hη
  obtain ⟨σ,hσ,hv⟩ := h t ht η hη
  refine ⟨σ,hσ,(ratio_le_iff _ _ _ _ _ _ _ (add_nonneg hE hη.le)).mpr ?_⟩
  intro N c f z hz M e
  by_cases hs : E+η+J*Real.log (2*B)*Comparison.strainCost c (canonical m n β t u) p < (A+J)*c.l
  · exact hv N c f hs z hz M e
  have hh := h₃ p ((le_max_left _ _).trans hr) (hq.trans (min_le_left _ _))
    hβ ht hu J hJ σ hσ B hB f hz e
  exact iInf_le_of_le 0 (hh.trans (ee_mono
    (add_le_add le_rfl (sub_le_iff_le_add.mpr (le_of_not_gt hs)))))

end LJ.Exp.Finite.Exact
