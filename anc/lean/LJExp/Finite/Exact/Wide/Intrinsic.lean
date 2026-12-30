import LJExp.Deformation.Intrinsic.Main

/-! # Intrinsic coercivity up to and across the critical spacing

The harmonic estimate at one already allows an arbitrary mask above
the finite cutoff. Its variation is uniform in that same mask, so the
radius, star tolerance and cutoff can all be kept fixed on the left.
-/

open Filter Set Topology
noncomputable section
namespace LJ.Exp.Finite.Exact
open Deformation Vibration

variable {m n tp : ℝ} {χ : ℝ → ℝ}

lemma Wide.interval {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (1:ℝ), P t) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ t ∈ Icc (1-η) 1, P t := by
  obtain ⟨ε,hε,hs⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨min (ε/2) (1/2),by positivity,min_le_right _ _,fun t ht => hs ?_⟩
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
  linarith [ht.1,min_le_left (ε/2) (1/2)]

theorem wide_intrinsic_gap (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η c C : ℝ, 0 < κ₀ ∧ 0 < η ∧ η ≤ 1/2 ∧ 0 < c ∧ 0 < C ∧
      ∃ R q₀ : ℝ, 4 ≤ R ∧ 0 < q₀ ∧ q₀ ≤ 1/50 ∧ ∃ N : ℕ, 4 ≤ N ∧
      ∀ {κ β t : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < β → t ∈ Set.Icc (1-η) tp →
      ∀ {I : Type} [Fintype I] {y : I → Plane} {K : I → Prop} {q : ℝ}, 0 < q → q ≤ q₀ →
      (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) →
      ∀ (s : Labels.Stars (Gap.far K y R) q y) (bonds : Labels.Flag I → Finset LJ.NZ),
        (∀ z, Vibration.cut N ⊆ bonds z) →
        ∀ u v, Labels.Locked K u → Labels.Locked K v →
        let J := Intrinsic.energy m n χ κ β (ell m n t) s bonds
        c * Intrinsic.gradient s v ≤ J v ∧ J v ≤ C * Intrinsic.gradient s v ∧
        c * Intrinsic.gradient s v ≤ J (u+v) + J (u-v) - 2*J u ∧
        J (u+v) + J (u-v) - 2*J u ≤ C * Intrinsic.gradient s v := by
  obtain ⟨c,R,q₀,hc,hR,hq₀,hq₀',N,hN,h⟩ := Intrinsic.harmonic_lower hn hm tp
  obtain ⟨η,hη,hη',hvar⟩ := Wide.interval (variation_small hn hm one_pos (half_pos hc))
  have ha := ell_pos hn hm (one_pos.trans htp)
  have hA := mul_nonneg (sizeQ_nonneg hn hm (ell m n tp)) (weightSum_nonneg n)
  obtain ⟨k,hk,he⟩ := Intrinsic.approximation hn hm hχ ha (show 0 < c/8 by positivity)
  refine ⟨k,η,c/96,sizeQ m n (ell m n tp)*weightSum n + c,hk,hη,hη',by positivity,
    by positivity,R,q₀,hR,hq₀,hq₀',N,hN,?_⟩
  intro κ β t hκ hκ' hb ht I inst y K q hq hq' hs s bonds hinc u v _ hv J
  have ht₀ : 0 < t := by linarith [ht.1]
  have hl := ell_lower hn hm ht₀ ht.2
  have hg := Intrinsic.gradient_nn s v
  have h₁ : c/2 * Intrinsic.gradient s v ≤ Intrinsic.harmonic m n (ell m n t) s bonds v := by
    rcases le_total 1 t with h₀|h₀
    · exact (mul_le_mul_of_nonneg_right (half_le_self hc.le) hg).trans
        (h t ⟨h₀,ht.2⟩ le_rfl hq hq' hs s bonds hinc v hv)
    have hu := h 1 ⟨le_rfl,htp.le⟩ le_rfl hq hq' hs s bonds hinc v hv
    have hd := (abs_le.mp ((Intrinsic.harmonic_variation hn hm (ell_pos hn hm ht₀)
      (ell_pos hn hm one_pos) s bonds v).trans
        (mul_le_mul_of_nonneg_right (hvar t ⟨ht.1,h₀⟩).2.le hg))).1
    linarith only [hu,hd]
  have h₂ := Intrinsic.harmonic_upper hn hm ha hl s bonds v
  obtain ⟨e₁,e₂⟩ := he hκ hκ' hb hl s bonds u v
  obtain ⟨e₃,e₄⟩ := abs_le.mp e₁
  obtain ⟨e₅,e₆⟩ := abs_le.mp e₂
  dsimp only [J]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,e₃,e₄,e₅,e₆,
    mul_nonneg hc.le hg,mul_nonneg hA hg]

end LJ.Exp.Finite.Exact
