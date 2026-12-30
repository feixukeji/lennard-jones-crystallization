import LJExp.Finite.Exact.PeriodCost

/-! # Necessary witness for any excess over the common error budget

All reference terms in the witness use one finite torus. The period
can be chosen before the spacing and the count. There is no constraint
on the container or on the density in this statement.
-/

open Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open Pinned (period H ee ee_mono)

theorem finite_obstruction {m n tp : ℝ} {χ : ℝ → ℝ}
    (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k e A P R q J₀ : ℝ, 0 < k ∧ 0 < e ∧ e ≤ 1/2 ∧ 0 < A ∧ 0 < P ∧
    10 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧ 0 < J₀ ∧ ∃ b : ℕ,
    ∀ {κ : ℝ}, 0 < κ → κ ≤ k → ∀ p : Geometry, R ≤ p.r → p.q ≤ q →
    ∀ η J α K : ℝ, 0 < η → η ≤ e → J₀ ≤ J → 0 < α → 0 < K → 4*K ≤ J →
    ∀ᶠ β : ℝ in atTop, ∀ u D : ℝ, 1 ≤ u → 1 ≤ D →
    D < jointLoss m n tp η β p χ κ α J u →
    ∀ j : ℕ, b ≤ j → u ≤ j+1 → Vibration.rate j ≤ 1/u → H (period j) ≤ 4*(α*β) →
    ∃ t ∈ Ioo 1 tp ∪ stressWindow m n η β J,
      let d := canonical m n β t u
      let σ := torusStress m n χ κ β (period j) t
      let E := D*(β*u^2*bn n u)
      ∃ N : ℕ, (N:ℝ) ≤ P*u^2 ∧ ∃ f : Fiber N, f.Facts d p ∧ f.k < f.l ∧
        E+J*Real.log (2*Real.exp (α*β))*Comparison.strainCost f d p < (A+J)*f.l ∧
        ∃ z ∈ f.sites d p, ∃ M : ℕ, ∃ g : Fin M ≃ f.Survivors d p z,
          (∃ i, Deformation.anchors g i) ∧
          ee (torusPrice d p χ κ σ K j f z + E/2) <
            (⨅ v, f.keptTilt d p χ κ (Subtype.val ∘ g) v) := by
  obtain ⟨k₁,e₁,A,P,R,q,hk₁,he₁,he₁',hA,hP,hR,hq,hq',h₁⟩ := joint_surface_iff hn hm hχ htp
  obtain ⟨k₂,e₂,J₀,hk₂,he₂,_,hJ₀,h₂⟩ := torus_stress hn hm hχ htp
  obtain ⟨k₃,e₃,F,hk₃,he₃,_,hF,b₃,h₃⟩ := Vibration.fB_limit hn hm hχ htp
  obtain ⟨b₂,hb₂⟩ := eventually_atTop.mp (Vibration.period_tendsto.eventually h₂)
  refine ⟨min k₁ (min k₂ k₃),min e₁ (min e₂ e₃),A,P,R,q,J₀,by positivity,by positivity,
    (min_le_left _ _).trans he₁',hA,hP,hR,hq,hq',hJ₀,max b₂ b₃,?_⟩
  intro κ hk hk' p hr hp η J α K hη hη' hJ hα hK hK'
  simp only [le_min_iff] at hk' hη'
  have hJ' := hJ₀.trans_le hJ
  filter_upwards [h₁ hk hk'.1 p hr hp η J α hη hη'.1 hJ' hα,
    eventually_ge_atTop (2*(F+50*K)*P),eventually_gt_atTop 0] with β h hβ' hβ
  intro u D hu hD hd j hj hju hjr hjh
  obtain ⟨hs,hs'⟩ := hb₂ j ((le_max_left _ _).trans hj) hk hk'.2.1 hβ hη hη'.2.1 hJ
  let σ := torusStress m n χ κ β (period j)
  let E := D*(β*u^2*bn n u)
  by_contra hbad
  have good (t) (ht : t ∈ Ioo 1 tp ∪ stressWindow m n η β J)
      (δ : ℝ) (hδ : 0 < δ) :
      let d := canonical m n β t u
      ∀ N : ℕ, (N:ℝ) ≤ P*u^2 → ∀ f : Fiber N, f.Facts d p → f.k < f.l →
        E+δ+J*Real.log (2*Real.exp (α*β))*Comparison.strainCost f d p < (A+J)*f.l →
        ∀ z ∈ f.sites d p, ∀ M : ℕ, ∀ g : Fin M ≃ f.Survivors d p z,
          (∃ i, Deformation.anchors g i) →
          (⨅ v, f.keptTilt d p χ κ (Subtype.val ∘ g) v) ≤
            ee (allowance d p χ κ (Real.exp (α*β)) J (σ t) f z + (E+δ)) := by
    intro d N hN f hf hkl hcost z hz M g hi
    have ht' : t ∈ Icc (1-η) tp := by
      rcases ht with ht|ht
      · exact ⟨by linarith [ht.1],ht.2.le⟩
      exact ⟨ht.1.1,ht.1.2.trans htp.le⟩
    have h₄ := (h₃ hk hk'.2.2 hη hη'.2.2 hβ).2 j ((le_max_right _ _).trans hj) t ht'
    rw [Vibration.fB_eq] at h₄
    have hv := (abs_le.mp h₄).2.trans (mul_le_mul_of_nonneg_left hjr hF.le)
    have hl : (f.l:ℝ) ≤ P*u^2 :=
      (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans_eq f.counts)).trans hN
    have hc := period_cost (n := n) (d := d) (p := p) (f := f) (z := z) (σ := σ t) (χ := χ) (κ := κ)
      hK hK' hP hF hβ hβ' hD hu hl hju hjh hv
    rw [show D/2*(β*u^2*bn n u) = E/2 by unfold E; ring] at hc
    have hh : (⨅ v, f.keptTilt d p χ κ (Subtype.val ∘ g) v) ≤
        ee (torusPrice d p χ κ (σ t) K j f z + E/2) := by
      refine le_of_not_gt fun hgt => hbad ⟨t,ht,N,hN,f,hf,hkl,?_,z,hz,M,g,hi,hgt⟩
      change E + _ < _
      linarith only [hcost,hδ]
    exact hh.trans (ee_mono (hc.trans (add_le_add le_rfl (le_add_of_nonneg_right hδ.le))))
  apply hd.not_ge
  apply (h u D hu (zero_le_one.trans hD)).mpr
  exact ⟨fun t ht δ hδ => ⟨σ t,hs' t ⟨by linarith [ht.1],ht.2.le⟩,
    good t (Or.inl ht) δ hδ⟩,fun δ hδ => ⟨σ,hs,fun t ht => good t (Or.inr ht) δ hδ⟩⟩

end LJ.Exp.Finite.Exact
