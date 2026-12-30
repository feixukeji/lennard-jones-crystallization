import LJExp.Atlas.Main
import LJExp.Finite.Exact.Wide.Main

/-! # Theorems 1.8 and 1.10 and Corollary 1.9

The canonical and grand canonical conclusions use the same comparison
of the centred integral. In the canonical problem the comparison keeps
the signed area term, including on the expanded side of the equilibrium
spacing. In the pressure argument the density match pays for this term.
-/

open Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp
open Dictionary

namespace Comparison
open Atlas Pinned Deformation

set_option maxHeartbeats 1000000 in
theorem keptUpper : KeptUpper := by
  intro m n hn hm χ hχ tp htp
  obtain ⟨k₁,hk₁,h₁⟩ := Atlas.class_bound hn hm hχ htp
  obtain ⟨k₂,η,hk₂,hη,_,h₂⟩ := intrinsic_error hn hm hχ htp
  obtain ⟨k₃,D,hk₃,hD,h₃⟩ := periods hn hm hχ htp
  refine ⟨min k₁ (min k₂ k₃),by positivity,?_⟩
  intro κ hk hk'
  simp only [le_min_iff] at hk'
  obtain ⟨R₁,q₁,C,A,B,hR₁,hq₁,hq₁',hC,hA,hB,h₄⟩ := h₁ κ hk hk'.1
  obtain ⟨R₂,q₂,J,hR₂,hq₂,_,hJ,h₅⟩ := h₂ κ hk hk'.2.1 A B hA hB
  let q := min q₁ q₂
  let r := max R₁ R₂
  have hq := lt_min hq₁ hq₂
  have hq' : q ≤ 1/50 := (min_le_left _ _).trans (hq₁'.trans (by norm_num))
  refine ⟨q,hq,hq',?_⟩
  intro r₀ τ _ hτ
  obtain ⟨p,hp,hp',hr,hτ',hd⟩ := geometry hn hm hk (R := max r₀ (3*(r+4))) hq hq' hτ
  obtain ⟨hr₀,hr₁⟩ := max_le_iff.mp hr
  have hr' : R₁ ≤ 3*(r+4) := by unfold r; linarith [le_max_left R₁ R₂]
  have hp₁ : p.q ≤ q₁ := hp.le.trans (min_le_left _ _)
  have hp₂ : p.q ≤ q₂ := hp.le.trans (min_le_right _ _)
  let U := finalPrice (C+J) D (population m n tp)
  have hU : 0 < U := finalPrice_pos (add_pos hC hJ) hD (population_pos hn hm htp)
  refine ⟨p,hp',hr₀,hτ',hd,U,1,1,hU,one_pos,le_rfl,one_pos,?_⟩
  intro α hα _
  have htend : Tendsto (fun β : ℝ => Real.exp (α*β)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hα)
  have hj : Tendsto (fun β => period (index (Real.exp (α*β)))) atTop atTop :=
    Vibration.period_tendsto.comp (index_tendsto.comp htend)
  filter_upwards [eventually_gt_atTop 0,htend.eventually h₃,hj.eventually h₄,hj.eventually h₅]
    with β hβ hL hc hg
  intro S N t ht hN f hf
  let d := canonical m n β t S
  let j := period (index S)
  obtain ⟨hS,hw,herr⟩ := hL hk hk'.2.2 hβ ht
  obtain ⟨z,hz,M,⟨e⟩⟩ := pick hf
  by_cases pin : ∃ i, anchors e i
  swap
  · exact empty_price hf hz e pin hU hS χ κ
  obtain ⟨s⟩ := choose_stars hf hz e hr₁
  obtain ⟨σ,hσ,L,hx,hforce,h⟩ := hc hβ ht
  obtain ⟨b,hb⟩ := h p (hr'.trans hr₁) hp₁ hS hr' hr₁ hw hf hz e pin s
  have ht' : t ∈ Icc (1-η) tp := ⟨by linarith [ht.1],ht.2.le⟩
  have he := hg hβ ht' L hx hforce hp₂ (le_max_right R₁ R₂) hS hw hf hz e pin s
  have reg := canonical_regime hn hm hβ ht.1 hS
  have hh := row_price reg ht hN hf hz e hC hD hJ hσ herr b hb
  refine ⟨z,hz,M,e,fun δ hδ => ⟨b,hh.trans (ee_mono ?_)⟩⟩
  exact add_le_add le_rfl ((sub_nonpos.mpr he).trans hδ.le)

end Comparison

/-- The pressure and defect assertions of Theorem 1.8. The expansion
of the pressure is `pressureExpansion` and `uniformPressureExpansion`. -/
theorem exponentialBounds : ExponentialBounds :=
  (Comparison.of_vibration Comparison.keptUpper).1

theorem defectUpper : DefectUpper := exponentialBounds.defects

/-- Corollary 1.9, with constants uniform in the Gibbs state. -/
theorem sixFold : SixFold := exponentialBounds.sixfold

/-- Uniform convergence of the complex correlation on exponentially growing discs. -/
theorem sixFoldUniform (m n : ℝ) (hn : 2 < n) (hm : n < m)
    (μ₁ μ₂ : ℝ) (hμ : Gen.e m n < μ₁) (h12 : μ₁ ≤ μ₂) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ → ∃ d : ℝ, 0 < d ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop,
      ∀ t : ℝ, 1 < t → muT m n t ∈ Icc μ₁ μ₂ →
      ∀ P : Measure Local.Config, IsGibbs m n β (muT m n t) P →
      ∀ y : Plane, ‖y‖ ≤ Real.exp (d*β) →
        ‖(∫ S, Six.product (ell m n t) q (ell m n t • y) 0 S ∂P) - 1‖ < ε :=
  sixFold.uniform m n hn hm μ₁ μ₂ hμ h12

namespace Finite
open Exact Atlas Pinned Deformation

set_option maxHeartbeats 950000 in
theorem canonical_all {m n tp k R ε : ℝ}
    (hn : 2 < n) (hm : n < m) (htp : 1 < tp) (hk : 0 < k) (hR : 0 < R) (hε : 0 < ε) :
    ∃ α C β₀ : ℝ, 0 < α ∧ 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N →
        ∀ Λ : Set Plane, Local.HardBox ρ k N Λ →
        let u := min (cap α β) √N
        canonMean β Λ (N := N) (Gen.energy m n)
          (fun x => (Gen.nDefective (Gen.spacing m n) R ε x:ℝ)/N) ≤ C*bn n u) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ v w : LJ.Low.Site, (LJ.Low.dt v w).natAbs = N →
        let u := min (cap α β) (max 1 (wPer m n v w))
        canonMean β (perDom m n v w) (N := N) (perE m n v w) (perFraction m n R ε v w) ≤
          C*bn n u) ∧
      (∀ t ∈ Icc 1 tp, ∀ S : Finset LJ.Low.Site, S.Nonempty → ∀ Λ : Set Plane, MeasurableSet Λ →
        Local.FrozenBox (ell m n t) S Λ → ∀ u : ℝ, 1 ≤ u →
        let ℓ := ell m n t
        let E := bn n u + u^2*bdry S/S.card
        let Y := canonMean β Λ (N := S.card) (frozenE m n ℓ S) (frozenDef m n ℓ R ε S)
        (u ≤ cap α β → Y ≤ C*(E+hLam ℓ S Λ/S.card)) ∧
        (u ≤ cap α √β → Y ≤ C*E)) := by
  obtain ⟨k₁,hk₁,h₁⟩ := alternative hn hm htp hk hR hε
  obtain ⟨k₂,η,hk₂,hη,_,h₂⟩ := intrinsic_error hn hm standard_cutoff (show 1 < tp+1 by linarith)
  let κ := min k₁ k₂
  have hκ := lt_min hk₁ hk₂
  obtain ⟨A,B,hA,hB,h⟩ := h₁ κ hκ (min_le_left _ _)
  obtain ⟨r₀,q₀,C,hr₀,hq₀,_,hC,h₃⟩ := h₂ κ hκ (min_le_right _ _) A B hA hB
  rcases h r₀ q₀ η C hr₀ hq₀ hη hC with he|he
  · exact he
  obtain ⟨b,hb⟩ := eventually_atTop.mp (Vibration.period_tendsto.eventually h₃)
  obtain ⟨j,hj,β,t,hβ,ht,L,hL,hF,p,r,S,hq,hr,hS,hsize,N,M,f,z,hf,hz,e,pin,s,hbad⟩ := he b
  exact False.elim (hbad.not_ge (hb j hj hβ ht L hL hF hq hr hS hsize hf hz e pin s))

end Finite

theorem finiteHard : FiniteHard := by
  intro m n hn hm k R ε hk hR hε
  obtain ⟨α,C,b,ha,hc,hb,h⟩ := Finite.canonical_all hn hm (by norm_num : (1:ℝ) < 2) hk hR hε
  exact ⟨α,C,b,ha,hc,one_pos.trans_le hb,fun β hβ => (h β hβ).1⟩

theorem finitePeriodic : FinitePeriodic := by
  intro m n hn hm R ε hR hε
  obtain ⟨α,C,b,ha,hc,hb,h⟩ := Finite.canonical_all hn hm (by norm_num : (1:ℝ) < 2) one_pos hR hε
  exact ⟨α,C,b,ha,hc,one_pos.trans_le hb,fun β hβ => (h β hβ).2.1⟩

theorem finiteFrozen : FiniteFrozen := by
  intro m n hn hm tp R ε htp hR hε
  obtain ⟨α,C,b,ha,hc,hb,h⟩ := Finite.canonical_all hn hm htp one_pos hR hε
  exact ⟨α,α,C,b,ha,ha,hc,one_pos.trans_le hb,fun β hβ => (h β hβ).2.2⟩

end LJ.Exp
