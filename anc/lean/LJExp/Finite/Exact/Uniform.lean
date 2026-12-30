import LJExp.Finite.Exact.Obstruction
import LJExp.Finite.Exact.Rates
import LJExp.Consequences

/-! # A single additive error for all three defect fractions

The period, cutoff and dictionary are instantiated here. Any positive
remainder gives a retained class violating the finite-period estimate
by at least half the logarithmic error assigned to that tile.
-/

open Filter Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite
open Dictionary Exact
open Low (Site)
open Pinned (period H ee)

namespace Exact

def remainder (C d b : ℝ) := max (d-(C+1)) 0 * b

private lemma absorb {C d b E : ℝ} (hC : 0 < C) (hb : 0 ≤ b) (he : b ≤ E) :
    C*(E+d*b) ≤ (C*(C+2))*(E+remainder C d b) := by
  have hr : 0 ≤ remainder C d b := mul_nonneg (le_max_right _ _) hb
  have hd : (d-(C+1))*b ≤ remainder C d b := mul_le_mul_of_nonneg_right (le_max_left _ _) hb
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  linarith only [hd,mul_le_mul_of_nonneg_left he (show 0 ≤ C+1 by positivity),
    mul_nonneg (show 0 ≤ C+1 by positivity) hr]

private lemma remainder_le {C d b β : ℝ} (hC : 0 < C) (hd : 0 ≤ d) (hb : 0 < b)
    (hβ : 0 < β) (h : β*b*d ≤ C) :
    0 ≤ remainder C d b ∧ β*remainder C d b ≤ C ∧
    (0 < remainder C d b → β*b < 1 ∧ 1+remainder C d b/b < d) := by
  have hr := max_le (show d-(C+1) ≤ d by linarith) hd
  refine ⟨mul_nonneg (le_max_right _ _) hb.le,?_,?_⟩
  · unfold remainder
    rw [mul_comm _ b,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hr (mul_pos hβ hb).le).trans h
  intro hp
  have h₁ := pos_of_mul_pos_left hp hb.le
  have h₂ : 0 < d-(C+1) := lt_of_not_ge fun h' => h₁.not_ge (max_le h' le_rfl)
  refine ⟨lt_of_not_ge fun h' => ?_,?_⟩
  · linarith only [h,h₂,le_mul_of_one_le_left hd h']
  unfold remainder
  rw [max_eq_left h₂.le,mul_div_cancel_right₀ _ hb.ne']
  linarith

end Exact

set_option maxHeartbeats 850000 in
/-- No auxiliary hypotheses on the cutoff, dictionary or comparison
integrals. `K` is any positive coefficient in the finite torus price.
The error is zero when `β * bn n u ≥ 1`. -/
theorem canonical_uniform {m n tp k R ε : ℝ}
    (hn : 2 < n) (hm : n < m) (htp : 1 < tp) (hk : 0 < k) (hR : 0 < R) (hε : 0 < ε) :
    let χ := fun r => Real.smoothTransition (2-r)
    ∃ (κ : ℝ) (p : Geometry), 0 < κ ∧ ∀ K : ℝ, 0 < K →
    ∃ α C β₀ η J A P C₀ : ℝ, 0 < α ∧ 0 < C ∧ 1 ≤ β₀ ∧ 0 < η ∧ η ≤ 1/2 ∧
      4*K ≤ J ∧ 0 < A ∧ 0 < P ∧ 0 < C₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∃ j : ℕ, H (period j) ≤ 4*(α*β) ∧
      (80/ell m n (tp+1))*cap α β ≤ j+1 ∧ Vibration.rate j ≤ 1/cap α β ∧
      let d := jointLoss m n (tp+1) η β p χ κ α J
      let r := fun u => remainder C₀ (d u) (bn n u)
      (∀ u : ℝ, 1 ≤ u → 0 ≤ r u ∧ β*r u ≤ C ∧
        (0 < r u → β*bn n u < 1)) ∧
      (∀ u : ℝ, 1 ≤ u → u ≤ cap α β → 0 < r u →
        ∃ t ∈ Ioo 1 (tp+1) ∪ stressWindow m n η β J,
        let d := canonical m n β t u
        let σ := torusStress m n χ κ β (period j) t
        let E := β*u^2*(bn n u+r u)
        ∃ N : ℕ, (N:ℝ) ≤ P*u^2 ∧ ∃ f : Fiber N, f.Facts d p ∧ f.k < f.l ∧
          E+J*Real.log (2*Real.exp (α*β))*Comparison.strainCost f d p < (A+J)*f.l ∧
          ∃ z ∈ f.sites d p, ∃ M : ℕ, ∃ g : Fin M ≃ f.Survivors d p z,
            (∃ i, Deformation.anchors g i) ∧
            ee (torusPrice d p χ κ σ K j f z + E/2) <
              (⨅ v, f.keptTilt d p χ κ (Subtype.val ∘ g) v)) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N →
        ∀ Λ : Set Plane, Local.HardBox ρ k N Λ →
        let u := min (cap α β) √N
        canonMean β Λ (N := N) (Gen.energy m n)
          (fun x => (Gen.nDefective (Gen.spacing m n) R ε x:ℝ)/N) ≤ C*(bn n u+r u)) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ v w : Site, (Low.dt v w).natAbs = N →
        let u := min (cap α β) (max 1 (wPer m n v w))
        canonMean β (perDom m n v w) (N := N) (perE m n v w) (perFraction m n R ε v w) ≤
          C*(bn n u+r u)) ∧
      (∀ t ∈ Icc 1 tp, ∀ S : Finset Site, S.Nonempty → ∀ Λ : Set Plane, MeasurableSet Λ →
        Local.FrozenBox (ell m n t) S Λ → ∀ u : ℝ, 1 ≤ u →
        let ℓ := ell m n t
        let E := bn n u + u^2*bdry S/S.card
        let Y := canonMean β Λ (N := S.card) (frozenE m n ℓ S) (frozenDef m n ℓ R ε S)
        (u ≤ cap α β → Y ≤ C*(E+hLam ℓ S Λ/S.card+r u)) ∧
        (u ≤ cap α √β → Y ≤ C*(E+r u))) := by
  intro χ
  have hχ : IsCutoff χ := standard_cutoff
  obtain ⟨k₁,hk₁,h₁⟩ := canonical_rates hn hm hχ htp hk hR hε
  obtain ⟨k₂,e,A,P,R₂,q₂,J₀,hk₂,he,he',hA,hP,_,hq₂,_,hJ₀,b,h₂⟩ :=
    finite_obstruction hn hm hχ (show 1 < tp+1 by linarith)
  let κ := min k₁ k₂
  have hκ : 0 < κ := lt_min hk₁ hk₂
  obtain ⟨q₁,hq₁,hq₁',h₃⟩ := h₁ κ hκ (min_le_left _ _)
  let q := min q₁ q₂
  have hq : 0 < q := lt_min hq₁ hq₂
  obtain ⟨R₁,τ,_,hτ,h₄⟩ := h₃ q hq (min_le_left _ _)
  obtain ⟨p,hp,hpq,hpb,_,hpr,hpt⟩ := geometry_exists (r₀ := max R₁ R₂)
    (Gen.spacing_pos hn hm) hR hε hκ hq ((min_le_left _ _).trans hq₁') hq le_rfl one_pos hτ
  refine ⟨κ,p,hκ,?_⟩
  intro K hK
  let J := max J₀ (4*K)
  have hJ := hJ₀.trans_le (show J₀ ≤ J from le_max_left _ _)
  obtain ⟨e₁,α,he₁,_,hα,h₅⟩ := h₄ p hpb (hpq.le.trans (min_le_left _ _))
    ((le_max_left _ _).trans hpr) hpt hp.cutoff J hJ
  let η := min e₁ e
  have hη := lt_min he₁ he
  obtain ⟨C,β₁,hC,hβ₁,h₆⟩ := h₅ η hη (min_le_left _ _) α hα le_rfl
  have h₇ := h₂ hκ (min_le_right _ _) p ((le_max_right _ _).trans hpr) (hpq.le.trans (min_le_right _ _))
    η J α K hη (min_le_right _ _) (le_max_left _ _) hα hK (le_max_right _ _)
  obtain ⟨β₂,hβ₂⟩ := eventually_atTop.mp (h₇.and (period_available hα (80/ell m n (tp+1)) b))
  refine ⟨α,C*(C+2),max β₁ β₂,η,J,A,P,C,hα,by positivity,hβ₁.trans (le_max_left _ _),hη,
    (min_le_right _ _).trans he',le_max_right _ _,hA,hP,hC,?_⟩
  intro β hβ
  obtain ⟨hb,hb'⟩ := max_le_iff.mp hβ
  have hβ₀ := one_pos.trans_le (hβ₁.trans hb)
  obtain ⟨hobs,j,hj,hjh,hju⟩ := hβ₂ β hb'
  let d := jointLoss m n (tp+1) η β p χ κ α J
  let r := fun u => remainder C (d u) (bn n u)
  obtain ⟨h₈,hh,hper,hf⟩ := h₆ β hb
  have hd (u) (hu : 1 ≤ u) : 0 ≤ r u ∧ β*r u ≤ C ∧
      (0 < r u → β*bn n u < 1 ∧ 1+r u/bn n u < d u) :=
    remainder_le hC (h₈ u hu).1 (bn_pos n hu) hβ₀ (h₈ u hu).2
  have hcap := hju _ (one_le_cap hα hβ₀) le_rfl
  refine ⟨j,hjh,hcap.1,hcap.2.2,?_,?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨h₉,h₁₀,h₁₁⟩ := hd u hu
    exact ⟨h₉,h₁₀.trans (le_mul_of_one_le_right hC.le (by linarith)),fun h => (h₁₁ h).1⟩
  · intro u hu hc hr
    have hne := bn_pos n hu
    have hlt := ((hd u hu).2.2 hr).2
    have h₉ := hobs u _ hu (le_add_of_nonneg_right (div_nonneg hr.le hne.le)) hlt j hj
      (hju u hu hc).2.1 (hju u hu hc).2.2 hjh
    rw [show (1+r u/bn n u)*(β*u^2*bn n u) = β*u^2*(bn n u+r u) by field_simp] at h₉
    exact h₉
  · intro ρ hρ hρ' N hN Λ hΛ u
    have hu : 1 ≤ u := le_min (one_le_cap hα hβ₀) (Real.one_le_sqrt.mpr (by exact_mod_cast hN))
    have h₉ := hh ρ hρ hρ' N hN Λ hΛ
    change _ ≤ C*((1+d u)*bn n u) at h₉
    rw [add_mul,one_mul] at h₉
    exact h₉.trans (absorb hC (bn_pos n hu).le le_rfl)
  · intro N hN v w hdet u
    have hu : 1 ≤ u := le_min (one_le_cap hα hβ₀) (le_max_left _ _)
    have h₉ := hper N hN v w hdet
    change _ ≤ C*((1+d u)*bn n u) at h₉
    rw [add_mul,one_mul] at h₉
    exact h₉.trans (absorb hC (bn_pos n hu).le le_rfl)
  intro t ht S hS Λ hΛm hΛ u hu ℓ E Y
  have h₉ := hf t ht S hS Λ hΛm hΛ
  have hu' : bn n u ≤ E := le_add_of_nonneg_right (by positivity)
  constructor
  · intro hc
    exact (h₉ false u hu hc).trans (absorb hC (bn_pos n hu).le
      (hu'.trans (le_add_of_nonneg_right (by positivity))))
  intro hc
  have h₁₀ := h₉ true u hu hc
  simp only [error,ite_true,add_zero] at h₁₀
  exact h₁₀.trans (absorb hC (bn_pos n hu).le hu')

end LJ.Exp.Finite
