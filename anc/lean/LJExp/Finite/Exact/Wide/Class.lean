import LJExp.Finite.Exact.Wide.Compare
import LJExp.Finite.Exact.PeriodCost
import LJExp.Atlas.Class

/-! # A common finite-period class bound on the closed spacing interval

The response is evaluated on the very same torus as the free energy.
The mass cost and both errors proportional to the strain are included
in `torusPrice`. The two differences in `nontorus` keep their signs.
-/

open Filter Set MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary Deformation Atlas Pinned
open LJ.Exp.Vibration (compression mass_pos)
open LJ.Exp.Comparison (keptArea strainCost)

variable {m n tp : ℝ} {χ : ℝ → ℝ}

namespace Wide

private theorem laws (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k η b c : ℝ, 0 < k ∧ 0 < η ∧ η ≤ 1/2 ∧ 0 < b ∧ 0 < c ∧
      ∀ᶠ j : ℕ in atTop, ∀ {κ β t : ℝ}, 0 < κ → κ ≤ k → 0 < β → t ∈ Icc (1-η) tp →
      let ℓ := ell m n t
      let T := Vibration.energy m n χ κ β ℓ (period j)
      Moments T (b*H (period j)) ∧ Integrable (compression m n χ κ β ℓ) (Pinned.density T) ∧
        Atlas.pressure m n χ κ β ℓ (period j) ∈ Icc 0 c := by
  obtain ⟨k₁,e₁,c,hk₁,he₁,he₁',hc,h₁⟩ := Vibration.torus_response hn hm hχ htp
  obtain ⟨k₂,e₂,b,_,hk₂,hk₈,he₂,_,hb,_,h₂⟩ := Vibration.torus_strong hn hm hχ htp
  obtain ⟨k₃,e₃,_,_,hk₃,_,he₃,_,hb',_,h₃⟩ := Vibration.torus_coercive hn hm hχ htp
  let e := min e₁ (min e₂ e₃)
  have he : e ≤ 1/2 := (min_le_left _ _).trans he₁'
  refine ⟨min k₁ (min k₂ k₃),e,factor b,c,by positivity,by unfold e; positivity,
    he,factor_pos hb,hc,?_⟩
  filter_upwards [Vibration.period_tendsto.eventually h₁,Vibration.period_tendsto.eventually h₂,
    Vibration.period_tendsto.eventually h₃] with j h₄ h₅ h₆
  intro κ β t hk hk' hβ ht ℓ T
  simp only [le_min_iff] at hk'
  have ht₀ : 0 < t := by linarith [ht.1]
  have sub {η} (h : e ≤ η) : t ∈ Icc (1-η) tp := ⟨(sub_le_sub_left h _).trans ht.1,ht.2⟩
  obtain ⟨hi,_,eq,hu⟩ := h₄ hk hk'.1 hβ (sub (min_le_left _ _))
  rw [eq] at hu
  refine ⟨?_,hi,hu⟩
  have ht₂ := sub (show e ≤ e₂ from (min_le_right _ _).trans (min_le_left _ _))
  have ht₃ := sub (show e ≤ e₃ from (min_le_right _ _).trans (min_le_right _ _))
  rw [← moment_eq]
  exact torus_moments hb (fun x w => (h₅ hk hk'.2.1 hβ ht₂ x w).1)
    (Vibration.continuous_Kper m n hχ hk (hk'.2.1.trans hk₈) hβ (ell_pos hn hm ht₀) (period j))
    (fun x => (mul_nonneg hb'.le (Vibration.gradSq_nonneg x)).trans (h₆ hk hk'.2.2 hβ ht₃ x).1)

private lemma collect {v g w p a σ S k D H r C J b l t U : ℝ}
    (hg : g ≤ v-w+C*k*r) (hp : p ≤ σ*a+J*S*H)
    (hr : r ≤ logFactor*H) (hr₀ : 0 ≤ r)
    (hk : k ≤ 2*S) (hS : 0 ≤ S) (hC : 0 < C) (hb : 0 < b)
    (ht : 0 ≤ t) (hl : 0 ≤ l) (hH : 0 ≤ H)
    (h₁ : J+2*C*logFactor ≤ U) (h₂ : variance b logFactor ≤ U) :
    g + variance b r*t*l ≤ D + σ*a + U*(S+t*l)*H + ((v-D)+(-w-p)) := by
  have hk' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hC.le) hr₀).trans
    (mul_le_mul_of_nonneg_left hr (show 0 ≤ C*(2*S) by positivity))
  have hv : variance b r ≤ variance b logFactor*H := by
    unfold variance
    exact le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 4))
        hb.le) (by positivity)) (le_of_eq (by ring))
  have hv' := hv.trans (mul_le_mul_of_nonneg_right h₂ hH)
  linarith only [hg,hp,hk',mul_le_mul_of_nonneg_right h₁ (mul_nonneg hS hH),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv' ht) hl]

end Wide

set_option maxHeartbeats 1400000 in
theorem wide_class_bound (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k η : ℝ, 0 < k ∧ 0 < η ∧ η ≤ 1/2 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∃ R q₀ C A B : ℝ, 10 ≤ R ∧ 0 < q₀ ∧ q₀ ≤ 1/10000 ∧
      0 < C ∧ 0 < A ∧ 0 < B ∧ ∀ᶠ j : ℕ in atTop,
      ∀ {β t : ℝ}, 0 < β → t ∈ Icc (1-η) tp →
      let ℓ := ell m n t
      let W := Wz m n χ κ β
      ∃ L : Atlas.Response, Atlas.Expansion W n ℓ A L ∧ Forces W n ℓ B ∧
      ∀ p : Geometry, R ≤ p.r → p.q ≤ q₀ →
      ∀ {S r : ℝ}, 1 ≤ S → R ≤ 3*(r+4) → 3*(r+4) ≤ p.r →
      20*(4*S/ℓ) ≤ period j →
      ∀ {N M : ℕ} {f : Fiber N} {z : f.Space},
      let d := canonical m n β t S
      f.Facts d p → z ∈ f.sites d p → ∀ e : Fin M ≃ f.Survivors d p z,
      (∃ i, anchors e i) →
      ∀ s : Labels.Stars (Gap.far (anchors e) (coordinates e) r) p.q (coordinates e),
      let T := f.retained (Subtype.val ∘ e)
      ∃ b, f.keptTilt d p χ κ (Subtype.val ∘ e) b ≤
        ee (torusPrice d p χ κ (torusStress m n χ κ β (period j) t) C j f z +
          nontorus d χ κ L (period j) s T) := by
  obtain ⟨k₁,e₁,hk₁,he₁,he₁',h₁⟩ := Wide.compare_uniform hn hm hχ htp
  obtain ⟨k₂,e₂,a,R₂,q₂,hk₂,he₂,_,ha,hR₂,hq₂,_,h₂⟩ := Wide.mass_remove hn hm hχ htp
  obtain ⟨k₃,e₃,b,c,hk₃,he₃,_,hb,hc,h₃⟩ := Wide.laws hn hm hχ htp
  let η := min e₁ (min e₂ e₃)
  have he : η ≤ 1/2 := (min_le_left _ _).trans he₁'
  have ht₀ : 0 < 1-η := by linarith
  refine ⟨min k₁ (min k₂ k₃),η,by positivity,by unfold η; positivity,he,?_⟩
  intro κ hκ hκ'
  simp only [le_min_iff] at hκ'
  obtain ⟨R₁,q₁,C,A,B,hR₁,hq₁,hq₁',hC,hA,hB,h₄⟩ := h₁ κ hκ hκ'.1
  let J := referenceCost A B (ell m n (1-η)) n b c
  let U := max (J+2*C*logFactor) (variance a logFactor)
  have hU : 0 < U := (variance_pos ha logFactor_pos).trans_le (le_max_right _ _)
  refine ⟨max (3*(R₁+4)) R₂,min q₁ q₂,U,A,B,hR₂.trans (le_max_right _ _),
    lt_min hq₁ hq₂,(min_le_left _ _).trans hq₁',hU,hA,hB,?_⟩
  filter_upwards [h₃,Vibration.period_tendsto.eventually h₄] with j h₅ h₆
  intro β t hβ ht ℓ W
  have sub {δ} (h : η ≤ δ) : t ∈ Icc (1-δ) tp := ⟨(sub_le_sub_left h _).trans ht.1,ht.2⟩
  have ht₂ := sub (show η ≤ e₂ from (min_le_right _ _).trans (min_le_left _ _))
  have ht₃ := sub (show η ≤ e₃ from (min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨L,hx,hf,h₇⟩ := h₆ hβ (sub (min_le_left _ _))
  obtain ⟨hmo,hi,hs⟩ := h₅ hκ hκ'.2.2 hβ ht₃
  refine ⟨L,hx,hf,?_⟩
  intro p hpr hpq S r hS hr hr' hj N M f z d h hz e hpin s T
  have hq : 0 < p.q := by linarith [p.ok.tol,p.ok.pos,p.positive]
  have hr₁ : R₁ ≤ r := by linarith only [(max_le_iff.mp hr).1]
  have hl : 0 < ℓ := ell_pos hn hm (ht₀.trans_le ht.1)
  have hd : 0 ≤ 4*S/ℓ := by positivity
  let y := coordinates e
  let K := anchors e
  let Y := f.Y d p ∘ (Subtype.val ∘ e)
  have hclean : clean K y p.q r :=
    (show clean K y p.q (p.r/3) from clean_at_mean h hz e).mono le_rfl (by linarith)
  have hu := half_pos (mass_pos (period j))
  have hg := h₇ (Y := Y) (K := K) hq (le_min_iff.mp hpq).1 hr₁ hd hu
    (kept_separation h hz e) hclean (Wide.diameter (d := d) hl h e) hj hpin s
    (retainedIndex hz e) T (free_range hz e) (retained_free hz e) (locked e)
  obtain ⟨v,hv⟩ := h₂ hκ hκ'.2.1 p (max_le_iff.mp hpr).2 (le_min_iff.mp hpq).2 hβ ht₂ hS hu h hz e s
  have he₀ := positive_prediction (d := d) hn hl (Vibration.ell_lower hn hm ht₀ ht.1)
    h hz e s (free_active (by linarith)) hA.le hB.le hb.le hc.le hx hf hmo hi hs
  have hS₀ : 0 ≤ strainCost f d p := add_nonneg (Nat.cast_nonneg _) (Labels.strain_nonneg _ _)
  have h₈ : (Labels.kCount K:ℝ) + Labels.strain p.q y ≤ 2*strainCost f d p :=
    (add_le_add (Nat.cast_le.mpr (Atlas.counts hz e).1) le_rfl).trans (kept_strain h hz e)
  have hj' : 4*S/ℓ ≤ period j := by linarith
  refine ⟨v,hv.trans (ee_mono ?_)⟩
  exact Wide.collect (D := f.l*Vibration.free m n χ κ β ℓ (period j)) (U := U) hg he₀
    (logScale_le hd hj') (logScale_pos hd).le h₈ hS₀ hC ha hu.le (Nat.cast_nonneg _)
    (zero_le_one.trans (H_one _)) (le_max_left _ _) (le_max_right _ _)

end LJ.Exp.Finite.Exact
