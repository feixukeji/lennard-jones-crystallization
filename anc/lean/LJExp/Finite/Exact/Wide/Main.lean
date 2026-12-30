import LJExp.Finite.Exact.Wide.Class
import LJExp.Finite.Exact.Main

/-! # The canonical alternative at a common auxiliary period

For each prescribed strain coefficient, either the three canonical
rates hold together or arbitrarily large periods exhibit a strict
excess in the sum of the two signed intrinsic differences.
-/

open Filter Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary Deformation Atlas Pinned

variable {m n tp : ℝ}

namespace Wide

private lemma short_cap {α β : ℝ} (hα : 0 < α) (hβ : 1 ≤ β) :
    cap α √β ≤ cap α β := by
  have h : √β ≤ β := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  exact Nat.cast_le.mpr (Nat.floor_mono
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hα.le)))

private lemma twice {C d b E : ℝ} (hC : 0 < C) (hd : d ≤ 1) (hb : 0 ≤ b) (he : b ≤ E) :
    C*(E+d*b) ≤ (2*C)*E := by
  have h := (mul_le_of_le_one_left hb hd).trans he
  linarith only [mul_le_mul_of_nonneg_left h hC.le]

private lemma fits {u t : ℝ} {j : ℕ} (hn : 2 < n) (hm : n < m)
    (ht : 0 < t) (htp : t ≤ tp) (hu : 1 ≤ u)
    (h : 80/ell m n tp*u ≤ j+1) : 20*(4*u/ell m n t) ≤ period j := by
  have ha := ell_pos hn hm (ht.trans_le htp)
  have hl := Vibration.ell_lower hn hm ht htp
  have h₁ : 20*(4*u/ell m n t) ≤ 80/ell m n tp*u := by
    rw [show 20*(4*u/ell m n t) = 80/ell m n t*u by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) ha hl)
      (zero_le_one.trans hu)
  refine h₁.trans (h.trans ?_)
  unfold period
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma price_increase {N j : ℕ} {d : Box} {p : Geometry} {χ : ℝ → ℝ}
    {κ σ C K : ℝ} {f : Fiber N} {z : f.Space} (hK : 0 < K) :
    torusPrice d p χ κ σ C j f z + K * Comparison.strainCost f d p * H (period j) ≤
      torusPrice d p χ κ σ (K+C) j f z := by
  have hh := zero_le_one.trans (H_one (period j))
  have hm := Vibration.mass_pos (period j)
  unfold torusPrice
  linarith only [show 0 ≤ K * Vibration.mass (period j) * f.l * H (period j) by positivity]

end Wide

set_option maxHeartbeats 1800000 in
theorem alternative (hn : 2 < n) (hm : n < m) (htp : 1 < tp) {k R ε : ℝ}
    (hk : 0 < k) (hR : 0 < R) (hε : 0 < ε) :
    let χ := fun r => Real.smoothTransition (2-r)
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ r₀ q₀ η₀ K : ℝ, 4 ≤ r₀ → 0 < q₀ → 0 < η₀ → 0 < K →
    ((∃ α C β₀ : ℝ, 0 < α ∧ 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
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
        (u ≤ cap α √β → Y ≤ C*E))) ∨
      (∀ b : ℕ, ∃ j ≥ b, ∃ (β t : ℝ), 0 < β ∧ t ∈ Icc (1-η₀) (tp+1) ∧
        let ℓ := ell m n t
        let W := Wz m n χ κ β
        ∃ L : Atlas.Response, Atlas.Expansion W n ℓ A L ∧ Forces W n ℓ B ∧
        ∃ (p : Geometry) (r S : ℝ), p.q ≤ q₀ ∧ r₀ ≤ r ∧ 1 ≤ S ∧
        20*(4*S/ℓ) ≤ period j ∧
        ∃ (N M : ℕ) (f : Fiber N) (z : f.Space),
        let d := canonical m n β t S
        f.Facts d p ∧ z ∈ f.sites d p ∧ ∃ e : Fin M ≃ f.Survivors d p z,
        (∃ i, anchors e i) ∧
        ∃ s : Labels.Stars (Gap.far (anchors e) (coordinates e) r) p.q (coordinates e),
          K*(Comparison.strainCost f d p)*H (period j) <
          nontorus d χ κ L (period j) s (f.retained (Subtype.val ∘ e)))) := by
  intro χ
  have hχ : IsCutoff χ := standard_cutoff
  have ht₁ : 1 < tp+1 := by linarith
  obtain ⟨k₁,hk₁,h₁⟩ := canonical_rates hn hm hχ htp hk hR hε
  obtain ⟨k₂,e₂,_,_,R₂,q₂,J₀,hk₂,he₂,he₂',_,_,_,hq₂,_,hJ₀,b₂,h₂⟩ :=
    finite_obstruction hn hm hχ ht₁
  obtain ⟨k₃,e₃,hk₃,he₃,_,h₃⟩ := wide_class_bound hn hm hχ ht₁
  refine ⟨min k₁ (min k₂ k₃),by positivity,?_⟩
  intro κ hκ hκ'
  simp only [le_min_iff] at hκ'
  obtain ⟨q₁,hq₁,hq₁',h₄⟩ := h₁ κ hκ hκ'.1
  obtain ⟨R₃,q₃,C,A,B,hR₃,hq₃,_,hC,hA,hB,h₅⟩ := h₃ κ hκ hκ'.2.2
  obtain ⟨b₃,hb₃⟩ := eventually_atTop.mp h₅
  refine ⟨A,B,hA,hB,?_⟩
  intro r₀ q₀ η₀ K hr₀ hq₀ hη₀ hK
  let q := min (min q₁ q₂) (min q₃ q₀)
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨lq₁,lq₂,lq₃,lq₀⟩ : q ≤ q₁ ∧ q ≤ q₂ ∧ q ≤ q₃ ∧ q ≤ q₀ := by
    simpa only [q,le_min_iff,and_assoc] using (le_refl q : q ≤ q)
  obtain ⟨R₁,τ,_,hτ,h₆⟩ := h₄ q hq lq₁
  let r := max R₃ r₀
  have hr : r₀ ≤ r := le_max_right _ _
  have hr' : R₃ ≤ 3*(r+4) := by linarith only [hR₃,show R₃ ≤ r from le_max_left _ _]
  obtain ⟨p,hp,hpq,hpb,_,hpr,hpt⟩ := geometry_exists (r₀ := max (max R₁ R₂) (3*(r+4)))
    (Gen.spacing_pos hn hm) hR hε hκ hq (lq₁.trans hq₁') hq le_rfl one_pos hτ
  obtain ⟨⟨hp₁,hp₂⟩,hp₃⟩ := (show (R₁ ≤ p.r ∧ R₂ ≤ p.r) ∧ 3*(r+4) ≤ p.r by
    simpa only [max_le_iff] using hpr)
  let J := max J₀ (4*(K+C))
  have hJ : 0 < J := hJ₀.trans_le (le_max_left _ _)
  obtain ⟨e₁,α,he₁,_,hα,h₇⟩ := h₆ p hpb (hpq.le.trans lq₁) hp₁ hpt hp.cutoff J hJ
  let η := min (min e₁ e₂) (min e₃ η₀)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨le₁,le₂,le₃,le₀⟩ : η ≤ e₁ ∧ η ≤ e₂ ∧ η ≤ e₃ ∧ η ≤ η₀ := by
    simpa only [η,le_min_iff,and_assoc] using (le_refl η : η ≤ η)
  obtain ⟨D,β₁,hD,hβ₁,h₈⟩ := h₇ η hη le₁ α hα le_rfl
  let loss := fun β => jointLoss m n (tp+1) η β p χ κ α J
  by_cases hsmall : ∀ᶠ β : ℝ in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ cap α β → loss β u ≤ 1
  · obtain ⟨β₂,hβ₂⟩ := eventually_atTop.mp hsmall
    refine Or.inl ⟨α,2*D,max β₁ β₂,hα,by positivity,hβ₁.trans (le_max_left _ _),?_⟩
    intro β hβ
    obtain ⟨hb,hb'⟩ := max_le_iff.mp hβ
    have hb₁ := hβ₁.trans hb
    have hc := one_le_cap hα (one_pos.trans_le hb₁)
    obtain ⟨_,hh,htor,hf⟩ := h₈ β hb
    have bound (u) (hu : 1 ≤ u) (hc' : u ≤ cap α β) :
        D*((1+loss β u)*bn n u) ≤ 2*D*bn n u := by
      rw [add_mul,one_mul]
      exact Wide.twice hD (hβ₂ β hb' u hu hc') (bn_pos n hu).le le_rfl
    refine ⟨?_,?_,?_⟩
    · intro ρ hρ hρ' N hN Λ hΛ u
      have hu : 1 ≤ u := le_min hc (Real.one_le_sqrt.mpr (by exact_mod_cast hN))
      exact (hh ρ hρ hρ' N hN Λ hΛ).trans (bound u hu (min_le_left _ _))
    · intro N hN v w hdet u
      exact (htor N hN v w hdet).trans
        (bound u (le_min hc (le_max_left _ _)) (min_le_left _ _))
    intro t ht S hS Λ hΛm hΛ u hu ℓ E Y
    have hE : bn n u ≤ E := le_add_of_nonneg_right (by positivity)
    have hF := hf t ht S hS Λ hΛm hΛ
    constructor
    · intro hcap
      exact (hF false u hu hcap).trans (Wide.twice hD (hβ₂ β hb' u hu hcap) (bn_pos n hu).le
        (hE.trans (le_add_of_nonneg_right (by positivity))))
    intro hcap
    have hv := hF true u hu hcap
    simp only [error,ite_true,add_zero] at hv
    exact hv.trans (Wide.twice hD (hβ₂ β hb' u hu (hcap.trans (Wide.short_cap hα hb₁)))
      (bn_pos n hu).le hE)
  right
  intro b
  have hobs := h₂ hκ hκ'.2.1 p hp₂ (hpq.le.trans lq₂) η J α (K+C) hη le₂ (le_max_left _ _)
    hα (add_pos hK hC) (le_max_right _ _)
  have hperiod := period_available hα (80/ell m n (tp+1)) (max b (max b₂ b₃))
  obtain ⟨β,hbad,hβ,h₉,j,hj,hH,hsize⟩ := ((not_eventually.mp hsmall).and_eventually
    ((eventually_gt_atTop 0).and (hobs.and hperiod))).exists
  push Not at hbad
  obtain ⟨u,hu,hu',hd⟩ := hbad
  obtain ⟨hdiam,hju,hjr⟩ := hsize u hu hu'
  simp only [max_le_iff] at hj
  obtain ⟨t,ht,N,_,f,hf,_,_,z,hz,M,e,hpin,hgt⟩ :=
    h₉ u 1 hu le_rfl hd j hj.2.1 hju hjr hH
  have ht' : t ∈ Icc (1-η) (tp+1) := by
    rcases ht with ht|ht
    · exact ⟨by linarith [ht.1],ht.2.le⟩
    exact ⟨ht.1.1,ht.1.2.trans ht₁.le⟩
  have ht₀ : 0 < t := by linarith [ht'.1]
  have hj' := Wide.fits hn hm ht₀ ht'.2 hu hdiam
  obtain ⟨L,hx,hw,hclass⟩ := hb₃ j hj.2.2 hβ (t := t) ⟨(sub_le_sub_left le₃ _).trans ht'.1,ht'.2⟩
  have hclean : clean (anchors e) (coordinates e) p.q (r+4) :=
    (show clean (anchors e) (coordinates e) p.q (p.r/3) from clean_at_mean hf hz e).mono
      le_rfl (by linarith only [hp₃])
  obtain ⟨s⟩ := Gap.stars hclean p.ok.test
  refine ⟨j,hj.1,β,t,hβ,⟨(sub_le_sub_left le₀ _).trans ht'.1,ht'.2⟩,L,hx,hw,p,r,u,
    hpq.le.trans lq₀,hr,hu,hj',N,M,f,z,hf,hz,e,hpin,s,?_⟩
  obtain ⟨v,hv⟩ := hclass p (hr'.trans hp₃) (hpq.le.trans lq₃) hu hr' hp₃ hj' hf hz e hpin s
  have hlt := hgt.trans_le ((iInf_le _ v).trans hv)
  apply lt_of_not_ge
  intro hle
  apply hlt.not_ge
  apply ee_mono
  refine (add_le_add le_rfl hle).trans (Wide.price_increase hK |>.trans ?_)
  exact le_add_of_nonneg_right (by have := bn_pos n hu; positivity)

end LJ.Exp.Finite.Exact
