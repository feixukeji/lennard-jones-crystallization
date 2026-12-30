import LJExp.Finite.Exact.FrozenCore
import LJExp.Finite.Exact.PeriodicCore
import LJExp.Finite.Exact.Joint

/-!
# Common constants and the residual in the original `Core` predicate

All three comparisons use the same function of the grid size. Its
denominator is the requested logarithmic error for one square.
-/

open MeasureTheory Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open LJ.Low (Site)
open Pinned (ee ee_mono)

def relativeLoss (m n tp β : ℝ) (p : Geometry) (χ : ℝ → ℝ) (κ α J u : ℝ) :=
  Real.log (uniformRatio m n tp β u p χ κ (Real.exp (α*β)) J).toReal / (β*u^2*bn n u)

variable {m n tp k τ θ₀ L κ α J u β : ℝ} {χ : ℝ → ℝ}

private lemma additive_price {V V' : ℝ≥0∞} (hv : 1 ≤ V) (hf : V ≠ ⊤) (hv' : V' ≤ V)
    {z A B C E : ℝ} {N j : ℕ}
    (hA : A ≤ C) (hB : B ≤ C)
    (hb : 0 < β) (hu : 1 ≤ u) (hE : bn n u ≤ E) (hj : (j:ℝ)*u^2 ≤ B*N) :
    ee (z+A*β*N*E) * V'^j ≤
      ee (z+C*(1+Real.log V.toReal/(β*u^2*bn n u)*bn n u/E)*β*N*E) := by
  refine le_trans (mul_le_mul_right (pow_le_pow_left₀ (zero_le (a := V')) hv' j) _) ?_
  have h₁ : 1 ≤ V.toReal := by simpa using ENNReal.toReal_mono hf hv
  have h₂ := Real.log_nonneg h₁
  have h₃ : V = ee (Real.log V.toReal) := by
    rw [ee,Real.exp_log (zero_lt_one.trans_le h₁),ENNReal.ofReal_toReal hf]
  rw [show V^j = ee (j*Real.log V.toReal) by
    exact (congrArg (· ^ j) h₃).trans (ee_pow _ _),← ee_add]
  have hu₀ := zero_lt_one.trans_le hu
  have hb₀ := bn_pos n hu
  have hE₀ := hb₀.trans_le hE
  have h₄ : j*Real.log V.toReal ≤ C*(Real.log V.toReal/(β*u^2*bn n u)*bn n u/E)*β*N*E := by
    have h₅ := hj.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h₅ h₂]
  apply ee_mono
  linarith only [h₄,mul_le_mul_of_nonneg_right hA (show 0 ≤ β*N*E by positivity)]

private lemma simple_price {V V' : ℝ≥0∞} (hv : 1 ≤ V) (hf : V ≠ ⊤) (hv' : V' ≤ V)
    {z A B C : ℝ} {N j : ℕ} (hA : A ≤ C) (hB : B ≤ C)
    (hb : 0 < β) (hu : 1 ≤ u) (hj : (j:ℝ)*u^2 ≤ B*N) :
    ee (z+A*β*N*bn n u) * V'^j ≤ ee (z+C*(1+Real.log V.toReal/(β*u^2*bn n u))*β*N*bn n u) := by
  simpa only [mul_div_cancel_right₀ _ (bn_pos n hu).ne'] using
    additive_price hv hf hv' (z := z) hA hB hb hu (le_refl (bn n u)) hj

private lemma count_le {B : ℝ} (hB : 0 ≤ B) (N : ℕ) (hu : 1 ≤ u) :
    (⌊B*N/u^2⌋₊:ℝ)*u^2 ≤ B*N :=
  (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

end Exact

open Dictionary Exact
open Low (Site)
open Pinned (ee ee_mono)

/-- The three restricted comparisons on the original bands, with one
density-independent coefficient, including both frozen scales. -/
theorem canonical_bands {m n tp k τ θ₀ L : ℝ} {χ : ℝ → ℝ}
    (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp)
    (hk : 0 < k) (hτ : 0 < τ) (hθ : 0 < θ₀) (hL : 0 < L) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ q : ℝ, 0 < q ∧ q ≤ 1/50 ∧ ∀ b : ℝ, 0 < b → b ≤ q →
    ∃ r : ℝ, 10 ≤ r ∧ ∀ p : Geometry, p.τ₀ = b → p.q ≤ q → r ≤ p.r → p.τ ≤ τ/2 →
    p.δ/(1-p.δ) ≤ κ → ∀ J : ℝ, 0 < J →
    ∃ η₀ α₀ C : ℝ, 0 < η₀ ∧ η₀ ≤ 1/2 ∧ 0 < α₀ ∧ α₀ ≤ θ₀ ∧ 0 < C ∧
    ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ β : ℝ in atTop, 1 ≤ β ∧
      let d := jointLoss m n (tp+1) η β p χ κ α J
      let A := fun u => C*(1+d u)
      (∀ u : ℝ, 1 ≤ u → 0 ≤ d u ∧ β*bn n u*d u ≤ C) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N →
       ∀ Λ : Set Plane, Local.HardBox ρ k N Λ →
       ∀ u : ℝ, 1 ≤ u → u ≤ cap α β → u ≤ √N →
         Core β α L (A u) (bn n u)
           (N*Gen.e m n) Λ (N := N) (Gen.energy m n) (wallHex m n τ)) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ v w : Site, (Low.dt v w).natAbs = N →
       ∀ u : ℝ, 1 < u → u ≤ cap α β → u ≤ max 1 (wPer m n v w) →
         Core β α L (A u) (bn n u) (N*Gen.e m n) (perDom m n v w)
           (N := N) (perE m n v w) (torusHex m n τ v w)) ∧
      (∀ t ∈ Icc 1 tp, ∀ S : Finset Site, S.Nonempty → ∀ Λ : Set Plane,
       MeasurableSet Λ → Local.FrozenBox (ell m n t) S Λ →
       ∀ short : Bool, ∀ u : ℝ, 1 ≤ u → u ≤ cap α (power short β) →
         let ℓ := ell m n t
          let E := error short n u ℓ S Λ
          Core β α L (C*(1+d u*bn n u/E)) E (frozenRef m n ℓ S) Λ
           (N := S.card) (frozenE m n ℓ S) (frozenHex ℓ τ S)) := by
  have htp' : 1 < tp+1 := by linarith
  obtain ⟨k₁,hk₁,h₁⟩ := expanded_core_ratio hn hm hχ hk hτ hθ hL
  obtain ⟨k₂,hk₂,h₂⟩ := periodic_core_ratio (τ := τ) hn hm hχ htp' hθ hL
  obtain ⟨k₃,hk₃,h₃⟩ := frozen_core_ratio (τ := τ) hn hm hχ htp hθ hL
  obtain ⟨k₄,e₄,R,q,hk₄,he₄,_,hR,hq,hq',h₄⟩ := joint_finite hn hm hχ htp'
  refine ⟨min k₁ (min k₂ (min k₃ k₄)),by positivity,?_⟩
  intro κ hκ hκ'
  simp only [le_min_iff] at hκ'
  have hv := h₄ hκ hκ'.2.2.2
  refine ⟨min q (1/10000),by positivity,(min_le_left _ _).trans hq',?_⟩
  intro b hb hb'
  replace hb' := hb'.trans (min_le_left _ _)
  obtain ⟨r₁,_,hh⟩ := h₁ κ hκ hκ'.1 b hb (hb'.trans hq')
  obtain ⟨r₂,_,hp⟩ := h₂ κ hκ hκ'.2.1 b hb (hb'.trans hq')
  obtain ⟨r₃,_,hf⟩ := h₃ κ hκ hκ'.2.2.1 b hb (hb'.trans hq')
  refine ⟨max R (max r₁ (max r₂ r₃)),hR.trans (le_max_left _ _),?_⟩
  intro p hpb hpq hr hpt hpk J hJ
  simp only [max_le_iff] at hr
  obtain ⟨e₁,a₁,C₁,he₁,he₁',ha₁,ha₁',hC₁,H⟩ :=
    hh p hpb (hpq.trans (min_le_right _ _)) hr.2.1 hpt hpk J hJ
  have hpt' := hpt.trans (half_le_self hτ.le)
  obtain ⟨a₂,C₂,ha₂,_,hC₂,P⟩ := hp p hpb hr.2.2.1 hpt' hpk J hJ
  obtain ⟨a₃,C₃,ha₃,_,hC₃,F⟩ := hf p hpb hr.2.2.2 hpt' hpk J hJ
  obtain ⟨C₄,hC₄,V⟩ := hv p hr.1 (hpq.trans (min_le_left _ _)) J hJ
  let a := Gen.spacing m n
  let W := √3/2*a^2
  have hW : 0 ≤ W := by unfold W; positivity
  let C := C₁+C₂+C₃+C₄+(k+10)^2+40^2*W
  have hC : 0 < C := by unfold C; positivity
  have hC' : C₁ ≤ C ∧ C₂ ≤ C ∧ C₃ ≤ C ∧ C₄ ≤ C ∧ (k+10)^2 ≤ C ∧ 40^2*W ≤ C ∧ W ≤ C := by
    unfold C
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith [sq_nonneg (k+10)]
  obtain ⟨hc₁,hc₂,hc₃,hc₄,hch,hcp,hcf⟩ := hC'
  refine ⟨min e₁ e₄,min a₁ (min a₂ a₃),C,lt_min he₁ he₄,(min_le_left _ _).trans he₁',
    by positivity,(min_le_left _ _).trans ha₁',hC,?_⟩
  intro η hη hη' α hα hα'
  simp only [le_min_iff] at hα'
  filter_upwards [H η hη (hη'.trans (min_le_left _ _)) α hα hα'.1,
    P α hα hα'.2.1,F α hα hα'.2.2,eventually_ge_atTop 1]
    with β hh' hp' hf' hβ
  have hb₀ := zero_lt_one.trans_le hβ
  let U := fun u => jointRatio m n (tp+1) η β u p χ κ (Real.exp (α*β)) J
  have hu₁ (u) : 1 ≤ U u := one_le_joint
  have hu₂ {u} (hu : 1 ≤ u) : U u ≤ ee (C₄*u^2) :=
    (V hη (hη'.trans (min_le_right _ _)) hb₀ hu (Real.one_le_exp (mul_pos hα hb₀).le)).2
  have hu₃ {u} (hu : 1 ≤ u) : U u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hu₂ hu)
  refine ⟨hβ,?_⟩
  intro d A
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu
    have h₅ : 1 ≤ (U u).toReal := by simpa using ENNReal.toReal_mono (hu₃ hu) (hu₁ u)
    have h₆ := Real.log_le_log (zero_lt_one.trans_le h₅)
      (ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hu₂ hu))
    rw [Real.log_exp] at h₆
    have he := bn_pos n hu
    have hu₀ := zero_lt_one.trans_le hu
    change 0 ≤ Real.log (U u).toReal/(β*u^2*bn n u) ∧
      β*bn n u*(Real.log (U u).toReal/(β*u^2*bn n u)) ≤ C
    refine ⟨div_nonneg (Real.log_nonneg h₅) (by positivity),?_⟩
    rw [show β*bn n u*(Real.log (U u).toReal/(β*u^2*bn n u)) =
        Real.log (U u).toReal/u^2 by field_simp,div_le_iff₀ (by positivity)]
    exact h₆.trans (mul_le_mul_of_nonneg_right hc₄ (sq_nonneg _))
  · intro ρ hρ hd N hN Λ hΛ u hu hc hw
    exact (hh' ρ hρ hd N hN Λ hΛ u hu hc hw).trans
      (simple_price (hu₁ u) (hu₃ hu) (le_max_right _ _) hc₁ hch hb₀ hu
        (count_le (sq_nonneg _) N hu))
  · intro N hN v w hd u hu hc hw
    exact (hp' N hN v w hd u hu hc hw).trans
      (simple_price (hu₁ u) (hu₃ hu.le) (le_max_left _ _) hc₂ hcp hb₀ hu.le
        (count_le (by positivity) N hu.le))
  intro t ht S hS Λ hΛm hΛ short u hu hc
  have hℓ := ell_pos hn hm (zero_lt_one.trans_le ht.1)
  have h₅ : √3/2*ell m n t^2 ≤ W :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ.le (ell_le hn hm ht.1) _) (by positivity)
  have h₆ : (copies (ell m n t) u S:ℝ)*u^2 ≤ W*S.card := by
    rw [copies,mul_comm (S.card:ℝ)]
    exact (count_le (by positivity : 0 ≤ √3/2*ell m n t^2) S.card hu).trans
      (mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg _))
  have h₇ : bn n u ≤ error short n u (ell m n t) S Λ := by
    unfold error
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by split <;> positivity))
  exact (hf' t ht S hS Λ hΛm hΛ short u hu hc).trans
    (additive_price (hu₁ u) (hu₃ hu) (le_max_left _ _) hc₃ hcf hb₀ hu h₇ h₆)

end LJ.Exp.Finite
