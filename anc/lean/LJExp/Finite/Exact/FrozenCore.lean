import LJExp.Finite.Exact.Balance

/-! # Both frozen estimates up to the local vibration factor

The field is common to every square of a cut. All bulk terms cancel,
including the contribution of stress at the ground-state spacing.
Only full interior squares contribute a vibration factor.
-/

open Filter Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site)
open LowStatement (partition)
open Dictionary
open Pinned (ee ee_mono)

variable {m n t tp β u σ κ J L τ θ₀ : ℝ} {χ : ℝ → ℝ}

private lemma collect {N b E z f Q g P A B C D W a ℓ θ : ℝ}
    (hN : 0 < N) (hb : 1 ≤ β) (hu : 1 ≤ u) (hn : 0 ≤ bn n u)
    (hE : bn n u ≤ E) (hbd : u^2*b ≤ N*E)
    (hA : 0 < A) (hC : 0 < C) (hD : 0 < D) (hW : 0 < W)
    (hθ : θ ≤ 1) (hl : 0 < ℓ) (hle : ℓ ≤ a)
    (hz : N*f-B*β*N*E ≤ z)
    (hp : Q ≤ g*N + P*β*N*bn n u) (hP : 0 < P) :
    C*β*u^2*b + Q ≤
      ((g-f-2/u-β*(D*bn n u))*N - β*(A*W+16*θ*ℓ)*N*bn n u) +
      (z+(C+P+B+D+A*W+16*a+2)*β*N*E) := by
  have hβ := zero_lt_one.trans_le hb
  have ha := hl.trans_le hle
  have h₁ := mul_le_mul_of_nonneg_left hE
    (show 0 ≤ (P+D+A*W+16*a+2)*β*N by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hbd (mul_pos hC hβ).le
  have h₃ := mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left hl.le hθ).trans hle) (show 0 ≤ β*N*bn n u by positivity)
  have h₄ := mul_le_mul_of_nonneg_left
    ((inv_le_bn n hu).trans (le_mul_of_one_le_left hn hb)) hN.le
  rw [show 2/u = 2*(1/u) by ring]
  linarith only [h₁,h₂,h₃,h₄,hz,hp]

/-- Right side of `Finite.Core` with one explicit factor, raised to at
most the area divided by the grid-square area. Valid also for `t = 1`,
zero complete squares, and domains with all cells incomplete. -/
theorem frozen_core_ratio (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp)
    (hθ : 0 < θ₀) (hL : 0 < L) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ b : ℝ, 0 < b → b ≤ 1/50 → ∃ r : ℝ, 10 ≤ r ∧
    ∀ p : Geometry, p.τ₀ = b → r ≤ p.r → p.τ ≤ τ → p.δ/(1-p.δ) ≤ κ →
    ∀ J : ℝ, 0 < J → ∃ α₀ C : ℝ, 0 < α₀ ∧ α₀ ≤ θ₀ ∧ 0 < C ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ β : ℝ in atTop, ∀ t ∈ Icc 1 tp, ∀ S : Finset Site, S.Nonempty →
    ∀ Λ : Set Plane, MeasurableSet Λ → Local.FrozenBox (ell m n t) S Λ →
    ∀ short : Bool, ∀ u : ℝ, 1 ≤ u → u ≤ cap α (power short β) →
      let ℓ := ell m n t
      let E := error short n u ℓ S Λ
      let U := frozenE m n ℓ S (N := S.card)
      let H := frozenHex ℓ τ S (N := S.card)
      rewardOn β α Λ U H (band β (frozenRef m n ℓ S) L E U H) ≤
        ee (Real.log (partition β Λ U) + C*β*S.card*E) *
          (uniformRatio m n (tp+1) β u p χ κ (Real.exp (α*β)) J)^copies ℓ u S := by
  let a := ell m n tp
  have ha : 0 < a := ell_pos hn hm (zero_lt_one.trans htp)
  have ha' := Gen.spacing_pos hn hm
  obtain ⟨k₁,B,hk₁,hB,h₁⟩ := frozen_trial_lower hn hm hχ htp
  obtain ⟨k₂,hk₂,h₂⟩ := closed_reward hn hm hχ (show 1 < tp+1 by linarith)
  obtain ⟨k₃,η,F,hk₃,hη,_,hF,h₃⟩ := Reference.bounded hn hm hχ htp
  obtain ⟨A,T,hA,hT,h₄⟩ := frozen_band_cut hn hm ha
  refine ⟨min k₁ (min k₂ k₃),by positivity,?_⟩
  intro κ hκ hκ' b hb hb'
  simp only [le_min_iff] at hκ'
  obtain ⟨a₁,b₁,ha₁,hb₁,hlow⟩ := h₁ κ hκ hκ'.1
  obtain ⟨r,hr,hs⟩ := h₂ κ hκ hκ'.2.1 b hb hb'
  refine ⟨r,hr,?_⟩
  intro p hp hpr hpt hpk J hJ
  obtain ⟨a₂,ha₂,hup⟩ := hs p hp hpr hpk J hJ
  obtain ⟨C,D,hC,hD,hprod⟩ := frozen_product hn hm ha (muT m n tp + J + F + 1)
  obtain ⟨P,hP,hpress⟩ := pressure_budget hn hm htp hJ
  let Z := C+P+B+D+A*(L+T)+16*Gen.spacing m n+2
  refine ⟨min θ₀ (min 1 (min a₁ a₂)),Z,by positivity,min_le_left _ _,by unfold Z; positivity,?_⟩
  intro α hα hα'
  simp only [le_min_iff] at hα'
  filter_upwards [hup α hα hα'.2.2.2,eventually_ge_atTop b₁] with
    β h₅ hβ t htr S hS Λ hΛm hΛ short u hu hu' ℓ E U H
  have hβ' := hb₁.trans hβ
  have hb₀ := zero_lt_one.trans_le hβ'
  have ht₀ := zero_lt_one.trans_le htr.1
  have hl : a ≤ ℓ := Vibration.ell_lower hn hm ht₀ htr.2
  have hl' := ell_le hn hm htr.1
  have hn' : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hc := power_cap hα hα'.2.2.1 hβ' short
  have hZ := Real.log_le_log (Real.exp_pos _)
    (hlow β hβ t htr S hS Λ hΛm hΛ short u hu (hu'.trans hc.1))
  rw [Real.log_exp] at hZ
  obtain ⟨σ,hσ,hR⟩ := h₅ t ⟨htr.1,by linarith [htr.2]⟩ u hu (hu'.trans hc.2)
  let μ := field m n χ κ β t u σ
  let w := μ-β*(D*bn n u)
  have hμ := field_upper hn hm hβ' hu htr hJ hF hσ.2 (h₃ hκ hκ'.2.2 hb₀
    (show t ∈ Icc (1-η) tp from ⟨by linarith [htr.1],htr.2⟩))
  have hi := h₄ hl hl' hS hΛm hΛ hβ' hα.le hu p.τ w L E hL
  have hj := hprod htr.1 hl hΛm hΛ hu hβ' hα.le hα'.2.1 hμ p.τ
  have hx := (hi.trans hj).trans (mul_le_mul_right (pow_le_pow_left' hR (copies ℓ u S)) _)
  rw [mul_pow,ee_pow,← mul_assoc,← ee_add] at hx
  refine (band_mono hb₀ hα hpt L E S Λ).trans ?_
  let q := w*S.card-β*(A*(L+T)+16*α*ℓ)*S.card*bn n u
  apply (ENNReal.mul_le_mul_iff_right (show ee q ≠ 0 from
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc,← ee_add]
  refine hx.trans (mul_le_mul_left (ee_mono ?_) _)
  have hbp := bn_pos n hu
  have he : bn n u + u^2*bdry S/S.card ≤ E := by
    unfold E error
    exact le_add_of_nonneg_right (by split <;> positivity)
  have he' : bn n u ≤ E := (le_add_of_nonneg_right (by positivity)).trans he
  have hbd : u^2*bdry S ≤ S.card*E := by
    rw [mul_comm (S.card:ℝ)]
    exact (div_le_iff₀ hn').mp ((le_add_of_nonneg_left hbp.le).trans he)
  have hp' := hpress t htr β hβ' σ hσ u hu S.card (copies ℓ u S) hn'.le (by positivity)
    (copies_area hn hm ht₀ (zero_lt_one.trans_le hu) S)
  exact collect hn' hβ' hu hbp.le he' hbd hA hC hD (add_pos hL hT) hα'.2.1
    (ha.trans_le hl) hl' hZ hp' hP

end LJ.Exp.Finite.Exact
