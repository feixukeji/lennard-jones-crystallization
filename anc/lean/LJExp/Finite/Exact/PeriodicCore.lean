import LJExp.Finite.Exact.PeriodicProduct
import LJExp.Finite.Exact.Periodic

/-! # Periodic core up to the free-square vibration ratio -/

open MeasureTheory Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site)
open LowStatement (partition)
open Dictionary
open Pinned (ee ee_mono)

variable {m n τ tp L θ₀ : ℝ} {χ : ℝ → ℝ}

/-- Arbitrary input basis. `1 < u` is automatic in `PeriodicCore` as
soon as `β ≥ 1`, by `bn_one`. No smallness of the energy band is used. -/
theorem periodic_core_ratio (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp)
    (hθ : 0 < θ₀) (hL : 0 < L) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ b : ℝ, 0 < b → b ≤ 1/50 → ∃ r : ℝ, 10 ≤ r ∧
    ∀ p : Geometry, p.τ₀ = b → r ≤ p.r → p.τ ≤ τ → p.δ/(1-p.δ) ≤ κ →
    ∀ J : ℝ, 0 < J → ∃ α₀ C : ℝ, 0 < α₀ ∧ α₀ ≤ θ₀ ∧ 0 < C ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ β : ℝ in atTop, ∀ N : ℕ, 1 ≤ N → ∀ b₁ b₂ : Site, (Low.dt b₁ b₂).natAbs = N →
    ∀ u : ℝ, 1 < u → u ≤ cap α β → u ≤ max 1 (wPer m n b₁ b₂) →
      let E := bn n u
      let U := perE m n b₁ b₂ (N := N)
      let H := torusHex m n τ b₁ b₂ (N := N)
      let Λ := perDom m n b₁ b₂
      rewardOn β α Λ U H (band β (N*Gen.e m n) L E U H) ≤
        ee (Real.log (partition β Λ U) + C*β*N*E) *
          (uniformRatio m n tp β u p χ κ (Real.exp (α*β)) J)^periodCount (Gen.spacing m n) u N := by
  let a := Gen.spacing m n
  have ha : 0 < a := Gen.spacing_pos hn hm
  let K := 40^2*(√3/2*a^2)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨k₁,B,hk₁,hB,h₁⟩ := periodic_trial_lower hn hm hχ htp
  obtain ⟨k₂,hk₂,h₂⟩ := convex_product hn hm hχ htp
  obtain ⟨A,D,hA,hD,h₃⟩ := periodic_band_cut hn hm
  refine ⟨min k₁ k₂,lt_min hk₁ hk₂,?_⟩
  intro κ hκ hκ' b hb hb'
  obtain ⟨a₁,b₁,ha₁,hb₁,hlow⟩ := h₁ κ hκ (hκ'.trans (min_le_left _ _))
  obtain ⟨r,hr,hs⟩ := h₂ κ hκ (hκ'.trans (min_le_right _ _)) b hb hb'
  refine ⟨r,hr,?_⟩
  intro p hp hpr hpt hpk J hJ
  obtain ⟨a₂,ha₂,hup⟩ := hs p hp hpr hpk J hJ
  let C := B+A*(L+D)+80*a+(2*K+2)
  refine ⟨min θ₀ (min 1 (min a₁ a₂)),C,by positivity,min_le_left _ _,by unfold C; positivity,?_⟩
  intro α hα hα'
  simp only [le_min_iff] at hα'
  filter_upwards [hup α hα hα'.2.2.2,eventually_ge_atTop b₁] with
    β h₄ hβ N hN v w hdet u hu hu' hw E U H Λ
  have hb₀ := hb₁.trans hβ
  have hb' := zero_lt_one.trans_le hb₀
  have hc := power_cap hα hα'.2.2.1 hb₀ false
  have hZ := Real.log_le_log (Real.exp_pos _)
    (hlow β hβ N hN v w hdet u hu.le (hu'.trans hc.1) hw)
  rw [Real.log_exp] at hZ
  obtain ⟨σ,_,h₅⟩ := h₄ u hu.le (hu'.trans hc.2)
  let μ := σ - Comparison.siteFree m n χ κ β 1 - 2/u
  have hd' : Low.dt v w ≠ 0 := by omega
  have hu₀ := zero_lt_one.trans hu
  obtain ⟨g,h,hd,he,hl⟩ := reduce_periods ha hd' hu₀ ((le_max_iff.mp hw).resolve_left hu.not_ge)
  have hidx : (periods g h).index = N := by rw [he,periods_index hd',hdet]
  have hi := h₃ hN hd he hd' hu.le hb₀ hα.le hl p.τ μ L E hL
  have hH : ∀ x : Fin N → Plane, H x ≤ torusHex m n p.τ v w x :=
    fun x => hex_antitone (Gen.resc a (lift m n v w x)) (fun i => (i,0)) hpt
  refine (reward_band_mono hb' hα hH _ _ _ _).trans ?_
  let q := μ*N-β*(A*(L+D)+80*α*a)*N*bn n u
  apply (ENNReal.mul_le_mul_iff_right (show ee q ≠ 0 from
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc,← ee_add]
  refine hi.trans (iSup_le fun s => iSup_le fun hs => ?_)
  have hv := cell_volume ha hd s
  rw [hidx] at hv
  have hv' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv.le
  have hcov := cell_cover ha hd hu₀ hs hl
  rw [hidx] at hcov
  have hj := h₅ _ (convex_cell _ _ _ _) (cell_fund ha hd s).meas hv' _ hcov
  have he' : rT m n 1 * (volume (cell a g h s)).toReal = N := by
    rw [hv,ENNReal.toReal_ofReal (by positivity),rT,show ell m n 1 = a by simp [ell,a]]
    field_simp
  rw [he'] at hj
  refine hj.trans (mul_le_mul_left (ee_mono ?_) _)
  have h₆ := mul_le_mul_of_nonneg_right hα'.2.1
    (show 0 ≤ 80*a*β*N*bn n u by have := bn_pos n hu.le; positivity)
  change σ*N + (⌊K*N/u^2⌋₊:ℝ)*(u+1) ≤ _
  unfold q μ E U C Λ
  linarith only [hZ,h₆,count_budget hK.le hb₀ hu.le n N]

end LJ.Exp.Finite.Exact
