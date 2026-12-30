import LJExp.Finite.Exact.Convex

/-!
# Hard walls at the ground-state spacing

The only density-dependent loss is proportional to the excess volume
over the critical volume. It is zero at full density, including for
containers which are not squares and for sizes beyond the thermal cutoff.
-/

open Filter Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open LowStatement (partition)
open Dictionary
open Pinned (ee ee_mono)

variable {m n β τ τ' θ μ σ u s k ρ α κ tp J L θ₀ : ℝ} {Λ : Set Plane} {N : ℕ}
  {χ : ℝ → ℝ}

lemma hex_antitone {I : Type} (y : I → Plane) (r : Fin N → I) (ht : τ' ≤ τ) :
    hexCount τ y r ≤ hexCount τ' y r := by
  let P := fun (v : ℝ) (i : Fin N) => ¬ Local.Hexagonal v y (r i)
  let g := fun i : {i // P τ i} =>
      (⟨i.val,fun ⟨ν,hν⟩ => i.2 ⟨ν,Labels.relax hν ht⟩⟩ : {i // P τ' i})
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective g fun _ _ e =>
    Subtype.ext (congrArg (fun i : {i // P τ' i} => i.val) e))

lemma reward_band_mono {U H H' : (Fin N → Plane) → ℝ} (hb : 0 < β) (hθ : 0 < θ)
    (h : ∀ x, H x ≤ H' x) (c L E : ℝ) (Λ : Set Plane) :
    rewardOn β θ Λ U H (band β c L E U H) ≤ rewardOn β θ Λ U H' (band β c L E U H') := by
  refine mul_le_mul_right (lintegral_mono fun x => ?_) _
  by_cases hs : x ∈ band β c L E U H
  · rw [indicator_of_mem hs,indicator_of_mem (show x ∈ band β c L E U H' from
      ⟨hs.1,hs.2.trans_le (h x)⟩)]
    exact ee_mono (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h x) (mul_pos hθ hb).le))
  rw [indicator_of_notMem hs]
  exact zero_le

lemma count_budget {A : ℝ} (hA : 0 ≤ A) (hb : 1 ≤ β) (hu : 1 ≤ u) (n : ℝ) (N : ℕ) :
    (⌊A*N/u^2⌋₊:ℝ)*(u+1) + 2/u*N ≤ (2*A+2)*β*N*bn n u := by
  have hu' := zero_lt_one.trans_le hu
  have h₁ := mul_le_mul (Nat.floor_le (by positivity : 0 ≤ A*N/u^2))
    (show u+1 ≤ 2*u by linarith) (by positivity) (by positivity)
  rw [show A*N/u^2*(2*u) = 2*A*N*(1/u) by field_simp]
    at h₁
  have h₂ := mul_le_mul_of_nonneg_left ((inv_le_bn n hu).trans
    (le_mul_of_one_le_left (bn_pos n hu).le hb)) (show 0 ≤ (2*A+2)*N by positivity)
  linarith only [h₁,h₂,show 2/u = 2*(1/u) by ring,show 2/u*N = 2*N*(1/u) by ring]

theorem hard_core_ratio (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp)
    (hk : 0 < k) (hθ : 0 < θ₀) (hL : 0 < L) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ b : ℝ, 0 < b → b ≤ 1/50 → ∃ r : ℝ, 10 ≤ r ∧
    ∀ p : Geometry, p.τ₀ = b → r ≤ p.r → p.τ ≤ τ → p.δ/(1-p.δ) ≤ κ →
    ∀ J : ℝ, 0 < J → ∃ α₀ C : ℝ, 0 < α₀ ∧ α₀ ≤ θ₀ ∧ 0 < C ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ β : ℝ in atTop, ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N →
    ∀ Λ : Set Plane, Local.HardBox ρ k N Λ →
    ∀ u : ℝ, 1 ≤ u → u ≤ cap α β → u ≤ √N →
      let E := bn n u
      let U := Gen.energy m n (N := N)
      let H := wallHex m n τ (N := N)
      rewardOn β α Λ U H (band β (N*Gen.e m n) L E U H) ≤
        ee (Real.log (partition β Λ U) + C*β*N*E + J*(rT m n 1/ρ-1)*N) *
          (uniformRatio m n tp β u p χ κ (Real.exp (α*β)) J)^wallCount k u N := by
  have ha := Gen.spacing_pos hn hm
  obtain ⟨k₁,η,hk₁,hη,_,h₁⟩ := hard_trial_lower hn hm hχ htp hk
  obtain ⟨k₂,hk₂,h₂⟩ := convex_product hn hm hχ htp
  obtain ⟨A,D,hA,hD,h₃⟩ := hard_band_cut hn hm
  refine ⟨min k₁ k₂,lt_min hk₁ hk₂,?_⟩
  intro κ hκ hκ' b hb hb'
  obtain ⟨a₁,B,b₁,ha₁,hB,hb₁,hlow⟩ := h₁ κ hκ (hκ'.trans (min_le_left _ _))
  obtain ⟨r,hr,hs⟩ := h₂ κ hκ (hκ'.trans (min_le_right _ _)) b hb hb'
  refine ⟨r,hr,?_⟩
  intro p hp hpr hpt hpk J hJ
  obtain ⟨a₂,ha₂,hup⟩ := hs p hp hpr hpk J hJ
  let C := B+A*(L+D)+16*Gen.spacing m n+(2*(k+10)^2+2)
  refine ⟨min θ₀ (min 1 (min a₁ a₂)),C,by positivity,min_le_left _ _,by unfold C; positivity,?_⟩
  intro α hα hα'
  simp only [le_min_iff] at hα'
  filter_upwards [hup α hα hα'.2.2.2,eventually_ge_atTop b₁] with
    β h₄ hβ ρ hρ hρ' N hN Λ hΛ u hu hu' hw E U H
  have hb₀ := hb₁.trans hβ
  have hb' := zero_lt_one.trans_le hb₀
  have hc := power_cap hα hα'.2.2.1 hb₀ false
  have hZ := Real.log_le_log (Real.exp_pos _)
    (hlow β hβ 1 ⟨by linarith,htp.le⟩ ρ hρ hρ' hρ' N hN Λ hΛ u hu (hu'.trans hc.1) hw)
  rw [Real.log_exp] at hZ
  obtain ⟨σ,hσ,h₅⟩ := h₄ u hu (hu'.trans hc.2)
  let μ := σ - Comparison.siteFree m n χ κ β 1 - 2/u
  have hi := h₃ hρ hN hΛ hb₀ hα.le hu p.τ μ L E hL
  have hj := h₅ Λ hΛ.convex hΛ.compact.isClosed.measurableSet hΛ.compact.measure_lt_top.ne
    _ (wall_cover hk hρ hN hΛ hu hw)
  rw [hΛ.area,ENNReal.toReal_ofReal (by positivity)] at hj
  have hH : ∀ x : Fin N → Plane, H x ≤ wallHex m n p.τ x :=
    fun x => hex_antitone (Gen.resc (Gen.spacing m n) x) id hpt
  refine (reward_band_mono hb' hα hH _ _ _ _).trans ?_
  let q := μ*N-β*(A*(L+D)+16*α*Gen.spacing m n)*N*bn n u
  apply (ENNReal.mul_le_mul_iff_right (show ee q ≠ 0 from
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc,← ee_add]
  refine (hi.trans hj).trans (mul_le_mul_left (ee_mono ?_) _)
  have h₆ := mul_le_mul_of_nonneg_right hσ.2 (show 0 ≤ (rT m n 1/ρ-1)*N from
    mul_nonneg (sub_nonneg.mpr ((one_le_div hρ).mpr hρ')) (Nat.cast_nonneg _))
  have h₇ := mul_le_mul_of_nonneg_right hα'.2.1
    (show 0 ≤ 16*Gen.spacing m n*β*N*bn n u by have := bn_pos n hu; positivity)
  unfold q μ E U C wallCount
  linarith only [hZ,h₆,h₇,count_budget (sq_nonneg (k+10)) hb₀ hu n N,
    show σ*(rT m n 1*(N/ρ)) = σ*(rT m n 1/ρ)*N by ring]

end LJ.Exp.Finite.Exact
