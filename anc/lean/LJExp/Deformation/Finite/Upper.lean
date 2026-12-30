import LJExp.Deformation.Finite.Cost
import LJExp.Deformation.Uniform

/-! # Finite configurations in a single deformed lattice frame -/

open Filter Set MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation
open LJ Vibration Pinned
variable {m n tp : ℝ} {χ : ℝ → ℝ}

theorem deformed_upper (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η : ℝ, 0 < κ₀ ∧ 0 < η ∧ η ≤ 1/2 ∧ ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ R : ℕ, 4 ≤ R ∧
      ∀ᶠ B : ℕ in atTop, ∀ {β t : ℝ}, 0 < β → t ∈ Icc (1-η) tp →
      ∀ {I : Type} [Fintype I] {N : ℕ} {z : Fin N → Low.Site}, Function.Injective z →
      N ≤ B ^ 2 → (∀ i j, ‖triPoint 1 (z j - z i)‖ ≤ B) →
      ∀ (e : I ↪ Fin N), Fintype.card I < N → filled R z e →
      ∀ T : (I → Plane) →L[ℝ] (Fin N → Plane), (∀ x i, T x (e i) = x i) →
      (∀ x i, i ∉ Set.range e → T x i = 0) →
      ∀ (Y : Fin N → Plane) (U : Plane ≃ₗᵢ[ℝ] Plane) (p : Fin N → Plane),
        (∀ i, i ∉ Set.range e → ‖p i‖ ≤ 1) →
        (∀ i j, ‖p i-p j‖ ≤ δ * ‖triPoint 1 (z i-z j)‖) →
        (∀ i j, Y i - Y j = U (triPoint (ell m n t) (z i - z j) + (p i-p j))) →
        ∃ L : (I → Plane) →L[ℝ] ℝ,
          (∫⁻ x, ee (-(Comparison.vibrationEnergy m n χ κ β Y (T x) + L x))) ≤
            ee (Fintype.card I * fBeta m n χ κ β (ell m n t) +
              C * ((N:ℝ)-Fintype.card I+gradCost z p) * (1 + Real.log B)) := by
  obtain ⟨k₁,e₁,hk₁,he₁,he₁',hu⟩ := shifted_upper hn hm hχ htp
  obtain ⟨k₂,e₂,D,hk₂,he₂,-,hD,b,hlim⟩ := fB_limit hn hm hχ htp
  refine ⟨min k₁ k₂,min e₁ e₂,lt_min hk₁ hk₂,lt_min he₁ he₂,
    (min_le_left _ _).trans he₁',fun κ hk hk' => ?_⟩
  obtain ⟨hk₁',hk₂'⟩ := le_min_iff.mp hk'
  obtain ⟨C,δ,hC,hδ,R,hR,h⟩ := hu κ hk hk₁'
  have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 200)
  refine ⟨14*C*(7+Real.log 200)+D,δ,by positivity,hδ,R,hR,?_⟩
  have ht : Tendsto (fun B : ℕ => B^6) atTop atTop := tendsto_pow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 1,ht.eventually (period_tendsto.eventually h),
    ht.eventually (eventually_ge_atTop b)] with B hB hcut hj
  intro β t hb ht' I inst N z hz hN hd e he hf T hT h₀ Y U p hp hs hy
  let M := period (B^6)
  let P := active M z e
  let Q := occupied M z
  have hfit := Piece.fits_period hB hd
  have ha := addr_inj hz hfit
  let dec : DecidablePred P := fun i => Classical.propDecidable (P i)
  have hpin : Nonempty (Subtype (outside P)) := has_outside e ha he
  have ht₁ : t ∈ Icc (1-e₁) tp := ⟨(sub_le_sub_left (min_le_left _ _) _).trans ht'.1,ht'.2⟩
  have ht₂ : t ∈ Icc (1-e₂) tp := ⟨(sub_le_sub_left (min_le_right _ _) _).trans ht'.1,ht'.2⟩
  obtain ⟨L,hL⟩ := @hcut _ β t hb ht₁ P Q dec hpin (active_occupied M z e)
    (filled_collar M hf) (Piece.lift M z p) (Piece.lift_small hz hfit e hs)
  have hh := Piece.shifted_integral (m := m) (n := n) (χ := χ) (κ := κ) (β := β)
    hz hfit e T hT h₀ U hy L
  refine ⟨L.comp (pull (freeEquiv e ha) U),hh.le.trans (hL.trans (ee_mono ?_))⟩
  have herr := (hlim hk hk₂' he₂ le_rfl hb).2 (B^6) hj t ht₂
  rw [fB_eq] at herr
  exact Piece.price hB hC hD hz hfit hN he hR hf hp herr

end LJ.Exp.Deformation
