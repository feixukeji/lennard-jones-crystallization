import LJExp.Atlas.Pressure.Gradient
import LJExp.Atlas.Pressure.Summation
import LJExp.Atlas.Pressure.TileIntegral

/-! # The intrinsic pressure compared with the defect-free torus -/

open Filter Set
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Vibration
variable {m n tp : ℝ} {χ : ℝ → ℝ}

set_option maxHeartbeats 1000000 in
theorem graph_pressure_wide (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η : ℝ, 0 < κ₀ ∧ 0 < η ∧ η ≤ 1/2 ∧ ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∃ C R q₀ : ℝ, 0 < C ∧ 4 ≤ R ∧ 0 < q₀ ∧ q₀ ≤ 1/10000 ∧
      ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] {β t : ℝ}, 0 < β → t ∈ Icc (1-η) tp →
      ∀ {I J : Type} [Fintype I] [Fintype J] {y : I → Plane} {K : I → Prop} {q : ℝ},
      0 < q → q ≤ q₀ → (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) →
      (∀ i j, ‖y i-y j‖ ≤ M*aLJ) → (∃ i, K i) →
      ∀ (s : Labels.Stars (Gap.far K y R) q y) (e : J ↪ I)
        (T : (J → Plane) →L[ℝ] (I → Plane)),
        (∀ i, K i ↔ i ∉ range e) → (∀ x i, T x (e i) = x i) → (∀ x, Labels.Locked K (T x)) →
        Euclidean.value (model m n χ κ β (ell m n t) M s T) (mass M/2) ≤
          Fintype.card J * Vibration.free m n χ κ β (ell m n t) M +
            C * (Fintype.card I - (Fintype.card J:ℝ)) * Pinned.H M := by
  obtain ⟨k,η,c,B,C₁,C₂,P,C,σ,R,q₀,N₀,hk,h₈,hη,hη',hc,hc',hB,hC₁,hC₂,hP,hC,hσ,
    hR,hq,hq',h⟩ := Pressure.wide_coupling hn hm hχ htp
  obtain ⟨D,hD,hloss⟩ := Pressure.all_loss hn
  let δ := min 1 σ/4
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : 4*δ ≤ 1 := by unfold δ; linarith [min_le_left (1:ℝ) σ]
  have h₂ : 4*δ ≤ σ := by unfold δ; linarith [min_le_right (1:ℝ) σ]
  have hA := Pressure.baseCost_pos N₀ hc B D
  have hU := Pressure.traceCost_pos hδ hc hP hC
  refine ⟨k,η,hk,hη,hη',fun κ hκ hκ' => ⟨_,R,q₀,Pressure.pressureCost_pos hA hU hδ,hR,hq,hq',?_⟩⟩
  filter_upwards [h] with M hM
  intro inst β t hb ht I J instI instJ y K q hp hq₁ hs hy hpin s e T he hT hl
  obtain ⟨hw,nf,nh,gx,gy,hval,hu⟩ := hM hκ hκ' hb ht hp hq₁ hs s e T he hT hl
  have hℓ := ell_pos hn hm (by linarith [ht.1] : 0 < t)
  have hk₈ := hκ'.trans h₈
  have hF := (Pressure.model_smooth m n hχ hκ hk₈ hb hℓ M s T).continuous
  have hH := (Euclidean.torus_contDiff m n hχ hκ hk₈ hb hℓ M).continuous
  rw [← Pressure.pins_card e he,← hval]
  refine Pressure.sum_pressure hA hU hδ (Nat.cast_nonneg _) hF hH hC₁ hC₂ nf nh
    (fun x v => (mul_nonneg hc.le (Intrinsic.gradient_nn s (T v))).trans (gx x v))
    (fun x v => (mul_nonneg hc.le (gradSq_nonneg v)).trans (gy x v)) ?_
  intro u hu'
  obtain ⟨sf,sh,pf,ph,heq,hlocal⟩ := hu u ((half_pos (mass_pos M)).trans_le hu')
  exact Pressure.trace_compare s e T he hT hl hs (hq₁.trans hq') (by linarith) hy hpin
    hχ hκ hk₈ hb hℓ hB hD (hloss M) hw hu' hc hc' rfl rfl (fun x => (nf x).1)
    (fun x => (nh x).1) sf sh pf ph gx gy heq hδ h₁ h₂ hP hC hlocal

theorem graph_pressure (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∃ C R q₀ : ℝ, 0 < C ∧ 4 ≤ R ∧ 0 < q₀ ∧ q₀ ≤ 1/10000 ∧
      ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] {β t : ℝ}, 0 < β → t ∈ Icc 1 tp →
      ∀ {I J : Type} [Fintype I] [Fintype J] {y : I → Plane} {K : I → Prop} {q : ℝ},
      0 < q → q ≤ q₀ → (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) →
      (∀ i j, ‖y i-y j‖ ≤ M*aLJ) → (∃ i, K i) →
      ∀ (s : Labels.Stars (Gap.far K y R) q y) (e : J ↪ I)
        (T : (J → Plane) →L[ℝ] (I → Plane)),
        (∀ i, K i ↔ i ∉ range e) → (∀ x i, T x (e i) = x i) → (∀ x, Labels.Locked K (T x)) →
        Euclidean.value (model m n χ κ β (ell m n t) M s T) (mass M/2) ≤
          Fintype.card J * Vibration.free m n χ κ β (ell m n t) M +
            C * (Fintype.card I - (Fintype.card J:ℝ)) * Pinned.H M := by
  obtain ⟨k,η,hk,hη,_,h⟩ := graph_pressure_wide hn hm hχ htp
  refine ⟨k,hk,fun κ hκ hκ' => ?_⟩
  obtain ⟨C,R,q₀,hC,hR,hq,hq',hM⟩ := h κ hκ hκ'
  refine ⟨C,R,q₀,hC,hR,hq,hq',?_⟩
  filter_upwards [hM] with M hM
  intro inst β t hb ht
  exact hM hb (show t ∈ Icc (1-η) tp from ⟨by linarith [ht.1],ht.2⟩)

end LJ.Exp.Atlas
