import LJExp.Deformation.Finite.Upper
import LJExp.Deformation.Finite.Mean

/-! # Retained vibrational integrals in a deformed lattice frame

`deformed_upper` gives the finite comparison with the displacement gradient.
`deformed_vibrations` charges that gradient to the original strain and pins.
-/

open Filter Set MeasureTheory
noncomputable section
namespace LJ.Exp.Deformation
open LJ Dictionary Pinned Vibration

variable {m n tp : ℝ} {χ : ℝ → ℝ}

theorem deformed_vibrations_of_grad (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ)
    (htp : 1 < tp) {G : ℝ} (hG : 0 ≤ G) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∃ J δ : ℝ, 0 < J ∧ 0 < δ ∧ ∃ R : ℕ, 4 ≤ R ∧ ∀ᶠ B : ℕ in atTop,
      ∀ {β t L D : ℝ}, 0 < β → t ∈ Ioo 1 tp → 0 ≤ D →
      1 + Real.log B ≤ 3 * Real.log (2*L) →
      ∀ {N M : ℕ} {c : Fiber N} {p : Geometry} {z : c.Space}
        (hz : z ∈ c.sites (canonical m n β t L) p)
        (e : Fin M ≃ c.Survivors (canonical m n β t L) p z),
        c.l < M → M ≤ B^2 →
        ∀ a : Fin M → Low.Site, Function.Injective a →
          (∀ i j, ‖triPoint 1 (a j - a i)‖ ≤ B) → filled R a (retainedIndex hz e) →
          ∀ (U : Plane ≃ₗᵢ[ℝ] Plane) (u : Fin M → Plane),
            (∀ i, i ∉ Set.range (retainedIndex hz e) → ‖u i‖ ≤ 1) →
            (∀ i j, ‖u i-u j‖ ≤ δ * ‖triPoint 1 (a i-a j)‖) →
            (∀ i j, c.Y (canonical m n β t L) p (e i).1 - c.Y (canonical m n β t L) p (e j).1 =
              U (triPoint (ell m n t) (a i-a j) + (u i-u j))) →
            gradCost a u ≤ G * Comparison.strainCost c (canonical m n β t L) p →
            Comparison.Vibrations (canonical m n β t L) p χ κ J D c := by
  obtain ⟨k,r,hk,hr,-,h⟩ := deformed_upper hn hm hχ htp
  refine ⟨k,hk,fun κ hκ hκ' => ?_⟩
  obtain ⟨C,δ,hC,hδ,R,hR,hupper⟩ := h κ hκ hκ'
  refine ⟨3*C*(1+G),δ,by positivity,hδ,R,hR,?_⟩
  filter_upwards [hupper,eventually_ge_atTop 1] with B h₁ hB
  intro β t L D hb ht hD hlog N M c p z hz e hl hM a ha hd hf U u hp hs hy hg
  let d := canonical m n β t L
  have ht' : t ∈ Icc (1-r) tp := ⟨by linarith [ht.1],ht.2.le⟩
  obtain ⟨b,hb'⟩ := h₁ hb ht' ha hM hd (retainedIndex hz e) hl hf
    (c.retained (Subtype.val ∘ e)) (retained_free hz e) (retained_fixed hz e)
    (c.Y d p ∘ (Subtype.val ∘ e)) U u hp hs hy
  refine ⟨z,hz,M,e,fun η hη => ⟨b,hb'.trans (ee_mono ?_)⟩⟩
  have hmn : M ≤ N := by
    simpa using Fintype.card_le_of_injective (Subtype.val ∘ e)
      (Subtype.val_injective.comp e.injective)
  have hk' : (M:ℝ) - c.l ≤ c.k := by
    have hc : M ≤ c.k + c.l := hmn.trans_eq c.counts.symm
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hc)
  have hS : (c.k : ℝ) ≤ Comparison.strainCost c d p :=
    le_add_of_nonneg_right (Labels.strain_nonneg _ _)
  have hcost : (M:ℝ)-c.l+gradCost a u ≤ (1+G) * Comparison.strainCost c d p := by
    rw [add_mul,one_mul]
    exact add_le_add (hk'.trans hS) hg
  have hlog' := Real.log_nonneg (by exact_mod_cast hB : (1:ℝ) ≤ B)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul hcost hlog (by linarith)
    (mul_nonneg (by positivity) ((Nat.cast_nonneg _).trans hS))) hC.le
  change (c.l:ℝ) * fBeta m n χ κ β d.ℓ + C * ((M:ℝ)-c.l+gradCost a u) * (1+Real.log B) ≤
    (c.l:ℝ) * fBeta m n χ κ β d.ℓ +
      3*C*(1+G) * Real.log (2*L) * Comparison.strainCost c d p + D + η
  linarith only [h₂,hD,hη]

/-- The retained sites need only form a small Lipschitz deformation in a
single frame, with displacements bounded by one at the retained pins. -/
theorem deformed_vibrations (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∃ J δ : ℝ, 0 < J ∧ 0 < δ ∧ ∃ R : ℕ, 4 ≤ R ∧ ∀ᶠ B : ℕ in atTop,
      ∀ {β t L D : ℝ}, 0 < β → t ∈ Ioo 1 tp → 0 ≤ D →
      1 + Real.log B ≤ 3 * Real.log (2*L) →
      ∀ {N M : ℕ} {c : Fiber N} {p : Geometry} {z : c.Space}
        (hz : z ∈ c.sites (canonical m n β t L) p)
        (e : Fin M ≃ c.Survivors (canonical m n β t L) p z),
        c.l < M → M ≤ B^2 →
        ∀ a : Fin M → Low.Site, Function.Injective a →
          (∀ i j, ‖triPoint 1 (a j - a i)‖ ≤ B) → filled R a (retainedIndex hz e) →
          ∀ (U : Plane ≃ₗᵢ[ℝ] Plane) (u : Fin M → Plane),
            (∀ i, i ∉ Set.range (retainedIndex hz e) → ‖u i‖ ≤ 1) →
            (∀ i j, ‖u i-u j‖ ≤ δ * ‖triPoint 1 (a i-a j)‖) →
            (∀ i j, c.Y (canonical m n β t L) p (e i).1 - c.Y (canonical m n β t L) p (e j).1 =
              U (triPoint (ell m n t) (a i-a j) + (u i-u j))) →
            Comparison.Vibrations (canonical m n β t L) p χ κ J D c := by
  have hw := weightSum_nonneg 3
  have hG : 0 ≤ weightSum 3 * 2048 * (1 + (Gen.spacing m n)^2) := by positivity
  obtain ⟨k,hk,h⟩ := deformed_vibrations_of_grad hn hm hχ htp hG
  refine ⟨k,hk,fun κ hκ hκ' => ?_⟩
  obtain ⟨J,δ,hJ,hδ,R,hR,hu⟩ := h κ hκ hκ'
  have hℓ := ell_pos hn hm (one_pos.trans htp)
  let δ' := min δ (min 1 (ell m n tp / 128))
  have hδ' : 0 < δ' := by unfold δ'; positivity
  refine ⟨J,δ',hJ,hδ',R,hR,?_⟩
  filter_upwards [hu,eventually_ge_atTop 8] with B h₁ hB
  intro β t L D hb ht hD hlog N M c p z hz e hl hM a ha hd hf U u hp hs hy
  have hL : 1 ≤ L := Piece.side_of_log hz e hl hB hlog
  have ht' := ell_lower hn hm (one_pos.trans ht.1) ht.2.le
  refine h₁ hb ht hD hlog hz e hl hM a ha hd hf U u hp
    (fun i j => (hs i j).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
    hy ?_
  refine gradCost_strain (canonical_regime hn hm hb ht.1 hL) hz e ha (by omega : 1 ≤ B)
    hd hR hf U u hp ?_ hy
  intro i j hij
  have h' := hs j i
  rw [hij,mul_one] at h'
  exact h'.trans ((min_le_right _ _).trans (min_le_min le_rfl
    (div_le_div_of_nonneg_right ht' (by norm_num))))

end LJ.Exp.Deformation
