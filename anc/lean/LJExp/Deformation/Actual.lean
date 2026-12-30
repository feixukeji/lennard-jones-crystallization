import LJExp.Deformation.Gap.Main
import LJExp.Deformation.Moment
import LJExp.Euclidean.Torus

/-! # Actual labelled mean positions, without a choice of lattice chart -/

open Finset Filter Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Deformation
open LJ Dictionary Pinned Vibration

variable {N M : ℕ} {d : Box} {f : Fiber N} {p : Geometry} {z : f.Space}
  {m n κ β t tp A : ℝ} {χ : ℝ → ℝ}

def pins (e : Fin M ≃ f.Survivors d p z) := univ.filter (anchors e)

lemma pins_card (e : Fin M ≃ f.Survivors d p z) : (pins e).card ≤ f.k := by
  exact card_le_card_of_injOn (Subtype.val ∘ e)
    (fun i hi => (mem_filter.mp hi).2)
    (Subtype.val_injective.comp e.injective).injOn

lemma retained_le (e : Fin M ≃ f.Survivors d p z) (w : f.Space) (i : Fin M) :
    ‖f.retained (Subtype.val ∘ e) w i‖^2 ≤ Euclidean.squares w := by
  change ‖f.T w (e i).1‖^2 ≤ _
  rw [f.T_apply]
  split
  · rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]; exact Euclidean.squares_nn _
  · exact single_le_sum (f := fun i => ‖w i‖^2) (fun _ _ => sq_nonneg _) (mem_univ _)

lemma short_field (e : Fin M ≃ f.Survivors d p z) (w : f.Space) :
    shortSq (coordinates e) (f.retained (Subtype.val ∘ e) w) ≤
      4*M^2*Euclidean.squares w := by
  refine le_trans (b := ∑ _ : Fin M, ∑ _ : Fin M, 4*Euclidean.squares w) ?_ ?_
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    unfold short
    split
    · exact (norm_sq_sub_le _ _).trans (by linarith only [retained_le e w i,retained_le e w j])
    · exact mul_nonneg (by norm_num) (Euclidean.squares_nn _)
  rw [sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
  exact le_of_eq (by ring)

def shortEnergy (e : Fin M ≃ f.Survivors d p z) (w : f.Space) :=
  shortSq (coordinates e) (f.retained (Subtype.val ∘ e) w)

lemma shortEnergy_scale (e : Fin M ≃ f.Survivors d p z) (w : f.Space) (r : ℝ) :
    shortEnergy e (r • w) = r^2 * shortEnergy e w := by
  rw [shortEnergy,map_smul,short_scale]; rfl

/-- Both sides of the physical gradient estimate on retained coordinates.
The collar and the upper bound for the star tolerance precede `β,t,L,N`. -/
theorem kept_gap (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k c C : ℝ, 0 < k ∧ k ≤ 1/8 ∧ 0 < c ∧ 0 < C ∧ ∀ κ, 0 < κ → κ ≤ k →
      ∃ R q : ℝ, 10 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧ ∀ p : Geometry, R ≤ p.r → p.q ≤ q →
      ∀ {β t L : ℝ}, 0 < β → t ∈ Ioo 1 tp → 1 ≤ L →
      ∀ {N M : ℕ} {f : Fiber N} {z : f.Space},
      let d := canonical m n β t L
      f.Facts d p → z ∈ f.sites d p → ∀ e : Fin M ≃ f.Survivors d p z,
        let J := lifted e χ κ
        ContDiff ℝ 2 J ∧ ∀ x w,
        c * shortEnergy e w ≤ J w ∧ J w ≤ C * shortEnergy e w ∧
        c * shortEnergy e w ≤ J (x+w)+J (x-w)-2*J x ∧
        J (x+w)+J (x-w)-2*J x ≤ C * shortEnergy e w := by
  obtain ⟨k,c,hk,hc,h₁⟩ := physical_gap hn hm hχ htp
  obtain ⟨k',C,hk',he,hC,h₂⟩ := physical_upper hn hm hχ (ell_pos hn hm (one_pos.trans htp))
  refine ⟨min k k',c,C,lt_min hk hk',(min_le_right _ _).trans he,hc,hC,?_⟩
  intro κ hκ hκ'
  obtain ⟨ha,hb⟩ := le_min_iff.mp hκ'
  obtain ⟨R,q,hR,hq,hq',h₃⟩ := h₁ κ hκ ha
  refine ⟨3*R,q,by linarith,hq,hq',?_⟩
  intro p hr hq₀ β t L hβ ht hL N M f z d hf hz e J
  let Y := f.Y d p ∘ (Subtype.val ∘ e)
  have hy : Function.Injective Y := hf.injective.comp (Subtype.val_injective.comp e.injective)
  have clean' : clean (anchors e) (coordinates e) q R :=
    (show clean (anchors e) (coordinates e) p.q (p.r/3) from clean_at_mean hf hz e).mono
      hq₀ (by linarith)
  have ht' : t ∈ Icc 1 tp := Ioo_subset_Icc_self ht
  have hlo := h₃ hβ ht' Y (anchors e) (kept_separation hf hz e) clean'
  have hhi := h₂ hκ hb hβ (ell_lower hn hm (one_pos.trans ht.1) ht.2.le)
    Y (anchors e) (kept_separation hf hz e) (kept_buffer hf hz e)
  refine ⟨Euclidean.smooth_vibration m n hχ hκ (hb.trans he) hβ hy _,fun x w => ?_⟩
  obtain ⟨lo,lo'⟩ := hlo _ _ (locked e x) (locked e w)
  obtain ⟨hi,hi'⟩ := hhi (f.retained (Subtype.val ∘ e) x) _ (locked e w)
  simp only [J,lifted,map_add,map_sub]
  exact ⟨lo,(abs_le.mp hi).2,lo',(abs_le.mp hi').2⟩

theorem kept_statistics (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp)
    (hA : 1 ≤ A) :
    ∃ k c C : ℝ, 0 < k ∧ 0 < c ∧ 0 < C ∧ ∀ κ, 0 < κ → κ ≤ k →
      ∃ R q : ℝ, 10 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧ ∀ p : Geometry, R ≤ p.r → p.q ≤ q →
      ∀ {β t L : ℝ}, 0 < β → t ∈ Ioo 1 tp → 1 ≤ L →
      ∀ {N M : ℕ} {f : Fiber N} {z : f.Space},
      let d := canonical m n β t L
      f.Facts d p → z ∈ f.sites d p → ∀ e : Fin M ≃ f.Survivors d p z,
        let J := lifted e χ κ
        let T := f.retained (Subtype.val ∘ e)
        let D := variance c (logScale (4*L/d.ℓ))
        ∃ B, minimum J B ∧ Moments (fun w => J w+B w) D ∧
          (∀ L : f.Space →L[ℝ] ℝ, (∫ w, L w ∂Pinned.density (fun x => J x+B x)) = 0) ∧
          (∀ i j, Mean (Pinned.density (fun x => J x+B x)) (fun w => ‖T w j-T w i‖^2)
            (variance c (logScale (length (coordinates e) i j)) * part (fun x => J x+B x))) ∧
          ∀ remove : Fin M → Fin M → Prop,
          (∀ i j, i < j → remove i j → Deformation.outside A (pins e) (coordinates e) i j) →
          ∀ s, 0 ≤ s → ∀ b : f.Space →L[ℝ] ℝ,
          f.keptTilt d p χ κ (Subtype.val ∘ e) B ≤ ee (D * (C*f.k + s*f.l)) *
            ∫⁻ x, ee (-(truncated m n χ κ β (f.Y d p ∘ (Subtype.val ∘ e))
              remove (T x)+s*Euclidean.squares x+b x)) := by
  obtain ⟨k,c,_,hk,hk',hc,_,h⟩ := kept_gap hn hm hχ htp
  obtain ⟨k',C,hk₀,hC,hdel⟩ := uniform_deletion hn hm hχ (ell_pos hn hm (one_pos.trans htp)) hA
  refine ⟨min k k',c,C,lt_min hk hk₀,hc,hC,?_⟩
  intro κ hκ hκ'
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hκ'
  obtain ⟨R,q,hR,hq,hq',h₃⟩ := h κ hκ h₁
  refine ⟨R,q,hR,hq,hq',?_⟩
  intro p hr hp β t L hb ht hL N M f z d hf hz e J T D
  obtain ⟨_,hg⟩ := h₃ p hr hp hb ht hL hf hz e
  have reg := canonical_regime hn hm hb ht.1 hL
  obtain ⟨B,hB,hM,zero,hT,obs⟩ := lifted_observations reg hf hz e hχ hκ
    (h₁.trans hk') hc (fun x w => ⟨(hg x w).1,(hg x w).2.2.1⟩)
  refine ⟨B,hB,hM,zero,obs,?_⟩
  have hl : 0 < d.ℓ := reg.spacing
  have hD := logScale_pos (d := 4*L/d.ℓ) (by positivity)
  have hD' : 0 < D := variance_pos hc hD
  obtain ⟨b,hb',hbase⟩ := point_minorant hc hD (fun w => (hg 0 w).1) (kept_point reg hf hz e)
  intro remove hrem s hs u
  have he := hdel hκ h₂ hb (ell_lower hn hm (one_pos.trans ht.1) ht.2.le)
    (Y := f.Y d p ∘ (Subtype.val ∘ e)) T (kept_separation hf hz e)
    hb' hbase hD'.le B hB hM hT remove hrem s hs u
  exact he.trans (mul_le_mul_left (ee_mono (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (pins_card e)) hC.le) le_rfl)
      hD'.le)) _)

end LJ.Exp.Deformation
