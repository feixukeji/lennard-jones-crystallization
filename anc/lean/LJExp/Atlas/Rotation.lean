import LJExp.Atlas.Uniform
import LJExp.Deformation.Mass

/-! # Removing the auxiliary mass in the physical frame -/

open MeasureTheory Filter Set
open scoped ENNReal Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Dictionary Deformation Gap Pinned
open Labels (Stars Locked)
open LJ.Exp.Euclidean (value massive best)

variable {I J : Type} [Fintype I] [Fintype J] {P K : I → Prop} {y : I → Plane}
  {q u m n β κ t tp : ℝ} {χ : ℝ → ℝ} (s : Stars P q y)

def rotate (e : J ↪ I) : (J → Plane) →L[ℝ] (J → Plane) :=
  ContinuousLinearMap.pi fun i => (siteFrame s (e i)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj i)

def undo (e : J ↪ I) : (J → Plane) →L[ℝ] (J → Plane) :=
  ContinuousLinearMap.pi fun i =>
    (siteFrame s (e i)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj i)

omit [Fintype I] [Fintype J] in
lemma undo_rotate (e : J ↪ I) (x : J → Plane) : undo s e (rotate s e x) = x :=
  funext fun i => (siteFrame s (e i)).symm_apply_apply (x i)

omit [Fintype I] in
lemma rotate_integral (e : J ↪ I) (g : (J → Plane) → ℝ≥0∞) :
    (∫⁻ x, g (rotate s e x)) = ∫⁻ x, g x := by
  let r := MeasurableEquiv.piCongrRight fun i => (siteFrame s (e i)).toMeasurableEquiv
  have hr : MeasurePreserving r := volume_preserving_pi fun i => (siteFrame s (e i)).measurePreserving
  exact (hr.lintegral_map_equiv g).symm

omit [Fintype I] in
lemma rotate_mass (e : J ↪ I) (x : J → Plane) : Euclidean.squares (rotate s e x) =
    Euclidean.squares x := Finset.sum_congr rfl fun i _ => by
  change ‖siteFrame s (e i) (x i)‖^2 = _
  rw [LinearIsometryEquiv.norm_map]

omit [Fintype I] [Fintype J] in
lemma rotate_extend (e : J ↪ I) (T : (J → Plane) →L[ℝ] (I → Plane))
    (ha : ∀ i, K i ↔ i ∉ range e) (he : ∀ x i, T x (e i) = x i)
    (ht : ∀ x, Locked K (T x)) (x : J → Plane) :
    T (rotate s e x) = physical s (T x) := by
  funext i
  by_cases hi : K i
  · rw [physical,ht _ i hi,ht _ i hi,map_zero]
  obtain ⟨j,rfl⟩ := not_not.mp (mt (ha i).mpr hi)
  rw [he,physical,he]; rfl

variable {N M : ℕ} {d : Box} {p : Geometry} {f : Fiber N} {z : f.Space}

lemma rotation_value {P : Fin M → Prop} (hz : z ∈ f.sites d p)
    (e : Fin M ≃ f.Survivors d p z) (s : Stars P p.q (coordinates e)) (χ : ℝ → ℝ)
    (κ : ℝ) {u : ℝ} (hu : 0 < u)
    (hc : Continuous (lifted e χ κ)) (hp : ∀ x, 0 ≤ lifted e χ κ x)
    (hs : ∀ x w, 0 ≤ lifted e χ κ (x+w) + lifted e χ κ (x-w) - 2*lifted e χ κ x) :
    let T := f.retained (Subtype.val ∘ e)
    let Y := f.Y d p ∘ (Subtype.val ∘ e)
    value (lifted e χ κ) u ≤ value (actual d.m d.n χ κ d.β Y s T) u := by
  intro T Y
  let A := actual d.m d.n χ κ d.β Y s T
  let G := lifted e χ κ
  let a := retainedIndex hz e
  have eq (x) : A x = G (rotate s a x) := by
    have h := rotate_extend s a T (free_range hz e) (retained_free hz e) (locked e) x
    change A x = Comparison.vibrationEnergy _ _ _ _ _ _ (T (rotate s a x))
    rw [h]; rfl
  have ca : Continuous A := by rw [funext eq]; exact hc.comp (rotate s a).continuous
  have pa (x) : 0 ≤ A x := by rw [eq]; exact hp _
  have sa (x w) : 0 ≤ A (x+w)+A (x-w)-2*A x := by
    rw [eq,eq,eq,map_add,map_sub]; exact hs _ _
  have h₁ := Euclidean.potential_moments hc hp hs hu
  have h₂ := Euclidean.potential_moments ca pa sa hu
  let L := (best A u).comp (undo s a)
  have h₃ := Euclidean.best_min hc hp hu L
  have h₄ : (∫⁻ x, ee (-(massive G u x+L x))) =
      ∫⁻ x, ee (-Euclidean.potential A u x) := by
    rw [← rotate_integral s a]
    refine lintegral_congr fun x => ?_
    rw [massive,rotate_mass,Euclidean.potential,massive,eq]
    unfold L
    rw [ContinuousLinearMap.comp_apply,undo_rotate]
  have hi := tilt_int (Euclidean.massive_cont hc u) hu (Euclidean.massive_ge hp u)
  have h₅ : (∫⁻ x, ee (-Euclidean.potential G u x)) ≤ ∫⁻ x, ee (-(massive G u x+L x)) := by
    have hv := ENNReal.ofReal_le_ofReal h₃
    rw [ofReal_integral_eq_lintegral_ofReal (hi _) (.of_forall fun _ => (Real.exp_pos _).le),
      ofReal_integral_eq_lintegral_ofReal (hi _) (.of_forall fun _ => (Real.exp_pos _).le)] at hv
    exact hv
  rw [h₄,h₁.integral,h₂.integral] at h₅
  exact ee_le h₅

theorem mass_remove (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k c : ℝ, 0 < k ∧ 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∃ R q : ℝ, 10 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧ ∀ p : Geometry, R ≤ p.r → p.q ≤ q →
      ∀ {β t L u : ℝ}, 0 < β → t ∈ Ioo 1 tp → 1 ≤ L → 0 < u →
      ∀ {N M : ℕ} {f : Fiber N} {z : f.Space},
      let d := canonical m n β t L
      f.Facts d p → z ∈ f.sites d p → ∀ e : Fin M ≃ f.Survivors d p z,
      ∀ {P : Fin M → Prop} (s : Stars P p.q (coordinates e)),
        let T := f.retained (Subtype.val ∘ e)
        let Y := f.Y d p ∘ (Subtype.val ∘ e)
        ∃ B, f.keptTilt d p χ κ (Subtype.val ∘ e) B ≤
          ee (value (actual m n χ κ β Y s T) u + variance c (logScale (4*L/d.ℓ))*u*f.l) := by
  obtain ⟨k,c,_,hk,hk',hc,_,h⟩ := kept_gap hn hm hχ htp
  refine ⟨k,c,hk,hc,?_⟩
  intro κ hκ hκ'
  obtain ⟨R,q,hR,hq,hq',h₁⟩ := h κ hκ hκ'
  refine ⟨R,q,hR,hq,hq',?_⟩
  intro p hr hq₁ β t L u hb ht hL hu N M f z d hf hz e P s T Y
  have reg := canonical_regime hn hm hb ht.1 hL
  obtain ⟨sm,hg⟩ := h₁ p hr hq₁ hb ht hL hf hz e
  obtain ⟨B,hB,hM,_⟩ := lifted_observations reg hf hz e hχ hκ
    (hκ'.trans hk') hc (fun x w => ⟨(hg x w).1,(hg x w).2.2.1⟩)
  have hl := reg.spacing
  have hD := logScale_pos (d := 4*L/d.ℓ) (by have : 0 < d.ℓ := hl; positivity)
  obtain ⟨b,hb',hbase⟩ := point_minorant hc hD (fun w => (hg 0 w).1) (kept_point reg hf hz e)
  have hp (w) := (mul_nonneg hc.le (shortSq_nn _ _)).trans (hg 0 w).1
  have hs (x w) := (mul_nonneg hc.le (shortSq_nn _ _)).trans (hg x w).2.2.1
  exact ⟨B,(centred_mass sm.continuous hp hs hb' hbase hB hM hu).trans
    (ee_mono (add_le_add (rotation_value hz e s χ κ hu sm.continuous hp hs) le_rfl))⟩

end LJ.Exp.Atlas
