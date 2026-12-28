import LJExp.Comparison.Low

/-!
# Integration of a cover by labelled configurations

A class fixes a set of coordinates and labels the remaining particles.
After fixing the coordinates, the classes may depend on their positions.
The cover need not be disjoint. Permuting the entire labelled class costs
at most the factorial present in the Poisson integral. The remaining sum
over the choices of fixed coordinates is binomial.
-/

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Comparison
open LJ LJ.Local

variable {N : ℕ} {F : (Fin N → Plane) → ℝ≥0∞} {D : Set Plane}

def reorder (σ : Equiv.Perm (Fin N)) (x : Fin N → Plane) := x ∘ σ

lemma perm_integral (hf : ∀ σ x, F (reorder σ x) = F x)
    (σ : Equiv.Perm (Fin N)) (A : Set (Fin N → Plane)) :
    ∫⁻ x in reorder σ ⁻¹' A, F x = ∫⁻ x in A, F x := by
  let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin N => Plane) σ).symm
  have he : MeasurePreserving e :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin N => Plane) σ).symm _
  have eq : e = reorder σ := by
    funext x i
    have h := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin N => Plane) σ (e x) i
    change (e.symm (e x)) (σ i) = e x i at h
    rw [e.symm_apply_apply] at h
    exact h.symm
  rw [← he.setLIntegral_comp_preimage_emb e.measurableEmbedding F A, eq]
  simp only [hf]

/-- The price of an arbitrary union of relabellings is at most `N!`. -/
theorem orbit_bound (hf : ∀ σ x, F (reorder σ x) = F x)
    {A : Set (Fin N → Plane)} (hD : MeasurableSet D)
    (h : ∀ x, Function.Injective x → (∀ i, x i ∈ D) → F x ≠ 0 →
      ∃ σ, reorder σ x ∈ A) :
    (N.factorial : ℝ≥0∞)⁻¹ * (∫⁻ x in {x | ∀ i, x i ∈ D}, F x) ≤ ∫⁻ x in A, F x := by
  classical
  let B := ⋃ σ, reorder σ ⁻¹' A
  have h₁ : ∫⁻ x in {x | ∀ i, x i ∈ D}, F x ≤ ∫⁻ x in B, F x := by
    let C := {x : Fin N → Plane | ∀ i, x i ∈ D}
    have hm : MeasurableSet C := Low.measurableSet_pi hD
    rw [← lintegral_indicator hm]
    have eq : ∫⁻ x, C.indicator F x = ∫⁻ x, B.indicator (C.indicator F) x := by
      refine lintegral_congr_ae ?_
      filter_upwards [Local.ae_injective N] with x hi
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]
      rw [indicator_of_notMem hx]
      by_cases hc : x ∈ C
      · rw [indicator_of_mem hc]
        exact by_contra fun hn => hx (mem_iUnion.mpr (h x hi hc hn))
      · rw [indicator_of_notMem hc]
    rw [eq]
    exact (lintegral_indicator_le _ _).trans
      (lintegral_mono (indicator_le_self' (fun _ _ => zero_le)))
  have h₂ := h₁.trans (lintegral_iUnion_le (fun σ => reorder σ ⁻¹' A) F)
  rw [tsum_fintype] at h₂
  simp only [perm_integral hf, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul] at h₂
  refine (mul_le_mul_right h₂ _).trans_eq ?_
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast N.factorial_ne_zero)
    (ENNReal.natCast_ne_top _), one_mul]

abbrev Free (s : Finset (Fin N)) := {i : Fin N // i ∉ s}

def split (s : Finset (Fin N)) :
    (Fin N → Plane) ≃ᵐ (s → Plane) × (Free s → Plane) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Plane) (fun i => i ∈ s)

def slice (s : Finset (Fin N)) (A : Set (Fin N → Plane)) (y : s → Plane) :=
  {z : Free s → Plane | (split s).symm (y,z) ∈ A}

lemma slice_bound (s : Finset (Fin N)) (A : Set (Fin N → Plane))
    (hA : MeasurableSet A) (hD : MeasurableSet D)
    (hs : ∀ x ∈ A, ∀ i : s, x i ∈ D) {C : ℝ≥0∞}
    (h : ∀ y : s → Plane, (∀ i, y i ∈ D) →
      ∫⁻ z in slice s A y, F ((split s).symm (y,z)) ≤ C) :
    ∫⁻ x in A, F x ≤ volume D ^ s.card * C := by
  have he : MeasurePreserving (split s).symm := by
    have h₁ := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N => Plane)
      (fun i => i ∈ s)).symm _
    rw [show Subtype.fintype (fun i => i ∈ s) = Finset.Subtype.fintype s from
      Subsingleton.elim _ _] at h₁
    exact h₁
  let B := {y : s → Plane | ∀ i, y i ∈ D}
  let f := fun p => A.indicator F ((split s).symm p)
  rw [← lintegral_indicator hA, ← he.lintegral_comp_emb (split s).symm.measurableEmbedding,
    Measure.volume_eq_prod]
  refine (lintegral_prod_le f).trans ?_
  have hB : MeasurableSet B := Low.measurableSet_pi hD
  have eq : ∫⁻ y, B.indicator (fun _ => C) y = volume D ^ s.card * C := by
    rw [lintegral_indicator hB, setLIntegral_const, Low.volume_pi_const, Fintype.card_coe, mul_comm]
  refine le_trans ?_ eq.le
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy]
    have hm : MeasurableSet (slice s A y) :=
      ((split s).symm.measurable.comp (measurable_const.prodMk measurable_id)) hA
    have hu := h y hy
    rw [← lintegral_indicator hm] at hu
    exact le_trans (lintegral_mono fun z => by
      by_cases hz : (split s).symm (y,z) ∈ A
      · rw [indicator_of_mem (show z ∈ slice s A y from hz)]
        exact (indicator_of_mem hz F).le
      · rw [indicator_of_notMem (show z ∉ slice s A y from hz)]
        exact (indicator_of_notMem hz F).le) hu
  · rw [indicator_of_notMem hy]
    have hz (z : Free s → Plane) : f (y,z) = 0 := by
      apply indicator_of_notMem
      intro hx
      have h₁ : (split s ((split s).symm (y,z))).1 ∈ B := hs _ hx
      rw [MeasurableEquiv.apply_symm_apply] at h₁
      exact hy h₁
    simp only [hz, lintegral_zero, le_refl]

/-- A countable family on each slice, with its own summable weights. -/
theorem word_bound (s : Finset (Fin N)) (A : Set (Fin N → Plane))
    (hA : MeasurableSet A) (hD : MeasurableSet D)
    (hs : ∀ x ∈ A, ∀ i : s, x i ∈ D) {C : ℝ≥0∞}
    (h : ∀ y : s → Plane, (∀ i, y i ∈ D) →
      ∃ (W : ℕ → Set (Free s → Plane)) (w : ℕ → ℝ≥0∞),
        slice s A y ⊆ ⋃ i, W i ∧ (∑' i, w i) ≤ 1 ∧
        ∀ i, ∫⁻ z in W i, F ((split s).symm (y,z)) ≤ w i * C) :
    ∫⁻ x in A, F x ≤ volume D ^ s.card * C := by
  refine slice_bound s A hA hD hs fun y hy => ?_
  obtain ⟨W,w,hW,hw,hg⟩ := h y hy
  refine ((lintegral_mono_set hW).trans (lintegral_iUnion_le W _)).trans
    ((ENNReal.tsum_le_tsum hg).trans ?_)
  rw [ENNReal.tsum_mul_right]
  exact (mul_le_mul_left hw _).trans_eq (one_mul _)

end LJ.Exp.Comparison
