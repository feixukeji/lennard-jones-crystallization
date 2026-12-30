import LJExp.Finite.Exact.ExpandedStatic

/-! # Using the same labelled classes at every positive spacing parameter

For `canonical` boxes the sector condition is automatic. The support,
mean, and tilt identities need only positivity of the spacing.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open LJ.Exp.Comparison (removedCost keptArea strainCost)
open Pinned (ee ee_mono)

variable {N M : ℕ} {m n β κ L t J γ : ℝ} {d : Box} {p : Geometry} {c : Fiber N}
  {χ : ℝ → ℝ}

lemma wide_borel (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hL : 1 ≤ L) (t : ℝ) :
    MeasurableSet {x : Fin N → Plane | Admissible (canonical m n β t L) x} := by
  have h := admissible_borel (N := N) (canonical_regime hn hm hb (by norm_num : (1:ℝ)<2) hL)
  simpa only [Admissible,InSector,canonical,true_or,and_true] using h

lemma wide_facts (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hL : 1 ≤ L) (ht : 0 < t)
    (hv : volume (c.sites (canonical m n β t L) p) ≠ 0) :
    c.Facts (canonical m n β t L) p := by
  let d := canonical m n β t L
  have hl : 0 < d.ℓ := ell_pos hn hm ht
  have h₁ : MeasurableSet (c.sites d p) :=
    c.X_measurable ((wide_borel hn hm hb hL t).inter (Labels.physical_borel _ _ _ _ _ _ _))
  have h₂ : Bornology.IsBounded (c.sites d p) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨2*L,fun z hz =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩
    rw [← c.X_free z i]
    exact norm_square (hz.1.2.1 i) (zero_le_one.trans hL)
  obtain ⟨K,hK⟩ := Low.energy_lb hn hm N
  have hE : Measurable (Gen.energy m n (N := N)) := by
    rw [← funext (Low.HF_energy hn hm)]; exact Low.measurable_HF _ _
  have hg : Measurable (c.g d) :=
    (measurable_const.sub ((hE.comp c.X_measurable).const_mul β)).exp
  have h : Law (c.sites d p) (c.g d) := Law.of_bound h₁ h₂ hv hg (fun _ => Real.exp_pos _)
    (Real.exp (β*K)) fun z => Real.exp_le_exp.mpr (show 0-β*Gen.energy m n (c.X z) ≤ β*K by
      linarith only [mul_le_mul_of_nonneg_left (hK (c.X z)) hb.le])
  have h₃ (z) (hz : z ∈ c.sites d p) : c.MeanGeometry d p z := by
    have : IsProbabilityMeasure (c.law d p) := h.probability
    have : IsProbabilityMeasure (c.full d p) :=
      (Measure.isProbabilityMeasure_map_iff c.X_measurable.aemeasurable).mpr inferInstance
    have hB : Labels.Bounded 2 L (c.X z) :=
      ⟨0,fun i => by rw [sub_zero]; exact norm_square (hz.1.2.1 i) (zero_le_one.trans hL)⟩
    have hx := Labels.physical_mean hl p.ok hL (by norm_num : (0:ℝ) ≤ 2)
      hz.2 hB (c.full_supported h z)
    rw [c.full_mean h] at hx
    exact hx
  refine ⟨hv,h,?_,c.mean_square h,h₃,h.mean_eq⟩
  obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero hv
  intro i j he
  by_contra hij
  have h₄ := (h₃ z hz).2.1.lower j i
  change c.Y d p i = c.Y d p j at he
  rw [he,sub_self,norm_zero] at h₄
  exact (mul_pos (by linarith [p.ok.upper] : 0 < 1-p.δ)
    (norm_sub_pos_iff.mpr (hz.1.1.ne hij))).not_ge h₄

lemma wide_slices (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hL : 1 ≤ L) (ht : 0 < t)
    (p : Geometry) {F : (Fin N → Plane) → ℝ≥0∞}
    (hc : ∀ c : Fiber N, let d := canonical m n β t L
      c.Facts d p → (∫⁻ z in c.sites d p, F (c.X z)) ≤ ee (bill J γ c)) :
    Comparison.Slices F L γ J := by
  let d := canonical m n β t L
  have hm' (s : Finset (Fin N)) : MeasurableSet (family d p s) := by
    have h : MeasurableSet {x | ∃ w : Words (fixed s), Physical d p s w.val x} := by
      rw [Set.ofPred_exists]
      exact MeasurableSet.iUnion fun w => Labels.physical_borel _ _ _ _ _ _ w.val
    exact (wide_borel hn hm hb hL t).inter h
  refine ⟨family d p,?_,fun s => ⟨hm' s,fun _ hx i => hx.1.2.1 i,?_⟩⟩
  · intro x hi hx _
    let s := Finset.univ.filter (Labels.border p.τ p.r (Gen.resc d.ℓ x))
    have hk : fixed s = Labels.border p.τ p.r (Gen.resc d.ℓ x) := by
      funext i; simp [s,fixed]
    obtain ⟨⟨w,σ⟩,⟨_,hw⟩,_⟩ := Labels.labelling p.ok
      (⟨Gen.resc d.ℓ x,hk⟩ : Labels.Stratum (fixed s) p.τ p.r)
    have hmem : w ∈ Words (fixed s) := by obtain ⟨b,hb,_⟩ := hw; exact ⟨b,hb⟩
    exact ⟨σ,mem_iUnion.mpr ⟨s,⟨hi.comp σ.injective,fun i => hx (σ i),Or.inl rfl⟩,⟨w,hmem⟩,hw⟩⟩
  intro a _
  refine enumerate (μ := volume) (f := fun z => F ((Comparison.split s).symm (a,z)))
    (U := J - γ*s.card) (fun w : Words (fixed s) => (Fiber.mk s a w).sites d p)
    (sliced_family d p s a).subset ?_
  intro w
  let c := Fiber.mk s a w
  by_cases hz : volume (c.sites d p) = 0
  · change (∫⁻ z in c.sites d p, F (c.X z)) ≤ _
    rw [Measure.restrict_eq_zero.mpr hz]; simp
  exact hc c (wide_facts hn hm hb hL ht hz)

lemma wide_kept_energy (hn : 2 < d.n) (hm : d.n < d.m) {z₀ z : c.Space}
    (hz₀ : z₀ ∈ c.sites d p) (hz : z ∈ c.sites d p) (e : Fin M ≃ c.Survivors d p z₀)
    (v : Fin N → Plane) :
    Gen.energy d.m d.n (v ∘ (Subtype.val ∘ e)) =
      Low.HF d.m d.n (Labels.restrictTo p.τ₀ (Gen.resc d.ℓ (c.X z)) v) := by
  let g : Fin M ≃ c.Survivors d p z := e.trans (Equiv.subtypeEquivRight
    (Labels.kept_same p.ok hz₀.2 hz.2))
  rw [← Low.HF_energy hn hm, ← Low.HF_comp d.m d.n g]
  rfl

lemma wide_kept_log (hn : 2 < d.n) (hm : d.n < d.m) (hb : 0 < d.β)
    (f : c.Facts d p) (hχ : IsCutoff χ) (hk : 0 < κ) (hr : p.δ/(1-p.δ) ≤ κ)
    {z₀ : c.Space} (hz₀ : z₀ ∈ c.sites d p) (e : Fin M ≃ c.Survivors d p z₀)
    (hc : ∀ z ∈ c.sites d p, |removedCost d.m d.n d.ℓ p.τ₀ (fixed c.s)
      (c.X z) (c.Y d p)| ≤ excess c d p/4)
    {B J σ : ℝ} (hfin : vibrationRatio d p χ κ B J σ ≠ ⊤) :
    Real.log (c.Z d p) ≤ allowance d p χ κ B J σ c z₀ +
      Real.log (vibrationRatio d p χ κ B J σ).toReal +
      d.β*(excess c d p/4-Gen.energy d.m d.n (c.Y d p)) - c.l*Real.log d.β := by
  let j := Subtype.val ∘ e
  let Y := c.Y d p
  let U := d.β * (excess c d p/4 - Gen.energy d.m d.n Y + Gen.energy d.m d.n (Y ∘ j))
  have hj : Function.Injective j := Subtype.val_injective.comp e.injective
  have hw (z) (hz : z ∈ c.sites d p) :
      c.g d z ≤ Real.exp (U - d.β * Gen.energy d.m d.n (Y ∘ j + c.retained j (z - c.y d p))) := by
    have h₁ := Comparison.removal_identity d.m d.n p.ok
      (show fixed c.s = Labels.border p.τ p.r (Gen.resc d.ℓ (c.X z)) from
        Labels.Labelled.border_eq hz.2) (c.X_same z (c.y d p))
    rw [Low.HF_energy hn hm,Low.HF_energy hn hm,← wide_kept_energy hn hm hz₀ hz e,
      ← wide_kept_energy hn hm hz₀ hz e] at h₁
    have hT : Y ∘ j + c.retained j (z - c.y d p) = c.X z ∘ j :=
      congrArg (fun v => v ∘ j) (c.perturb d p z)
    rw [hT,Fiber.g,Real.exp_le_exp]
    unfold U Y j
    unfold Fiber.Y at *
    linarith only [congrArg (d.β * ·) h₁,mul_le_mul_of_nonneg_left (abs_le.mp (hc z hz)).1 hb.le]
  obtain ⟨hi,hz⟩ := f.law.centered
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨b,hb'⟩ := log_ratio f z₀ hz₀ e hfin η hη
  have h₃ := Comparison.class_bound (m := d.m) (n := d.n) (Y := Y ∘ j) (c.retained j)
    hχ hk hb f.law.measurable f.law.finite (fun z _ => (f.law.positive z).le)
    hi hz (f.injective.comp hj) (fun z h₄ i k => c.cutoff hr (f.mean z h₄) (j i) (j k)) hw b
  have h₄ := h₃.trans (mul_le_mul_right hb' _)
  rw [← f.law.partition,ee,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at h₄
  exact ((Real.log_le_iff_le_exp (show 0 < c.Z d p from f.law.pos)).mpr h₄).trans_eq
    (by unfold U Y Fiber.l; ring)

end LJ.Exp.Finite.Exact
