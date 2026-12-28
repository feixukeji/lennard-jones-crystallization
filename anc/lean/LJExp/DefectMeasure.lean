import LJExp.AllStates
import LJLow.ProofGibbs

/-!
# Defect counts at arbitrary spacings

The isometry in the local test can be quantified over a countable dense set
with decreasing tolerances. The intensity therefore applies to every Borel
window. In an eroded square a defect remains a defect on deleting the exterior.
-/

open MeasureTheory Set
open scoped ENNReal
namespace LJ.Exp
open LJ LJ.Local

variable {m n ℓ R ε : ℝ} {P : Measure Config}

lemma defect_iff {S : Config} {x : Plane} (ha : 0 < Gen.spacing m n) :
    DefectAt m n ℓ R ε S x ↔ x ∈ S.1 ∧
      ¬ ∃ Q, GT (aLJ / ℓ) (aLJ / Gen.spacing m n * R) S x Q
        (min (aLJ / Gen.spacing m n * ε) (aLJ / 4)) := by
  have hscale : (aLJ / Gen.spacing m n) * (Gen.spacing m n / ℓ) = aLJ / ℓ := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ ha.ne']
  have h : ∀ hx : x ∈ S.1, Gen.Regular (Gen.spacing m n) R ε
      (fun y : S.1 => (Gen.spacing m n / ℓ) • (y : Plane)) ⟨x, hx⟩ ↔
      ∃ Q, GT (aLJ / ℓ) (aLJ / Gen.spacing m n * R) S x Q
        (min (aLJ / Gen.spacing m n * ε) (aLJ / 4)) := by
    intro hx
    rw [Gen.regular_iff ha, ← good_iff_GT S hx]
    have e : Gen.resc (Gen.spacing m n)
        (fun y : S.1 => (Gen.spacing m n / ℓ) • (y : Plane)) =
        fun y : S.1 => (aLJ / ℓ) • (y : Plane) := by
      funext y
      unfold Gen.resc
      rw [smul_smul, hscale]
    rw [e]
  exact ⟨fun ⟨hx, h'⟩ => ⟨hx, mt (h hx).mpr h'⟩,
    fun ⟨hx, h'⟩ => ⟨hx, mt (h hx).mp h'⟩⟩

theorem measurableSet_defectAt (ha : 0 < Gen.spacing m n) (hℓ : 0 < ℓ) (hR : 0 < R) :
    MeasurableSet {q : Config × Plane | DefectAt m n ℓ R ε q.1 q.2} := by
  have ha' := aLJ_pos
  let c := aLJ / ℓ
  let d := aLJ / Gen.spacing m n
  have hc : 0 < c := div_pos ha' hℓ
  have hr : 0 < d * R := mul_pos (div_pos ha' ha) hR
  have e : {q : Config × Plane | DefectAt m n ℓ R ε q.1 q.2} =
      {q : Config × Plane | q.1.meas {q.2} ≠ 0} ∩
        (⋂ k : ℕ, ⋃ j : ℕ, {q : Config × Plane |
          GT c (d * R) q.1 q.2 (TopologicalSpace.denseSeq OG j) (tol (d * ε) k)})ᶜ := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, mem_compl_iff,
      Config.meas_ne_zero_iff, mem_singleton_iff, exists_eq_right]
    rw [← exists_GT_iff hc hr]
    exact defect_iff ha
  rw [e]
  have hm : Measurable fun q : Config × Plane => q.1.meas {q.2} :=
    Config.measurable_meas_set (B := fun q : Config × Plane => {q.2}) measurable_fst
      (measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst))
  exact (hm (measurableSet_singleton 0)).compl.inter (MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun j => measurableSet_GT _ _ _ (tol_lt _ k)).compl

lemma defect_shift (ha : 0 < Gen.spacing m n) (S : Config) (z x : Plane) :
    DefectAt m n ℓ R ε (S.shift z) (x + z) ↔ DefectAt m n ℓ R ε S x := by
  rw [defect_iff ha, defect_iff ha, S.mem_shift]
  refine and_congr_right fun _ => not_congr (exists_congr fun Q => ⟨fun h => ?_, fun h => GT_shift h z⟩)
  have h' := GT_shift h (-z)
  rwa [S.shift_shift, add_neg_cancel, S.shift_zero, add_neg_cancel_right] at h'

noncomputable def defectCount (m n ℓ R ε : ℝ) (B : Set Plane) (S : Config) : ℝ≥0∞ :=
  S.meas (B ∩ {x | DefectAt m n ℓ R ε S x})

theorem measurable_defectCount (ha : 0 < Gen.spacing m n) (hℓ : 0 < ℓ) (hR : 0 < R)
    {B : Set Plane} (hB : MeasurableSet B) :
    Measurable (defectCount m n ℓ R ε B) :=
  Config.measurable_meas_set (B := fun S : Config => B ∩ {x | DefectAt m n ℓ R ε S x})
    measurable_id ((measurable_snd hB).inter (measurableSet_defectAt ha hℓ hR))

theorem defect_le_density (m n ℓ R ε : ℝ) (P : Measure Config) :
    defectDensity m n ℓ R ε P ≤ density P :=
  lintegral_mono fun _ => measure_mono fun _ h => h.1

theorem defectCount_mean (ha : 0 < Gen.spacing m n) (hℓ : 0 < ℓ) (hR : 0 < R)
    (hs : Stationary P) (hd : density P ≠ ⊤) {B : Set Plane} (hB : MeasurableSet B) :
    ∫⁻ S, defectCount m n ℓ R ε B S ∂P = defectDensity m n ℓ R ε P * volume B := by
  classical
  let g : Config → Plane → ℝ≥0∞ := fun S => {x | DefectAt m n ℓ R ε S x}.indicator 1
  have hg : Measurable (Function.uncurry g) :=
    measurable_one.indicator (measurableSet_defectAt ha hℓ hR)
  have hinv : ∀ S : Config, ∀ z x, g (S.shift z) (x + z) = g S x := by
    intro S z x
    simp only [g, indicator, mem_ofPred_eq, defect_shift ha, Pi.one_apply]
  have he : ∀ (D : Set Plane) (S : Config), ∫⁻ x in D, g S x ∂S.meas =
      defectCount m n ℓ R ε D S := by
    intro D S
    have hm : MeasurableSet {x | DefectAt m n ℓ R ε S x} :=
      measurable_prodMk_left (measurableSet_defectAt ha hℓ hR)
    rw [show g S = _ from rfl, lintegral_indicator_one hm, Measure.restrict_apply hm, inter_comm]
    rfl
  have hf : ∫⁻ S, ∫⁻ x in Local.square 0 1, g S x ∂S.meas ∂P ≠ ⊤ := by
    simp only [he]
    exact ne_top_of_le_ne_top hd (defect_le_density m n ℓ R ε P)
  have h := campbell_eq hs hg hinv hf hB
  simp only [he] at h
  exact h

lemma defect_inner (ha : 0 < Gen.spacing m n) (hℓ : 0 < ℓ) (hR : 0 < R)
    {d L : ℝ} (hd : R * ℓ / Gen.spacing m n < d) {S : Config} {x : Plane}
    (hx : x ∈ innerSq 0 L d) (h : DefectAt m n ℓ R ε S x) :
    DefectAt m n ℓ R ε (S.inn (Local.square 0 L)) x := by
  let Λ := Local.square 0 L
  have hd0 : 0 ≤ d := le_trans (by positivity) hd.le
  obtain ⟨hxS, hbad⟩ := h
  have hxΛ : x ∈ Λ := innerSq_subset hd0 hx
  have hx' : x ∈ (S.inn Λ).1 := by rw [S.inn_carrier]; exact ⟨hxS, hxΛ⟩
  refine ⟨hx', ?_⟩
  rintro ⟨Q, π, hfit, hcover⟩
  let incl : (S.inn Λ).1 → S.1 := fun y => ⟨y.1, y.2.1⟩
  refine hbad ⟨Q, incl ∘ π, hfit, ?_⟩
  intro y hy
  have hyΛ : y.1 ∈ Λ := by
    by_contra h
    have h1 := le_norm_of_inner hx h
    have h2 : Gen.spacing m n / ℓ * ‖y.1 - x‖ ≤ R := by
      rw [← Real.norm_of_nonneg (div_pos ha hℓ).le, ← norm_smul, smul_sub]
      exact hy
    rw [div_mul_eq_mul_div, div_le_iff₀ hℓ] at h2
    rw [div_lt_iff₀ ha] at hd
    rw [norm_sub_rev] at h1
    nlinarith
  let y' : (S.inn Λ).1 := ⟨y.1, by rw [S.inn_carrier]; exact ⟨y.2, hyΛ⟩⟩
  obtain ⟨p, hp, hpy⟩ := hcover y' hy
  exact ⟨p, hp, congrArg incl hpy⟩

lemma defect_restrict (ha : 0 < Gen.spacing m n) (hℓ : 0 < ℓ) (hR : 0 < R)
    {d L : ℝ} (hd : R * ℓ / Gen.spacing m n < d) (S : Config) :
    defectCount m n ℓ R ε (innerSq 0 L d) S ≤
      defectCount m n ℓ R ε (Local.square 0 L) (S.inn (Local.square 0 L)) := by
  let Λ := Local.square 0 L
  have hd0 : 0 ≤ d := le_trans (by positivity) hd.le
  have hΛ := measurableSet_square (0 : Plane) L
  have hB : MeasurableSet {x | DefectAt m n ℓ R ε (S.inn Λ) x} :=
    measurable_prodMk_left (measurableSet_defectAt ha hℓ hR)
  unfold defectCount
  rw [S.meas_inn hΛ, Measure.restrict_apply (hΛ.inter hB)]
  refine measure_mono ?_
  rintro x ⟨hx, hxS⟩
  have hxΛ : x ∈ Λ := innerSq_subset hd0 hx
  exact ⟨⟨hxΛ, defect_inner ha hℓ hR hd hx hxS⟩, hxΛ⟩

end LJ.Exp
