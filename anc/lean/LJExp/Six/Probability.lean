import LJExp.Six.Cover
import LJExp.Six.Void
import LJExp.DefectMeasure

/-! # From the defect density to failure of a probe -/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local

variable {m n μ₁ μ₂ t ℓ q β D : ℝ} {S : Config} {P : Measure Config}

lemma clean_add {z : Plane} (u : Plane) (h : Clean ℓ q S z) :
    Clean ℓ q (S.shift u) (z + u) := by
  obtain ⟨x, hx, he, hs⟩ := h
  refine ⟨x + u, closest_add S u hx, hex_add S u he, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  simpa only [add_sub_add_right_eq_sub] using hs y hy

def bad (ℓ q : ℝ) (z : Plane) : Set Config := {S | ¬ Clean ℓ q S z}

lemma bad_meas (ℓ q : ℝ) (z : Plane) : MeasurableSet (bad ℓ q z) := by
  suffices h : MeasurableSet {S : Config | ∃ x ∈ S.1, IsClosest ℓ S.1 z x ∧
      Exp.HexAt ℓ q S.1 x ∧ ∀ y ∈ S.1, ‖y - x‖ ≤ 3 / 2 * ℓ → ‖y - x‖ ≤ 13 / 10 * ℓ} by
    have he : bad ℓ q z = {S : Config | ∃ x ∈ S.1, IsClosest ℓ S.1 z x ∧
        Exp.HexAt ℓ q S.1 x ∧ ∀ y ∈ S.1, ‖y - x‖ ≤ 3 / 2 * ℓ → ‖y - x‖ ≤ 13 / 10 * ℓ}ᶜ := by
      ext S
      exact not_congr ⟨fun ⟨x, hx, h'⟩ => ⟨x, hx.1, hx, h'⟩, fun ⟨x, _, h'⟩ => ⟨x, h'⟩⟩
    exact he ▸ h.compl
  apply exists_pt measurable_id
  refine (measurable_closest measurable_fst measurable_const measurable_snd).inter
    ((measurable_hex measurable_fst measurable_snd).inter ?_)
  apply all_pt measurable_fst
  simp only [imp_iff_not_or]
  have hm : Measurable fun p : (Config × Plane) × Plane => ‖p.2 - p.1.2‖ :=
    (measurable_snd.sub (measurable_snd.comp measurable_fst)).norm
  exact (measurableSet_le hm measurable_const).compl.union (measurableSet_le hm measurable_const)

lemma bad_shift (hs : Stationary P) (ℓ q : ℝ) (z : Plane) : P (bad ℓ q z) = P (bad ℓ q 0) := by
  have he : (Config.shift z) ⁻¹' bad ℓ q z = bad ℓ q 0 := by
    ext S
    apply not_congr
    constructor
    · intro h
      simpa only [Config.shift_shift, add_neg_cancel, Config.shift_zero] using clean_add (-z) h
    · intro h
      simpa only [zero_add] using clean_add z h
  conv_lhs => rw [← hs.shift z]
  rw [Measure.map_apply (Config.measurable_shift' _) (bad_meas _ _ _), he]

lemma failure_le (ha : 0 < Gen.spacing m n) (hl : 0 < ℓ) (hD : 2 ≤ D)
    (hq : q ≤ 1 / 100) {L M : ℕ} (hL : 2 * (L + 1 : ℝ) ≤ D * ℓ)
    (hM : 3 * ℓ ≤ M) (hML : L ≤ M) (hs : Stationary P) (hd : density P ≠ ⊤) :
    P (bad ℓ q 0) ≤ P (void L) + defectDensity m n ℓ (D * Gen.spacing m n)
      (q / 3 * Gen.spacing m n) P * volume (box M) := by
  let R := D * Gen.spacing m n
  let ε := q / 3 * Gen.spacing m n
  have hR : 0 < R := mul_pos (by linarith) ha
  let A := bad ℓ q 0 \ void L
  have hA : MeasurableSet A := (bad_meas _ _ _).diff (void_meas L)
  have point : ∀ S : Config, A.indicator (1 : Config → ℝ≥0∞) S ≤ defectCount m n ℓ R ε (box M) S := by
    intro S
    by_cases h : S ∈ A
    · rw [indicator_of_mem h, Pi.one_apply]
      by_contra! hlt
      have good (x) (hx : x ∈ S.1) (hxM : x ∈ box M) : reg ℓ D (q / 3) S x := by
        apply of_no_defect ha hl hx
        intro hbad
        have hsub : {x} ⊆ box M ∩ {x | Exp.DefectAt m n ℓ R ε S x} :=
          singleton_subset_iff.mpr ⟨hxM, hbad⟩
        exact hlt.not_ge ((meas_singleton hx).symm.le.trans (measure_mono hsub))
      obtain ⟨x, hx, hxL⟩ := (Config.meas_ne_zero_iff S (box L)).mp h.2
      have hxM : x ∈ box M := by
        have hml : (L : ℝ) ≤ M := by exact_mod_cast hML
        exact mem_box'.mpr fun i => by
          obtain ⟨a, b⟩ := mem_box'.mp hxL i
          constructor <;> linarith
      apply h.1
      refine clean_of_reg hl hD (r := q / 3) (by linarith) (by linarith)
        ⟨x, good x hx hxM, ?_⟩ (fun y hy hy' => good y hy (mem_box_of_norm ?_))
      · rw [zero_sub, norm_neg]
        apply le_trans _ hL
        apply norm_le_of_coord
        intro i
        obtain ⟨a, b⟩ := mem_box'.mp hxL i
        rw [abs_le]; constructor <;> linarith
      · rw [sub_zero] at hy'
        exact hy'.trans hM
    · rw [indicator_of_notMem h]; exact zero_le
  have hi := lintegral_mono (μ := P) point
  rw [lintegral_indicator_one hA, defectCount_mean ha hl hR hs hd (measurableSet_box M)] at hi
  have hsub : bad ℓ q 0 ⊆ void L ∪ A := fun _ h => or_iff_not_imp_left.mpr fun he => ⟨h, he⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_right hi _))

lemma spacing_floor (hn : 2 < n) (hm : n < m) (hμ : Gen.e m n < μ₂) :
    ∃ l : ℝ, 0 < l ∧ ∀ t : ℝ, 1 < t → muT m n t ≤ μ₂ → l ≤ ell m n t := by
  obtain ⟨s, ⟨hs, he⟩, _⟩ := exists_unique_t hn hm hμ
  refine ⟨ell m n s, ell_pos hn hm (by linarith), fun t ht hu => ?_⟩
  have hts : t ≤ s := by
    by_contra! h
    have h1 := muT_rate hn hm hs.le h.le
    have h2 := mul_pos (mul_pos (abs_e hn hm).2 (show 0 < m / 2 by linarith)) (sub_pos.mpr h)
    linarith
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith) hts (by exact neg_nonpos.mpr (by positivity)))
    (Gen.spacing_pos hn hm).le

/-- The failure estimate is uniform over probe positions, spacings, and states. -/
theorem bad_exp (hd : DefectUpper) (hn : 2 < n) (hm : n < m)
    (hμ : Gen.e m n < μ₁) (h12 : μ₁ ≤ μ₂) (hq : 0 < q) (hq' : q ≤ 1 / 100) :
    ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ t : ℝ, 1 < t → muT m n t ∈ Icc μ₁ μ₂ →
      ∀ P : Measure Config, IsGibbs m n β (muT m n t) P → ∀ z,
        P (bad (ell m n t) q z) ≤ ENNReal.ofReal (C * Real.exp (-c * β)) := by
  obtain ⟨L, A, d, hA, hd', hv⟩ := void_bound hn hm hμ
  obtain ⟨l, hₗ, hf⟩ := spacing_floor hn hm (hμ.trans_le h12)
  let D := max 2 (2 * (L + 1 : ℝ) / l)
  have hD : 2 ≤ D := le_max_left _ _
  have ha := Gen.spacing_pos hn hm
  let M := max L ⌈3 * Gen.spacing m n⌉₊
  obtain ⟨c, C, b, hc, hC, hb, hu⟩ := hd m n hn hm μ₁ μ₂ hμ h12
    (D * Gen.spacing m n) (q / 3 * Gen.spacing m n) (by positivity) (by positivity)
  refine ⟨min d c, A + C * (2 * M + 1 : ℝ) ^ 2, b, by positivity, by positivity, hb,
    fun β hβ t ht ht' P hP z => ?_⟩
  have hβ0 := hb.trans_le hβ
  have hs := gibbsStationary _ _ _ _ hn hm hβ0 P hP
  have hρ := Low.GB.density_ne_top hn hm (toLowGibbs hn hm hβ0 hP) hs hβ0
  have hl := ell_pos hn hm (show 0 < t by linarith)
  have hL := (div_le_iff₀ hₗ).mp (show 2 * (L + 1 : ℝ) / l ≤ D from le_max_right _ _)
  have hM : 3 * Gen.spacing m n ≤ M :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right L ⌈3 * Gen.spacing m n⌉₊))
  rw [bad_shift hs]
  refine (failure_le ha hl hD hq' (hL.trans (mul_le_mul_of_nonneg_left
    (hf t ht ht'.2) (by linarith))) ((mul_le_mul_of_nonneg_left (ell_le hn hm ht.le)
      (by norm_num : (0 : ℝ) ≤ 3)).trans hM) (le_max_left _ _) hs hρ).trans ?_
  refine (add_le_add (hv β _ hβ0.le ht'.1 P hP) (mul_le_mul_left (hu β hβ t ht ht' P hP).1 _)).trans ?_
  rw [volume_box, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
    (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [add_mul, mul_right_comm C]
  gcongr
  · exact min_le_left _ _
  · exact min_le_right _ _

end LJ.Exp.Six
