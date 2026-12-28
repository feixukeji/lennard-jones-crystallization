import LJExp.SuperBox
import LJExp.Shift
import Mathlib.MeasureTheory.Covering.Vitali

/-! # Existence and compactness of Gibbs states: invariant laws with finite second moments give full mass to the tempered configurations

The maximal inequality for the averages over squares, by Vitali's covering lemma.
Adapted from `LJLow/GinJ.lean` of the low-temperature project, with the grid and
counts of `LJExp`. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace LJ.Exp.Maximal
open LJ LJ.Local

lemma mem_ctr {r : ℤ × ℤ} {l : ℕ} :
    r ∈ boxR l ↔ (-(l : ℤ) ≤ r.1 ∧ r.1 ≤ l) ∧ (-(l : ℤ) ≤ r.2 ∧ r.2 ≤ l) := by
  simp only [boxR, Finset.mem_product, Finset.mem_Icc]

lemma cnt_shift (S : Config) (q r : ℤ × ℤ) : cnt (S.shift (intPt (-q))) r = cnt S (r + q) := by
  have h : ∀ (T : Config) (r : ℤ × ℤ), cnt T r = ∫⁻ y, (Local.square (intPt r) 1).indicator 1 y ∂T.meas := fun T r => (lintegral_indicator_one (measurableSet_square _ _)).symm
  rw [h, h, Config.meas_shift]
  refine lintegral_congr fun y => ?_
  have e : y + intPt (-q) ∈ Local.square (intPt r) 1 ↔ y ∈ Local.square (intPt (r + q)) 1 := by
    refine forall_congr' fun i => ?_
    fin_cases i <;> simp [intPt, add_right_comm]
  by_cases h1 : y ∈ Local.square (intPt (r + q)) 1
  · rw [indicator_of_mem h1, indicator_of_mem (e.mpr h1)]; rfl
  · rw [indicator_of_notMem h1, indicator_of_notMem fun h2 => h1 (e.mp h2)]

lemma card_ctr (l : ℕ) : (boxR l).card = (2 * l + 1) ^ 2 := by
  unfold boxR
  rw [Finset.card_product, Int.card_Icc, pow_two]
  congr 1 <;> omega

/-- The sum of the squares of the particle numbers in the square of side `2l+1` around `q`. -/
noncomputable def sq2 (S : Config) (q : ℤ × ℤ) (l : ℕ) : ℝ≥0∞ := ∑ r ∈ boxR l, cnt S (r + q) ^ 2

/-- The exceptional event. -/
def bad (C L : ℕ) : Set Config := {S | ∃ l ≤ L, (C : ℝ≥0∞) * (2 * l + 1) ^ 2 < sq2 S 0 l}

lemma measurable_sq2 (q : ℤ × ℤ) (l : ℕ) : Measurable fun S : Config => sq2 S q l :=
  Finset.measurable_fun_sum _ fun r _ => (measurable_cnt (r + q)).pow_const 2

lemma bad_meas (C L : ℕ) : MeasurableSet (bad C L) := by
  have e : bad C L = ⋃ l ∈ Finset.range (L + 1), {S | (C : ℝ≥0∞) * (2 * l + 1) ^ 2 < sq2 S 0 l} := by
    ext S; simp only [bad, Set.mem_ofPred_eq, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, exists_prop]
  rw [e]
  exact MeasurableSet.biUnion (to_countable _) fun l _ => measurableSet_lt measurable_const (measurable_sq2 0 l)

lemma mem_bad {C L : ℕ} {S : Config} {q : ℤ × ℤ} : S.shift (intPt (-q)) ∈ bad C L ↔ ∃ l ≤ L, (C : ℝ≥0∞) * (2 * l + 1) ^ 2 < sq2 S q l := by
  have h : ∀ l, sq2 (S.shift (intPt (-q))) 0 l = sq2 S q l := fun l => by unfold sq2; simp only [cnt_shift, add_zero]
  simp only [bad, Set.mem_ofPred_eq, h]

lemma mem_cball {q p : ℤ × ℤ} {l : ℕ} : p ∈ Metric.closedBall q (l : ℝ) ↔ p - q ∈ boxR l := by
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Int.dist_eq, Int.dist_eq, mem_ctr, ← abs_le, ← abs_le]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- **Covering**: the number of exceptional centres. -/
lemma cover (S : Config) (C L : ℕ) [DecidablePred fun q => S.shift (intPt (-q)) ∈ bad C L] :
    (C : ℝ≥0∞) * ((boxR L).filter fun q => S.shift (intPt (-q)) ∈ bad C L).card ≤ 25 * ∑ r ∈ boxR (2 * L), cnt S r ^ 2 := by
  classical
  set W := (boxR L).filter fun q => S.shift (intPt (-q)) ∈ bad C L with hW
  have h1 : ∀ q : ℤ × ℤ, ∃ l : ℕ, q ∈ W → l ≤ L ∧ (C : ℝ≥0∞) * (2 * l + 1) ^ 2 < sq2 S q l := fun q => by
    by_cases hq : q ∈ W
    · obtain ⟨l, hl⟩ := mem_bad.mp (Finset.mem_filter.mp hq).2
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose l hl using h1
  obtain ⟨u, huW, hud, huc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall (W : Set (ℤ × ℤ)) (fun q => q) (fun q => (l q : ℝ)) L
    (fun q hq => by exact_mod_cast (hl q hq).1) 5 (by norm_num)
  have huf : u.Finite := W.finite_toSet.subset huW
  set u' := huf.toFinset with hu'
  have hu : ∀ q, q ∈ u' ↔ q ∈ u := fun q => huf.mem_toFinset
  have h2 : W ⊆ u'.biUnion fun q => (boxR (5 * l q)).image (· + q) := fun q hq => by
    obtain ⟨p, hp, hpq⟩ := huc q hq
    have h3 := hpq (Metric.mem_closedBall_self (Nat.cast_nonneg _))
    have e : (5 : ℝ) * (l p : ℝ) = ((5 * l p : ℕ) : ℝ) := by push_cast; ring
    simp only [e] at h3
    rw [mem_cball] at h3
    exact Finset.mem_biUnion.mpr ⟨p, (hu p).mpr hp, Finset.mem_image.mpr ⟨q - p, h3, sub_add_cancel q p⟩⟩
  have h3 : W.card ≤ ∑ q ∈ u', 25 * (2 * l q + 1) ^ 2 := by
    refine (Finset.card_le_card h2).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ => Finset.card_image_le.trans ?_))
    rw [card_ctr]
    calc (2 * (5 * l q) + 1) ^ 2 ≤ (5 * (2 * l q + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = _ := by ring
  have h4 : ∑ q ∈ u', sq2 S q (l q) ≤ ∑ r ∈ boxR (2 * L), cnt S r ^ 2 := by
    have e : ∀ q, sq2 S q (l q) = ∑ r ∈ (boxR (l q)).image (· + q), cnt S r ^ 2 := fun q => by
      unfold sq2; rw [Finset.sum_image fun a _ b _ h => add_right_cancel h]
    simp only [e]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset fun r hr => ?_
      obtain ⟨q, hq, hr⟩ := Finset.mem_biUnion.mp hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
      have hqW := huW ((hu q).mp hq)
      have a1 := (hl q hqW).1
      have a2 := mem_ctr.mp (Finset.mem_filter.mp hqW).1
      rw [mem_ctr] at hp ⊢
      simp only [Prod.fst_add, Prod.snd_add]; push_cast; omega
    · intro q hq p hp hne
      have h5 := hud ((hu q).mp hq) ((hu p).mp hp) hne
      refine Finset.disjoint_left.mpr fun r hr hr' => ?_
      have k : ∀ q, r ∈ (boxR (l q)).image (· + q) → r ∈ Metric.closedBall q (l q : ℝ) := fun q h => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        rw [mem_cball, add_sub_cancel_right]; exact hp
      exact Set.disjoint_left.mp h5 (k q hr) (k p hr')
  calc (C : ℝ≥0∞) * W.card ≤ C * ((∑ q ∈ u', 25 * (2 * l q + 1) ^ 2 : ℕ) : ℝ≥0∞) := by gcongr
    _ = 25 * ∑ q ∈ u', (C : ℝ≥0∞) * (2 * l q + 1) ^ 2 := by
      push_cast; rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    _ ≤ 25 * ∑ q ∈ u', sq2 S q (l q) := by
      gcongr with q hq; exact (hl q (huW ((hu q).mp hq))).2.le
    _ ≤ _ := by gcongr

variable {Q : Measure Config}

lemma bad_le [IsProbabilityMeasure Q] (hinv : ∀ r : ℤ × ℤ, Q.map (Config.shift (intPt r)) = Q) {M : ℝ≥0∞} (hM : ∀ r, ∫⁻ S, cnt S r ^ 2 ∂Q ≤ M) (C L : ℕ) : C * Q (bad C L) ≤ 100 * M := by
  classical
  have h1 : ∀ q, ∫⁻ S, (bad C L).indicator 1 (S.shift (intPt (-q))) ∂Q = Q (bad C L) := fun q => by
    have hm := Config.measurable_shift' (intPt (-q))
    rw [← lintegral_map (measurable_one.indicator (bad_meas C L)) hm, hinv, lintegral_indicator_one (bad_meas C L)]
  have hmi : ∀ q, Measurable fun S : Config => (bad C L).indicator (1 : Config → ℝ≥0∞) (S.shift (intPt (-q))) := fun q =>
    (measurable_one.indicator (bad_meas C L)).comp (Config.measurable_shift' _)
  have h2 : ∫⁻ S, (C : ℝ≥0∞) * ∑ q ∈ boxR L, (bad C L).indicator (1 : Config → ℝ≥0∞) (S.shift (intPt (-q))) ∂Q ≤ ∫⁻ S, 25 * ∑ r ∈ boxR (2 * L), cnt S r ^ 2 ∂Q := by
    refine lintegral_mono fun S => (le_of_eq ?_).trans (cover S C L)
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : S.shift (intPt (-q)) ∈ bad C L <;> simp [h]
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun q _ => hmi q), lintegral_finsetSum _ (fun q _ => hmi q), Finset.sum_congr rfl fun q _ => h1 q,
    lintegral_const_mul _ (Finset.measurable_fun_sum _ fun r _ => (measurable_cnt r).pow_const 2), lintegral_finsetSum _ (fun r _ => (measurable_cnt r).pow_const 2),
    Finset.sum_const, card_ctr, nsmul_eq_mul] at h2
  have h3 : ∑ r ∈ boxR (2 * L), ∫⁻ S, cnt S r ^ 2 ∂Q ≤ ((2 * (2 * L) + 1) ^ 2 : ℕ) * M := by
    refine (Finset.sum_le_sum fun r _ => hM r).trans (le_of_eq ?_)
    rw [Finset.sum_const, card_ctr, nsmul_eq_mul]
  have h4 : (((2 * (2 * L) + 1) ^ 2 : ℕ) : ℝ≥0∞) ≤ 4 * ((2 * L + 1) ^ 2 : ℕ) := by
    have : (2 * (2 * L) + 1) ^ 2 ≤ 4 * (2 * L + 1) ^ 2 := by
      calc (2 * (2 * L) + 1) ^ 2 ≤ (2 * (2 * L + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = _ := by ring
    exact_mod_cast this
  set N : ℝ≥0∞ := (((2 * L + 1) ^ 2 : ℕ) : ℝ≥0∞) with hN
  have hN0 : N ≠ 0 := by rw [hN]; exact_mod_cast (by positivity : (2 * L + 1) ^ 2 ≠ 0)
  have hNt : N ≠ ⊤ := ENNReal.natCast_ne_top _
  have h5 : N * (C * Q (bad C L)) ≤ N * (100 * M) := by
    calc N * (C * Q (bad C L)) = C * (N * Q (bad C L)) := by ring
      _ ≤ _ := h2
      _ ≤ 25 * (4 * N * M) := by gcongr; exact h3.trans (by gcongr)
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_right hN0 hNt).mp h5

/-- **Invariant laws with finite second moments are carried by the tempered configurations.** -/
theorem tempered_of_inv [IsProbabilityMeasure Q] (hinv : ∀ r : ℤ × ℤ, Q.map (Config.shift (intPt r)) = Q) {M : ℝ≥0∞} (hMt : M ≠ ⊤) (hM : ∀ r, ∫⁻ S, cnt S r ^ 2 ∂Q ≤ M) :
    ∀ᵐ S ∂Q, Tempered S := by
  have h1 : ∀ C : ℕ, C * Q (⋃ L, bad C L) ≤ 100 * M := fun C => by
    have hmono : Monotone fun L => bad C L := fun L L' h S hS => by
      obtain ⟨l, hl, h'⟩ := hS
      exact ⟨l, hl.trans h, h'⟩
    rw [hmono.measure_iUnion, ENNReal.mul_iSup]
    exact iSup_le fun L => bad_le hinv hM C L
  rw [ae_iff]
  have h2 : ∀ C : ℕ, {S : Config | ¬ Tempered S} ⊆ ⋃ L, bad C L := fun C S hS => by
    have h3 : ¬ ∃ C : ℕ, ∀ l : ℕ, ∑ r ∈ boxR l, cnt S r ^ 2 ≤ C * (2 * l + 1) ^ 2 := hS
    push Not at h3
    obtain ⟨l, hl⟩ := h3 C
    refine mem_iUnion.mpr ⟨l, l, le_rfl, ?_⟩
    unfold sq2; simpa only [add_zero] using hl
  have h4 : ∀ C : ℕ, 0 < C → Q {S : Config | ¬ Tempered S} ≤ (C : ℝ≥0∞)⁻¹ * (100 * M) := fun C hC => by
    have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
    refine (measure_mono (h2 C)).trans ?_
    calc Q (⋃ L, bad C L) = (C : ℝ≥0∞)⁻¹ * (C * Q (⋃ L, bad C L)) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hC0 (ENNReal.natCast_ne_top C), one_mul]
      _ ≤ _ := mul_le_mul_right (h1 C) _
  have h5 : Tendsto (fun C : ℕ => (C : ℝ≥0∞)⁻¹ * (100 * M)) atTop (𝓝 (0 * (100 * M))) :=
    ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr (by finiteness))
  rw [zero_mul] at h5
  refine le_antisymm (ge_of_tendsto h5 ?_) zero_le
  filter_upwards [eventually_gt_atTop 0] with C hC using h4 C hC

end LJ.Exp.Maximal
