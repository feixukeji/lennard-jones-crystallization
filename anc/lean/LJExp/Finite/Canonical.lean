import LJExp.Finite.Propagation

/-!
# Canonical comparison at fixed particle number

The partition function uses `1/N!` and the mean uses the ordered integrals.
In particular no entropy term `log N!` is lost. `Comparison` records the two
estimates required from the trial and the cutting argument, at the *same*
reference free energy. It is an input to the comparison theorem.
-/

open MeasureTheory Set Filter

namespace LJ.Exp.Finite

open LowStatement (partition confs)

variable {κ : Type} {N : ℕ} {β θ C E K B u A : ℝ} {Λ : Set Plane}
  {U H f : (Fin N → Plane) → ℝ}

lemma card_le (P : Fin N → Prop) : (Nat.card {i // P i} : ℝ) ≤ N := by
  have h := Nat.card_le_card_of_injective (fun i : {i // P i} => i.1) Subtype.val_injective
  rw [Nat.card_fin] at h
  exact_mod_cast h

lemma fraction_le_one (P : Fin N → Prop) : (Nat.card {i // P i} : ℝ) / N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [h]
  · exact (div_le_one (by positivity)).mpr (card_le P)

lemma hexCount_le (τ : ℝ) (y : κ → Plane) (rep : Fin N → κ) : hexCount τ y rep ≤ N :=
  card_le _

lemma measurable_hexagonal {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [Countable κ] (τ : ℝ) (y : X → κ → Plane) (hy : ∀ i, Continuous fun x => y x i) (i : κ) :
    MeasurableSet {x | Local.Hexagonal τ (y x) i} := by
  classical
  have he : {x | Local.Hexagonal τ (y x) i} =
      ⋃ ν : Fin 6 → κ, {x | Local.HexAt τ (y x) i ν} := by
    ext x; simp [Local.Hexagonal]
  rw [he]
  refine MeasurableSet.iUnion fun ν => ?_
  by_cases hne : ∀ k, ν k ≠ i
  swap
  · have hem : {x | Local.HexAt τ (y x) i ν} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hne hx.ne
    rw [hem]
    exact MeasurableSet.empty
  have e : {x | Local.HexAt τ (y x) i ν} =
      (⋂ j : κ, {x | j ≠ i → ‖y x j - y x i‖ ≤ 13 / 10 * aLJ → ∃ k, ν k = j}) ∩
      (⋂ k, {x | |‖y x (ν k) - y x i‖ ^ 2 - aLJ ^ 2| ≤ τ * aLJ ^ 2}) ∩
      (⋂ k, {x | |‖y x (ν (k + 1)) - y x (ν k)‖ ^ 2 - aLJ ^ 2| ≤ τ * aLJ ^ 2}) ∩
      (⋂ k, {x | 0 < Local.cross (y x (ν k) - y x i) (y x (ν (k + 1)) - y x i)}) := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨⟨⟨h.cover, h.len⟩, h.side⟩, h.ccw⟩,
      fun h => ⟨hne, h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter
    (MeasurableSet.iInter fun j => ?_) (MeasurableSet.iInter fun k => ?_))
    (MeasurableSet.iInter fun k => ?_)) (MeasurableSet.iInter fun k => ?_)
  · by_cases hj : j = i
    · simp [hj]
    by_cases hj' : ∃ k, ν k = j
    · simp [hj']
    simp only [hj, ne_eq, not_false_eq_true, true_implies, hj', imp_false, not_le]
    exact (isOpen_lt continuous_const ((hy j).sub (hy i)).norm).measurableSet
  · exact (isClosed_le ((((hy _).sub (hy _)).norm.pow 2).sub continuous_const).abs
      continuous_const).measurableSet
  · exact (isClosed_le ((((hy _).sub (hy _)).norm.pow 2).sub continuous_const).abs
      continuous_const).measurableSet
  · refine (isOpen_lt continuous_const ?_).measurableSet
    unfold Local.cross
    have h1 := (hy (ν k)).sub (hy i)
    have h2 := (hy (ν (k + 1))).sub (hy i)
    fun_prop

lemma measurable_hexCount {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [Countable κ] (τ : ℝ) (y : X → κ → Plane) (hy : ∀ i, Continuous fun x => y x i) (rep : Fin N → κ) :
    Measurable (fun x => hexCount τ (y x) rep) := by
  classical
  have e : (fun x => hexCount τ (y x) rep) =
      fun x => ∑ i, if Local.Hexagonal τ (y x) (rep i) then (0 : ℝ) else 1 := by
    funext x
    rw [hexCount, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole]
    simp only [ite_not]
  rw [e]
  exact Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (measurable_hexagonal τ y hy _) measurable_const measurable_const

lemma canonMean_le_one (β : ℝ) (Λ : Set Plane) (U : (Fin N → Plane) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : canonMean β Λ U f ≤ 1 := by
  let W := fun x => Real.exp (-β * U x)
  change (∫ x in confs Λ N, f x * W x) / (∫ x in confs Λ N, W x) ≤ 1
  have hp : 0 ≤ ∫ x in confs Λ N, W x := integral_nonneg (fun _ => (Real.exp_pos _).le)
  rcases hp.eq_or_lt with h | h
  · rw [← h, div_zero]; exact zero_le_one
  have hi : IntegrableOn W (confs Λ N) := by
    by_contra hn
    exact h.ne' (integral_undef hn)
  refine (div_le_one h).mpr (integral_mono_of_nonneg
    (Eventually.of_forall fun x => mul_nonneg (hf x).1 (Real.exp_pos _).le) hi ?_)
  exact Eventually.of_forall fun x => mul_le_of_le_one_left (Real.exp_pos _).le (hf x).2

/-- A fixed-number trial lower bound and a reward upper bound, with
`F = β Φ - β m_t N` after removing the common tilt. -/
def Comparison (β θ C E : ℝ) (Λ : Set Plane) {N : ℕ} (U H : (Fin N → Plane) → ℝ) : Prop :=
  ∃ F : ℝ, Real.exp (F - C * β * N * E) ≤ partition β Λ U ∧
    Real.log (partition β Λ U) + θ * β * canonMean β Λ U H ≤ F + C * β * N * E

lemma Comparison.positive (h : Comparison β θ C E Λ U H) :
    0 < ∫ x in confs Λ N, Real.exp (-β * U x) := by
  obtain ⟨F, hl, -⟩ := h
  exact pos_of_mul_pos_right ((Real.exp_pos _).trans_le hl) (by positivity)

lemma Comparison.hex (h : Comparison β θ C E Λ U H) (hθ : 0 < θ) (hβ : 0 < β) :
    canonMean β Λ U H ≤ (2 * C / θ) * N * E := by
  obtain ⟨F, hl, hu⟩ := h
  have hlog := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_exp] at hlog
  refine le_of_mul_le_mul_left ?_ (mul_pos hθ hβ)
  rw [show θ * β * (2 * C / θ * N * E) = 2 * (C * β * N * E) by field_simp]
  linarith

/-- Transfer a pointwise count estimate to the canonical law. -/
lemma Comparison.mean (h : Comparison β θ C E Λ U H) (hθ : 0 < θ) (hβ : 0 < β)
    (hN : 1 ≤ N) (hK : 0 ≤ K)
    (hH : Measurable H) (hh : ∀ x, 0 ≤ H x ∧ H x ≤ N) (hf : ∀ x, 0 ≤ f x)
    (hpt : ∀ᵐ x ∂volume.restrict (confs Λ N), f x * N ≤ K * H x + B) :
    canonMean β Λ U f ≤ K * (2 * C / θ) * E + B / N := by
  let W := fun x => Real.exp (-β * U x)
  let μ := (volume : Measure (Fin N → Plane)).restrict (confs Λ N)
  have hp : 0 < ∫ x, W x ∂μ := h.positive
  have hi : Integrable W μ := by
    by_contra hn
    exact hp.ne' (integral_undef hn)
  have hI : Integrable (fun x => H x * W x) μ := by
    refine (hi.const_mul (N : ℝ)).mono' (hH.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hh x).1 (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (hh x).2 (Real.exp_pos _).le
  have h1 : ∫ x, (N : ℝ) * (f x * W x) ∂μ ≤
      ∫ x, K * (H x * W x) + B * W x ∂μ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hf x) (Real.exp_pos _).le))
      ((hI.const_mul K).add (hi.const_mul B)) ?_
    filter_upwards [hpt] with x hx
    have h2 := mul_le_mul_of_nonneg_right hx (show 0 ≤ W x from (Real.exp_pos _).le)
    linarith
  rw [integral_const_mul, integral_add (hI.const_mul _) (hi.const_mul _),
    integral_const_mul, integral_const_mul] at h1
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (N : ℝ) * canonMean β Λ U f ≤ K * canonMean β Λ U H + B := by
    change (N : ℝ) * ((∫ x, f x * W x ∂μ) / (∫ x, W x ∂μ)) ≤
      K * ((∫ x, H x * W x ∂μ) / (∫ x, W x ∂μ)) + B
    rw [← mul_div_assoc, ← mul_div_assoc, div_add' _ _ _ hp.ne',
      div_le_div_iff_of_pos_right hp]
    exact h1
  refine le_of_mul_le_mul_left (h2.trans ?_) hN'
  rw [mul_add, mul_div_cancel₀ _ hN'.ne']
  linarith [mul_le_mul_of_nonneg_left (h.hex hθ hβ) hK]

end LJ.Exp.Finite
