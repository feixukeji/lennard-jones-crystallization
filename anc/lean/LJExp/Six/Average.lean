import LJExp.Six.Sampling

/-! # Stationary averaging of the discrete rigidity estimate -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local

variable {P : Measure Config} {ℓ q U V : ℝ} {k N : ℕ} {p : Field Plane} {y : Plane}

def corrLoss (P : Measure Config) (ℓ q : ℝ) (y : Plane) :=
  1 - (∫ S, product ℓ q (ℓ • y) 0 S ∂P).re

lemma product_shift (hs : Stationary P) (ℓ q : ℝ) (z u : Plane) :
    ∫ S, product ℓ q (z + u) u S ∂P = ∫ S, product ℓ q z 0 S ∂P := by
  have h := integral_map (μ := P) (Config.measurable_shift' u).aemeasurable
    (product_meas ℓ q (z+u) u).aestronglyMeasurable
  rw [hs.shift] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun S => ?_)
  have hu := mark_add ℓ q S u 0
  rw [zero_add] at hu
  simp only [product, mark_add, hu]

lemma int_cells {f : Config → Field ℝ} (N : ℕ)
    (hf : ∀ i j, Integrable (fun S => f S i j) P) :
    Integrable (fun S => cells N (f S)) P ∧
      ∫ S, cells N (f S) ∂P = cells N (fun i j => ∫ S, f S i j ∂P) := by
  have h1 (i) := integrable_finsetSum (Finset.range N) fun j _ => hf i j
  unfold cells
  refine ⟨integrable_finsetSum _ fun i _ => h1 i, ?_⟩
  rw [integral_finsetSum _ fun i _ => h1 i]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hf i j

lemma loss_int (hs : Stationary P) (g : Grid ℓ q y k p) (N : ℕ) :
    Integrable (fun S => cells N (loss ℓ q S p k)) P ∧
    ∫ S, cells N (loss ℓ q S p k) ∂P = (N:ℝ)^2 * corrLoss P ℓ q y := by
  have := hs.prob
  have hi (i j) := product_integrable ℓ q (p (i+k) j) (p i j) P
  have h1 := int_cells (P := P) (f := fun S => loss ℓ q S p k) N
    fun i j => (integrable_const _).sub (hi i j).re
  refine ⟨h1.1, h1.2.trans ?_⟩
  have h2 (i j) : ∫ S, loss ℓ q S p k i j ∂P = corrLoss P ℓ q y := by
    unfold loss corrLoss
    change (∫ S, 1 - RCLike.re (product ℓ q (p (i+k) j) (p i j) S) ∂P) = _
    rw [integral_sub (integrable_const _) (hi i j).re, integral_const,
      probReal_univ, one_smul]
    change 1 - (∫ S, RCLike.re (product ℓ q (p (i+k) j) (p i j) S) ∂P) = _
    rw [integral_re (hi i j), g.1, product_shift hs]
    rfl
  simp only [h2, cells_const]

/-- The exceptional event is estimated using only the fixed tolerance `q`.
The squared errors on its complement can use arbitrarily small tolerances. -/
structure Control (P : Measure Config) (ℓ q U : ℝ) (e : Plane → Config → ℝ) : Prop where
  nn : ∀ z S, 0 ≤ e z S
  le : ∀ z S, e z S ≤ q
  clean : ∀ z S, Clean ℓ q S z → Clean ℓ (e z S) S z
  int : ∀ z, Integrable (fun S => e z S ^ 2) P
  mean : ∀ z, ∫ S, e z S ^ 2 ∂P ≤ U

variable {e : Plane → Config → ℝ}

lemma Control.cost_mean (h : Control P ℓ q U e) (p : Field Plane) (N k : ℕ) :
    let E := fun S => cells N (four (cost k (fun i j => e (p i j) S)))
    Integrable E P ∧ ∫ S, E S ∂P ≤ (N:ℝ)^2 * (8*U) := by
  let c := fun S => cost k (fun i j => e (p i j) S)
  have hc (i j) : Integrable (fun S => c S i j) P := (h.int _).add (h.int _)
  have hcm (i j) : ∫ S, c S i j ∂P ≤ 2 * U := by
    unfold c cost
    rw [integral_add (h.int _) (h.int _)]
    linarith [h.mean (p (i+k) j), h.mean (p i j)]
  have hi (i j) : Integrable (fun S => four (c S) i j) P :=
    (((hc _ _).add (hc _ _)).add (hc _ _)).add (hc _ _)
  have h1 := int_cells (P := P) (f := fun S => four (c S)) N hi
  refine ⟨h1.1, h1.2.le.trans ?_⟩
  rw [← cells_const]
  refine cells_mono fun i _ j _ => ?_
  unfold four
  rw [integral_add (((hc _ _).fun_add (hc _ _)).fun_add (hc _ _)) (hc _ _),
    integral_add ((hc _ _).fun_add (hc _ _)) (hc _ _), integral_add (hc _ _) (hc _ _)]
  linarith [hcm i j, hcm (i+1) j, hcm i (j+1), hcm (i+1) (j+1)]

lemma exception_meas (ℓ q : ℝ) (p : Field Plane) (k i j : ℕ) :
    MeasurableSet (exception ℓ q p k i j) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => bad_meas _ _ _

lemma exception_le [IsProbabilityMeasure P] (hv : ∀ z, P.real (bad ℓ q z) ≤ V)
    (p : Field Plane) (hk : 1 ≤ k) (i j : ℕ) :
    P.real (exception ℓ q p k i j) ≤ 6 * k * V := by
  let I := Finset.range (1+k+1)
  apply (measureReal_biUnion_finset_le I _).trans
  refine le_trans (b := ∑ _a ∈ I, ∑ _b ∈ Finset.range 2, V) ?_ ?_
  · refine Finset.sum_le_sum fun a _ => (measureReal_biUnion_finset_le _ _).trans ?_
    exact Finset.sum_le_sum fun b _ => hv (p (i+a) (j+b))
  · have hV : 0 ≤ V := measureReal_nonneg.trans (hv 0)
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    simp only [I, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
    nlinarith

lemma fails_int [IsProbabilityMeasure P] (hv : ∀ z, P.real (bad ℓ q z) ≤ V)
    (p : Field Plane) (hk : 1 ≤ k) (N : ℕ) :
    Integrable (fun S => cells N (fails ℓ q p k S)) P ∧
    ∫ S, cells N (fails ℓ q p k S) ∂P ≤ (N:ℝ)^2 * (6*k*V) := by
  have hi (i j) : Integrable (fun S => fails ℓ q p k S i j) P :=
    (integrable_const _).indicator (exception_meas _ _ _ _ _ _)
  obtain ⟨h1,h2⟩ := int_cells (f := fails ℓ q p k) N hi
  refine ⟨h1, h2.le.trans ?_⟩
  rw [← cells_const]
  refine cells_mono fun i _ j _ => ?_
  unfold fails
  rw [integral_indicator_one (exception_meas _ _ _ _ _ _)]
  exact exception_le hv p hk i j

lemma average (hs : Stationary P) (g : Grid ℓ q y k p) (hk : 1 ≤ k)
    (h : Control P ℓ q U e) (hv : ∀ z, P.real (bad ℓ q z) ≤ V)
    (hN : 0 < N) :
    corrLoss P ℓ q y ≤ 5120000 * k / N + 112000000000 * U + 30720012 * k^2 * V := by
  have := hs.prob
  let E := fun S => cells N (four (cost k (fun i j => e (p i j) S)))
  have h1 := loss_int hs g N
  have h2 := h.cost_mean p N k
  obtain ⟨hi,he⟩ := fails_int hv p hk N
  have h3 : ∫ S, cells N (loss ℓ q S p k) ∂P ≤
      ∫ S, (5120000 * N * k + 14000000000 * E S) +
        (5120002 * k) * cells N (fails ℓ q p k S) ∂P := by
    refine integral_mono h1.1 (((integrable_const _).add
      (h2.1.const_mul _)).add (hi.const_mul _)) fun S => ?_
    exact rigid (r := fun i j => e (p i j) S) g hk N (fun _ _ => h.nn _ _)
      (fun _ _ => h.le _ _) (fun _ _ => h.clean _ _)
  have hei : Integrable E P := h2.1
  rw [h1.2, integral_add ((integrable_const _).fun_add (hei.const_mul _)) (hi.const_mul _),
    integral_add (integrable_const _) (hei.const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul] at h3
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hN')
  have eq : (N:ℝ)^2 * (5120000 * k / N) = 5120000 * N * k := by field_simp
  have hb : ∫ S, E S ∂P ≤ (N:ℝ)^2 * (8*U) := h2.2
  rw [mul_add, mul_add, eq]
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) k)]

end LJ.Exp.Six
