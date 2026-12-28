import LJExp.PressureSize.Tiles

/-! # The cost of removing interactions between tiles

The attraction of a tile by its complement bounds the loss even when the complement
contains extra particles beyond the large square. Positive cross interactions help.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LJ.Exp.PressureSize

open LJ LJ.Local LJ.Low

variable {m n β μ L D : ℝ} {k : ℕ}

lemma attr_shift (D n L : ℝ) (S : Config) (z : Plane) :
    GB.attr D n L (S.shift (-z)) =
      ∫⁻ x in Local.square z L, GB.nbr D n (S.out (Local.square z L)) x ∂S.meas := by
  rw [GB.attr, shift_out, zero_sub, neg_neg, ← lintegral_indicator (measurableSet_square 0 L),
    S.meas_shift, ← lintegral_indicator (measurableSet_square z L)]
  refine lintegral_congr fun x => ?_
  have hx : x + -z ∈ Local.square 0 L ↔ x ∈ Local.square z L := by
    rw [add_mem_square, zero_sub, neg_neg]
  by_cases h : x ∈ Local.square z L
  · rw [indicator_of_mem (hx.mpr h), indicator_of_mem h, GB.nbr, GB.nbr, Config.meas_shift]
    exact lintegral_congr fun y => by rw [add_sub_add_right_eq_sub]
  · rw [indicator_of_notMem (mt hx.mp h), indicator_of_notMem h]

private lemma subset_sum {S : Config} {X : Finset Plane} (hX : (X : Set Plane) ⊆ S.1)
    {Q : Set Plane} (hmQ : MeasurableSet Q) [DecidablePred (· ∈ Q)] (f : Plane → ℝ≥0∞) :
    ∑ x ∈ X.filter (· ∈ Q), f x ≤ ∫⁻ x in Q, f x ∂S.meas := by
  have sub : (↑(X.filter (· ∈ Q)) : Set Plane) ⊆ Q ∩ S.1 := by
    intro x hx
    obtain ⟨hx, hq⟩ := Finset.mem_filter.mp hx
    exact ⟨hq, hX hx⟩
  rw [Config.meas, Measure.restrict_restrict hmQ]
  refine le_trans (le_of_eq ?_) (lintegral_mono_set sub)
  rw [lintegral_finset]
  simp

open Classical in
private lemma one_tile (hD : 0 < D) (hV : ∀ v : Plane, -(D * dcy n v) ≤ Gen.V m n ‖v‖)
    {S : Config} {X : Finset Plane} (hX : (X : Set Plane) ⊆ S.1) {z : Plane}
    (hA : GB.attr D n L (S.shift (-z)) ≠ ⊤) :
    EF m n (X.filter (· ∈ Local.square z L)) ≤
      1 / 2 * (∑ x ∈ X.filter (· ∈ Local.square z L), ∑ y ∈ X, Gen.V m n ‖x - y‖) +
        (GB.attr D n L (S.shift (-z))).toReal := by
  classical
  let Q := Local.square z L
  let Y := X.filter (· ∈ Q)
  let Z := X.filter (· ∉ Q)
  let W := ∑ x ∈ Y, ∑ y ∈ Z, D * dcy n (x - y)
  have h0 (x y : Plane) : 0 ≤ D * dcy n (x - y) := mul_nonneg hD.le (dcy_pos _ _).le
  have hW : 0 ≤ W := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => h0 x y
  have hmQ : MeasurableSet Q := measurableSet_square _ _
  have hcost : ENNReal.ofReal W ≤ GB.attr D n L (S.shift (-z)) := by
    rw [attr_shift, ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => h0 x y]
    refine le_trans ?_ (subset_sum hX hmQ (GB.nbr D n (S.out Q)))
    refine Finset.sum_le_sum fun x _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => h0 x y, GB.nbr, S.meas_out hmQ]
    exact subset_sum hX hmQ.compl (fun y => ENNReal.ofReal (D * dcy n (x - y)))
  have hreal := ENNReal.toReal_mono hA hcost
  rw [ENNReal.toReal_ofReal hW] at hreal
  have hsplit : (∑ x ∈ Y, ∑ y ∈ Y, Gen.V m n ‖x - y‖) ≤
      (∑ x ∈ Y, ∑ y ∈ X, Gen.V m n ‖x - y‖) + W := by
    unfold W
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have e : (∑ y ∈ Y, Gen.V m n ‖x - y‖) + (∑ y ∈ Z, Gen.V m n ‖x - y‖) =
        ∑ y ∈ X, Gen.V m n ‖x - y‖ :=
      Finset.sum_filter_add_sum_filter_not X (· ∈ Q) _
    have h := Finset.sum_le_sum fun y (_ : y ∈ Z) => hV (x - y)
    rw [Finset.sum_neg_distrib] at h
    linarith only [e, h]
  change EF m n Y ≤ 1 / 2 * (∑ x ∈ Y, ∑ y ∈ X, Gen.V m n ‖x - y‖) + _
  unfold EF
  linarith only [hsplit, hreal, hW]

noncomputable def tileAttr (D n L : ℝ) (k : ℕ) (S : Config) : ℝ≥0∞ :=
  ∑ i ∈ box0 k, GB.attr D n L (S.shift (-(L • intPt i)))

lemma measurable_tileAttr (D n L : ℝ) (k : ℕ) : Measurable (tileAttr D n L k) :=
  Finset.measurable_fun_sum _ fun _ _ =>
    (GB.measurable_attr D n L).comp (Config.measurable_shift' _)

open Classical in
noncomputable def tileLog (m n β μ L : ℝ) (k : ℕ) (X : Finset Plane) : ℝ :=
  ∑ i ∈ box0 k, β * (μ * (X.filter (· ∈ tile L i)).card - EF m n (X.filter (· ∈ tile L i)))

lemma tileWeight_eq (m n β μ L : ℝ) (k : ℕ) (X : Finset Plane) :
    tileWeight m n β μ L k X = ENNReal.ofReal (Real.exp (tileLog m n β μ L k X)) := by
  classical
  unfold tileWeight tileLog gW
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]

lemma tileLog_bound (hD : 0 < D) (hV : ∀ v : Plane, -(D * dcy n v) ≤ Gen.V m n ‖v‖)
    (hb : 0 < β) (μ : ℝ) (hL : 0 < L) {S : Config} {X : Finset Plane}
    (hX : (X : Set Plane) ⊆ Local.square 0 (k * L)) (hS : (X : Set Plane) ⊆ S.1)
    (hA : tileAttr D n L k S ≠ ⊤) :
    β * (μ * X.card - EF m n X) ≤ tileLog m n β μ L k X + β * (tileAttr D n L k S).toReal := by
  classical
  have ht := ENNReal.sum_ne_top.mp hA
  have h := Finset.sum_le_sum fun i (hi : i ∈ box0 k) => one_tile hD hV hS (ht i hi)
  change (∑ i ∈ box0 k, EF m n (X.filter (· ∈ tile L i))) ≤
    ∑ i ∈ box0 k, (1 / 2 * (∑ x ∈ X.filter (· ∈ tile L i), ∑ y ∈ X, Gen.V m n ‖x - y‖) +
      (GB.attr D n L (S.shift (-(L • intPt i)))).toReal) at h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_tiles hL hX] at h
  have hc := sum_tiles hL hX (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  rw [tileLog, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hc, tileAttr,
    ENNReal.toReal_sum ht, EF]
  linarith only [mul_le_mul_of_nonneg_left h hb.le]

end LJ.Exp.PressureSize
