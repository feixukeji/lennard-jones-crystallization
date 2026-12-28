import LJExp.Subgrad.Energy
import LJLow.ProofGibbs

/-!
# Changing both Gibbs parameters in a square

Write `U = E + W/2` for the energy rooted in the square, where `E` counts internal
pairs once and `W` is the signed interaction with the exterior. The change of weight is

`-β' E + β (E + W) = (β - β') U + (β + β') W / 2`.

The last coefficient is positive for both directions of the temperature change. Thus a
lower bound for `W` suffices; only the attraction across the boundary needs an estimate.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp.Subgrad

open LJ LJ.Local LJ.Low LJ.LowStatement

variable {m n β μ β' μ' L D : ℝ} {P : Measure Config}

/-- Decompose the sum rooted in the window after inserting a tuple in the DLR equation. -/
lemma rootedEnergy_add (hn : 2 < n) (hm : n < m) (S : Config) {N : ℕ} {x : Fin N → Plane}
    (hxi : Function.Injective x) (hx : ∀ i, x i ∈ Local.square 0 L)
    (hnb : ∀ i, nb n (S.out (Local.square 0 L)) (x i) ≠ ⊤) :
    rootedEnergy m n L ((S.out (Local.square 0 L)).add x) =
      Gen.energy m n x + outerV m n x (S.out (Local.square 0 L)) / 2 := by
  let ξ := S.out (Local.square 0 L)
  have hξ : ∀ i, x i ∉ ξ.1 := fun i h => h.2 (hx i)
  have hi : (ξ.add x).inn (Local.square 0 L) = cf x := Config.ext' (Config.inn_add hx)
  have hw : ∀ i, wx m n (ξ.add x) (x i) =
      wx m n ξ (x i) + ∑ j, Gen.V m n (dist (x i) (x j)) :=
    fun i => wx_jn hn hm (hnb i) hxi hξ
  have he : ∑ i, ∑ j, Gen.V m n (dist (x i) (x j)) = 2 * Gen.energy m n x := by
    rw [← Gen.sum_offdiag_eq_two_energy]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [h, dist_self, V_zero hn hm]
    · rfl
  change rootedEnergy m n L (ξ.add x) = Gen.energy m n x + outerV m n x ξ / 2
  rw [rootedEnergy, hi, tsum_cf hxi]
  simp only [hw, Finset.sum_add_distrib, he]
  unfold wx outerV
  ring

lemma nb_ne_top_of_nbr (hD : 0 < D) {ξ : Config} {x : Plane}
    (h : GB.nbr D n ξ x ≠ ⊤) : nb n ξ x ≠ ⊤ := by
  have e : GB.nbr D n ξ x = ENNReal.ofReal D * nb n ξ x := by
    unfold GB.nbr nb
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun _ => ENNReal.ofReal_mul hD.le
  intro ht
  apply h
  rw [e, ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hD).ne']

/-- The tangent inequality `u+1 ≤ exp u`, integrated against the original Gibbs state. -/
private lemma mean_nonpos [IsProbabilityMeasure P] {u : Config → ℝ} (hu : Integrable u P)
    {f : Config → ℝ≥0∞} (hf : Measurable f) (h : ∫⁻ S, f S ∂P ≤ 1)
    (he : ∀ᵐ S ∂P, f S = ENNReal.ofReal (Real.exp (u S))) :
    ∫ S, u S ∂P ≤ 0 := by
  have ht := ne_top_of_le_ne_top ENNReal.one_ne_top h
  have hi := integrable_toReal_of_lintegral_ne_top hf.aemeasurable ht
  have hle : ∀ᵐ S ∂P, u S + 1 ≤ (f S).toReal := by
    filter_upwards [he] with S hS
    rw [hS, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    exact Real.add_one_le_exp _
  have h₁ := integral_mono_ae (hu.fun_add (integrable_const (1 : ℝ))) hi hle
  rw [integral_add hu (integrable_const _), integral_toReal hf.aemeasurable (ae_lt_top hf ht)] at h₁
  have h₂ := h₁.trans (ENNReal.toReal_mono ENNReal.one_ne_top h)
  simpa using h₂

private noncomputable def logTest (m n β μ β' μ' D L : ℝ) (S : Config) : ℝ :=
  (β - β') * rootedEnergy m n L S + (β' * μ' - β * μ) * (S.meas (Local.square 0 L)).toReal -
    (β + β') / 2 * (GB.attr D n L S).toReal +
    (lX m n β μ (L - 3) - lX m n β' μ' L)

private lemma logTest_mean_nonpos (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hb' : 0 < β')
    (hG : GibbsState m n β μ P) (hD : 0 < D) (hV : ∀ v : Plane, -(D * dcy n v) ≤ Gen.V m n ‖v‖)
    (hL : 0 < L) (ha : ∫⁻ S, GB.attr D n L S ∂P ≠ ⊤)
    (hi : Integrable (logTest m n β μ β' μ' D L) P) :
    ∫ S, logTest m n β μ β' μ' D L S ∂P ≤ 0 := by
  classical
  have := hG.prob
  let u := logTest m n β μ β' μ' D L
  have hmA := GB.measurable_attr D n L
  have hu : Measurable u :=
    ((((measurable_rootedEnergy m n L).const_mul (β - β')).add
      ((GB.measurable_cnt 0 L).ennreal_toReal.const_mul (β' * μ' - β * μ))).sub
      (hmA.ennreal_toReal.const_mul ((β + β') / 2))).add_const _
  -- On configurations with infinite attraction no pointwise estimate of the exponent is needed.
  let f : Config → ℝ≥0∞ := fun S => if GB.attr D n L S = ⊤ then 0 else
    ENNReal.ofReal (Real.exp (u S))
  have hf : Measurable f := Measurable.ite (hmA (measurableSet_singleton ⊤)) measurable_const
    hu.exp.ennreal_ofReal
  refine mean_nonpos hi hf ?_ ?_
  · refine GB.dlr_le hG hL hf (K := ENNReal.ofReal (Real.exp (lX m n β' μ' L - L ^ 2)))
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
      (GB.poissonInt_upper hn hm hb' μ' hL.le) fun S N => ?_
    filter_upwards [Local.ae_injective N] with x hxi hx
    let ξ := S.out (Local.square 0 L)
    have e : GB.attr D n L (ξ.add x) = ∑ i, GB.nbr D n ξ (x i) := GB.attr_add D n S hxi hx
    change _ * (_ * f (ξ.add x)) ≤ _
    dsimp only [f]
    rw [e]
    by_cases ht : ∑ i, GB.nbr D n ξ (x i) = ⊤
    · rw [ite_eq_left ht, mul_zero, mul_zero]; exact zero_le
    have hnb : ∀ i, nb n ξ (x i) ≠ ⊤ := fun i =>
      nb_ne_top_of_nbr hD (ENNReal.sum_ne_top.mp ht i (Finset.mem_univ _))
    have hU : rootedEnergy m n L (ξ.add x) = Gen.energy m n x + outerV m n x ξ / 2 :=
      rootedEnergy_add hn hm S hxi hx hnb
    have hN : (ξ.add x).meas (Local.square 0 L) = N := S.meas_add (measurableSet_square 0 L) hxi hx
    have hW := GB.outer_ge hV hD ht
    rw [ite_eq_right ht]
    refine le_trans ?_ (mul_le_mul_left (GB.partOut_lower hn hm hb μ hL.le S) _)
    dsimp only [u, logTest, LowStatement.boltz]
    rw [hU, hN, e, ENNReal.toReal_natCast,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hcross := mul_le_mul_of_nonneg_left hW (show 0 ≤ (β + β') / 2 by positivity)
    linarith only [hcross]
  · filter_upwards [ae_lt_top hmA ha] with S hS
    exact ite_eq_right hS.ne

/-- Finite-volume pressure inequality, with a subextensive error. -/
theorem square_bound (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (hP : IsGibbs m n β μ P) (hG : GibbsState m n β μ P) (hs : Stationary P)
    (hb' : 0 < β') (μ' : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 0 < L →
      lX m n β μ (L - 3) +
        ((β - β') * energyDensity m n P + (β' * μ' - β * μ) * (density P).toReal) * L ^ 2 ≤
      lX m n β' μ' L + K * (GB.wL n L * L ^ 2 + 4 * (L * √L)) := by
  have := hP.prob
  obtain ⟨D, hD, hV⟩ := GB.V_ge hn hm
  obtain ⟨K, hK, hA⟩ := GB.attr_small hn hm hG hs hb hD
  have hd := GB.density_ne_top hn hm hG hs hb
  refine ⟨(β + β') / 2 * K, by positivity, fun L hL => ?_⟩
  have hN := intensity_eq hs hd (measurableSet_square 0 L)
  rw [volume_square 0 hL.le] at hN
  have hnfin : ∫⁻ S, S.meas (Local.square 0 L) ∂P ≠ ⊤ := by
    rw [hN]; exact ENNReal.mul_ne_top hd ENNReal.ofReal_ne_top
  have hmN := GB.measurable_cnt 0 L
  have hmA := GB.measurable_attr D n L
  have ha := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hA L hL.le)
  obtain ⟨iU, hU⟩ := rootedEnergy_mean hn hm hb hP hs hL.le
  have iN := integrable_toReal_of_lintegral_ne_top hmN.aemeasurable hnfin
  have iA := integrable_toReal_of_lintegral_ne_top hmA.aemeasurable ha
  have i₁ := (iU.const_mul (β - β')).fun_add (iN.const_mul (β' * μ' - β * μ))
  have i₂ := i₁.sub' (iA.const_mul ((β + β') / 2))
  have hi : Integrable (logTest m n β μ β' μ' D L) P := i₂.fun_add (integrable_const _)
  have h := logTest_mean_nonpos hn hm hb hb' hG hD hV hL ha hi
  unfold logTest at h
  rw [integral_add i₂ (integrable_const _), integral_sub i₁ (iA.const_mul _),
    integral_add (iU.const_mul _) (iN.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, hU, integral_toReal hmN.aemeasurable (ae_lt_top hmN hnfin), hN,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg L),
    integral_toReal hmA.aemeasurable (ae_lt_top hmA ha), integral_const] at h
  simp only [probReal_univ, one_smul] at h
  have hw := GB.wL_pos n L
  have hle := ENNReal.toReal_le_of_le_ofReal (by positivity) (hA L hL.le)
  linarith only [h, mul_le_mul_of_nonneg_left hle (show 0 ≤ (β + β') / 2 by positivity)]

end LJ.Exp.Subgrad
