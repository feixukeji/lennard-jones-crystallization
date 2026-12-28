import LJExp.AllStates
import LJLow.ProofGibbs

/-!
# Uniform estimates in a compact chemical potential interval

The constants in `LJ.Low.GB.attr_small` may depend on the state and
temperature. Here the weighted pair integral is bounded uniformly for
`β ≥ 1`. No first moment of the interaction range is required.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace LJ.Exp
open LJ LJ.Local LJ.LowStatement
open LJ.Low.GB (qn wL decQ)

variable {m n M : ℝ}

theorem uniform_second (hn : 2 < n) (hm : n < m) (hM : 0 ≤ M) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (β μ : ℝ) (P : Measure Config), 1 ≤ β → |μ| ≤ M →
      IsGibbs m n β μ P → ∀ i, ∫⁻ S, cnt S i ^ 2 ∂P ≤ K := by
  obtain ⟨θ, C, hθ, hC, h⟩ := exp_counts hn hm hM
  let p := 1 + m / 2
  have hp : 0 < p - 2 := by unfold p; linarith
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hp).eventually_ge_atTop ((1 + C) / θ))
  let A := max A₀ 1
  refine ⟨ENNReal.ofReal (A ^ 2 + C), ENNReal.ofReal_ne_top, fun β μ P hb hμ hP i => ?_⟩
  have := hP.prob
  have hb' : 0 < β := by linarith
  have aux (t : ℝ) (ht : 0 ≤ t) : t ^ 2 ≤ A ^ 2 +
      Real.exp (-(C * β)) * Real.exp (θ * β * t ^ p) := by
    rcases le_total t A with htA | htA
    · exact (pow_le_pow_left₀ ht htA 2).trans (le_add_of_nonneg_right (by positivity))
    have ht1 := (le_max_right A₀ 1).trans htA
    have ht0 : 0 < t := by linarith
    have h1 := hA₀ t ((le_max_left _ _).trans htA)
    rw [div_le_iff₀ hθ] at h1
    have e : t ^ p = t ^ (p - 2) * t ^ 2 := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]
      congr 1; push_cast; ring
    have h2 : t ^ 2 ≤ θ * t ^ p - C := by
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg t),
        mul_le_mul_of_nonneg_left (show 1 ≤ t ^ 2 by nlinarith) hC.le]
    rw [← Real.exp_add]
    have h3 := mul_le_mul_of_nonneg_left h2 hb'.le
    have h4 := mul_le_mul_of_nonneg_right hb (sq_nonneg t)
    linarith [Real.add_one_le_exp (-(C * β) + θ * β * t ^ p), sq_nonneg A]
  have hs : ∀ᵐ S ∂P, cnt S i ^ 2 ≤ ENNReal.ofReal (A ^ 2) +
      ENNReal.ofReal (Real.exp (-(C * β))) *
        ENNReal.ofReal (Real.exp (θ * β * (Tf n S i).toReal ^ p)) := by
    filter_upwards [Tf_ne_top hn hm hP i] with S hS
    refine (pow_le_pow_left' (cnt_le_Tf n S i) 2).trans ?_
    conv_lhs => rw [← ENNReal.ofReal_toReal hS]
    rw [← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (aux _ ENNReal.toReal_nonneg)
  refine (lintegral_mono_ae hs).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_add (sq_nonneg _) hC.le]
  refine add_le_add_right ((mul_le_mul_right (h β μ P hb' hμ hP i) _).trans (le_of_eq ?_)) _
  rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, mul_one]

theorem uniform_pairs (hn : 2 < n) (hm : n < m) (hM : 0 ≤ M) {q : ℝ} (hq : 2 < q) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (β μ : ℝ) (P : Measure Config), 1 ≤ β → |μ| ≤ M →
      IsGibbs m n β μ P →
      ∫⁻ S, ∫⁻ x in Local.square 0 1, decQ q S x ∂S.meas ∂P ≤ K := by
  obtain ⟨K, hK, h⟩ := uniform_second hn hm hM
  have hk := kap_ne_top hq
  refine ⟨ENNReal.ofReal (5 ^ q) * (kap q * (K + K)), by finiteness,
    fun β μ P hb hμ hP => ?_⟩
  have hcell (S : Config) : ∫⁻ x in Local.square 0 1, decQ q S x ∂S.meas ≤
      ENNReal.ofReal (5 ^ q) * ∑' r, kw q (0 - r) * (cnt S r ^ 2 + cnt S 0 ^ 2) := by
    rw [← cell_zero]
    refine (setLIntegral_mono' (measurableSet_cell 0)
      (fun x hx => nb_le_Tf (n := q) (by linarith) S hx)).trans ?_
    rw [setLIntegral_const, mul_assoc]
    refine mul_le_mul_right ?_ _
    unfold Tf
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun r => ?_
    rw [mul_assoc]
    exact mul_le_mul_right (ennreal_mul_le _ _) _
  refine (lintegral_mono hcell).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ _
  have hme (r) : Measurable fun S => cnt S r ^ 2 + cnt S 0 ^ 2 :=
    ((measurable_cnt r).pow_const 2).add ((measurable_cnt 0).pow_const 2)
  rw [lintegral_tsum fun r => ((hme r).const_mul _).aemeasurable, ← tsum_kw q 0,
    ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [lintegral_const_mul _ (hme r), lintegral_add_left ((measurable_cnt r).pow_const 2)]
  exact mul_le_mul_right (add_le_add (h β μ P hb hμ hP r) (h β μ P hb hμ hP 0)) _

theorem uniform_attraction (hn : 2 < n) (hm : n < m) (hM : 0 ≤ M) {D : ℝ} (hD : 0 < D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (β μ : ℝ) (P : Measure Config), 1 ≤ β → |μ| ≤ M →
      IsGibbs m n β μ P → ∀ L : ℝ, 0 ≤ L →
      ∫⁻ S, Low.GB.attr D n L S ∂P ≤ ENNReal.ofReal (K * (wL n L * L ^ 2 + 4 * (L * √L))) := by
  obtain ⟨K, hK, h⟩ := uniform_pairs hn hm hM (Low.GB.qn_gt hn)
  refine ⟨D * K.toReal, by positivity, fun β μ P hb hμ hP L hL => ?_⟩
  have hs := gibbsStationary m n β μ hn hm (by linarith) P hP
  have hc := h β μ P hb hμ hP
  have hct := ne_top_of_le_ne_top hK hc
  have hw := Low.GB.wL_pos n L
  refine (lintegral_mono (Low.GB.attr_le hn hD L)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (Low.GB.campbell_wgt hs (Low.GB.measurable_decQ _)
    (Low.GB.decQ_shift _) hct _ hL) _).trans ?_
  rw [mul_assoc D, ENNReal.ofReal_mul hD.le, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hK, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hw.le]
  exact mul_le_mul_right (mul_le_mul_left hc _) _

theorem density_lower (hn : 2 < n) (hm : n < m) {μ₁ : ℝ} (hμ : Gen.e m n < μ₁) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ μ : ℝ, μ₁ ≤ μ →
      ∀ P : Measure Config, IsGibbs m n β μ P →
        ENNReal.ofReal (rhoGround m n / 2) ≤ density P := by
  have ha := Gen.spacing_pos hn hm
  have hr : 0 < rhoGround m n := by unfold rhoGround; positivity
  obtain ⟨b, hb, h⟩ := Low.gibbsDensity m n 1 (rhoGround m n / 2) hn hm one_pos (half_pos hr)
  have hlog : Tendsto (fun β : ℝ => 1 / β * Real.log β) atTop (𝓝 0) := by
    simpa [div_eq_inv_mul] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hi : Tendsto (fun β : ℝ => 1 / β) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hl : Tendsto (fun β : ℝ => muStar m n β + 1 * (1 / β)) atTop (𝓝 (Gen.e m n)) := by
    simpa [muStar] using (((hlog.const_add (Gen.e m n)).add
      (hi.mul_const (harmConst m n (Gen.spacing m n)))).add hi)
  obtain ⟨b', hb'⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds hμ))
  refine ⟨max b b', lt_of_lt_of_le hb (le_max_left _ _), fun β hβ μ hμ' P hP => ?_⟩
  have hβ' := (le_max_left _ _).trans hβ
  have hp := hb.trans_le hβ'
  have hh := (h β hβ' μ P (toLowGibbs hn hm hp hP)
    (gibbsStationary _ _ _ _ hn hm hp P hP)).2 ((hb' β ((le_max_right _ _).trans hβ)).le.trans hμ')
  rwa [show rhoGround m n - rhoGround m n / 2 = rhoGround m n / 2 by ring] at hh

end LJ.Exp
