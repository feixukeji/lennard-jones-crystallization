import LJExp.PressureSize.Interaction

/-!
# Comparison of a large square with independent tiles

Use the DLR equation once, in the large square of side `k L`. In the exponential test
function charge the attraction across the large boundary and all the tile boundaries.
The resulting unnormalised integral is bounded by the partition function of independent
tiles. The expectation of the charges is controlled by stationarity.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp.PressureSize

open LJ LJ.Local LJ.Low LJ.LowStatement

variable {m n β μ L D K : ℝ} {P : Measure Config} {k : ℕ}

noncomputable def err (n L : ℝ) : ℝ := GB.wL n L * L ^ 2 + 4 * (L * √L)

lemma err_nonneg (n : ℝ) (hL : 0 ≤ L) : 0 ≤ err n L := by
  have := GB.wL_pos n L
  unfold err
  positivity

private noncomputable def cost (β D n L : ℝ) (k : ℕ) (S : Config) : ℝ≥0∞ :=
  ENNReal.ofReal β * (GB.attr D n (k * L) S + tileAttr D n L k S)

private lemma measurable_cost (β D n L : ℝ) (k : ℕ) : Measurable (cost β D n L k) :=
  ((GB.measurable_attr _ _ _).add (measurable_tileAttr _ _ _ _)).const_mul _

private lemma cost_mean (hs : Stationary P) (hb : 0 < β) (hK : 0 ≤ K)
    (hA : ∀ t : ℝ, 0 ≤ t → ∫⁻ S, GB.attr D n t S ∂P ≤ ENNReal.ofReal (K * err n t))
    (hL : 0 < L) (k : ℕ) :
    ∫⁻ S, cost β D n L k S ∂P ≤
      ENNReal.ofReal (β * (K * err n (k * L) + (k : ℝ) ^ 2 * (K * err n L))) := by
  have ht : ∫⁻ S, tileAttr D n L k S ∂P =
      (k : ℝ≥0∞) ^ 2 * ∫⁻ S, GB.attr D n L S ∂P := by
    unfold tileAttr
    have hme (i : Site) : Measurable fun S : Config => GB.attr D n L (S.shift (-(L • intPt i))) :=
      (GB.measurable_attr _ _ _).comp (Config.measurable_shift' _)
    rw [lintegral_finsetSum _ fun i _ => hme i]
    simp only [lintegral_shift hs (GB.measurable_attr D n L), Finset.sum_const, card_box0,
      nsmul_eq_mul, Nat.cast_pow]
  have ht0 := err_nonneg n (show 0 ≤ (k : ℝ) * L by positivity)
  have hL0 := err_nonneg n hL.le
  unfold cost
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (GB.measurable_attr _ _ _),
    ht, ENNReal.ofReal_mul hb.le, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg k),
    ENNReal.ofReal_natCast]
  exact mul_le_mul_right (add_le_add (hA _ (by positivity)) (mul_le_mul_right (hA _ hL.le) _)) _

private lemma log_bound (hn : 2 < n) (hm : n < m) (hb : 0 < β) (μ : ℝ) (hL : 0 < L)
    (hD : 0 < D) (hV : ∀ v : Plane, -(D * dcy n v) ≤ Gen.V m n ‖v‖)
    (S : Config) {N : ℕ} {x : Fin N → Plane} (hxi : Function.Injective x)
    (hx : ∀ i, x i ∈ Local.square 0 (k * L))
    (ht : cost β D n L k ((S.out (Local.square 0 (k * L))).add x) ≠ ⊤) :
    -β * (Gen.energy m n x + outerV m n x (S.out (Local.square 0 (k * L))) - μ * N) -
      (cost β D n L k ((S.out (Local.square 0 (k * L))).add x)).toReal ≤
      tileLog m n β μ L k (im x) := by
  let ξ := S.out (Local.square 0 (k * L))
  have ha : GB.attr D n (k * L) (ξ.add x) + tileAttr D n L k (ξ.add x) ≠ ⊤ := by
    intro h
    exact ht (by rw [cost, h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb).ne'])
  obtain ⟨ha₁, ha₂⟩ := ENNReal.add_ne_top.mp ha
  have hX : (im x : Set Plane) ⊆ Local.square 0 (k * L) := by
    intro y hy
    obtain ⟨i, rfl⟩ := mem_im.mp hy
    exact hx i
  have hS : (im x : Set Plane) ⊆ (ξ.add x).1 := fun _ hy => Or.inl (mem_im.mp hy)
  have h₁ := tileLog_bound hD hV hb μ hL hX hS ha₂
  rw [EF_im hn hm hxi, card_im hxi, Fintype.card_fin] at h₁
  have e : GB.attr D n (k * L) (ξ.add x) = ∑ i, GB.nbr D n ξ (x i) :=
    GB.attr_add D n S hxi hx
  have h₂ : -(GB.attr D n (k * L) (ξ.add x)).toReal ≤ outerV m n x ξ := by
    rw [e] at ha₁ ⊢
    exact GB.outer_ge hV hD ha₁
  rw [cost, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.le, ENNReal.toReal_add ha₁ ha₂]
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hb.le]

private lemma cost_lower (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (hG : GibbsState m n β μ P) (hD : 0 < D)
    (hV : ∀ v : Plane, -(D * dcy n v) ≤ Gen.V m n ‖v‖) (hL : 0 < L) (hk : 0 < k) :
    let c := lX m n β μ (k * L - 3) - (k : ℝ) ^ 2 * lX m n β μ L
    ENNReal.ofReal c ≤ (∫⁻ S, cost β D n L k S ∂P) + ENNReal.ofReal (-c) := by
  classical
  have := hG.prob
  intro c
  let b := cost β D n L k
  have hb' := measurable_cost β D n L k
  let f := fun S => if b S = ⊤ then 0 else
    ENNReal.ofReal (Real.exp ((0 : ℝ≥0∞).toReal - (b S).toReal + c))
  have hf : Measurable f := Measurable.ite (hb' (measurableSet_singleton ⊤)) measurable_const
    ((hb'.ennreal_toReal.const_sub _).add_const c).exp.ennreal_ofReal
  have hkL : 0 < (k : ℝ) * L := by positivity
  have h : ∫⁻ S, f S ∂P ≤ 1 := by
    refine GB.dlr_le hG hkL hf
      (K := ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * lX m n β μ L - (k * L) ^ 2)))
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
      (poisson_tiles hn hm hb μ hL k) fun S N => ?_
    filter_upwards [Local.ae_injective N] with x hxi hx
    let ξ := S.out (Local.square 0 (k * L))
    dsimp only [f]
    by_cases ht : b (ξ.add x) = ⊤
    · rw [ite_eq_left ht, mul_zero, mul_zero]; exact zero_le
    rw [ite_eq_right ht, tileWeight_eq]
    refine le_trans ?_ (mul_le_mul_left (GB.partOut_lower hn hm hb μ hkL.le S) _)
    rw [LowStatement.boltz, ENNReal.toReal_zero, zero_sub,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    dsimp only [c, b]
    linarith only [log_bound hn hm hb μ hL hD hV S hxi hx ht]
  have h₁ := mean_le (a := fun _ => 0) measurable_const hb' (fun _ => ENNReal.zero_ne_top)
    (c := c) h
  simpa only [lintegral_zero, zero_add] using h₁

/-- Finite-size inequality before taking the limit in the number of tiles. -/
theorem compare_tiles (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (hG : GibbsState m n β μ P) (hs : Stationary P) (hD : 0 < D)
    (hV : ∀ v : Plane, -(D * dcy n v) ≤ Gen.V m n ‖v‖) (hK : 0 ≤ K)
    (hA : ∀ t : ℝ, 0 ≤ t → ∫⁻ S, GB.attr D n t S ∂P ≤ ENNReal.ofReal (K * err n t))
    (hL : 0 < L) (hk : 0 < k) :
    lX m n β μ (k * L - 3) ≤ (k : ℝ) ^ 2 * (lX m n β μ L + β * K * err n L) +
      β * K * err n (k * L) := by
  have h := (cost_lower hn hm hb hG hD hV hL hk).trans
    (add_le_add_left (cost_mean hs hb hK hA hL k) _)
  have h' := ENNReal.toReal_mono (by finiteness) h
  have h₁ := err_nonneg n hL.le
  have h₂ := err_nonneg n (show 0 ≤ (k : ℝ) * L by positivity)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (show 0 ≤ β * (K * err n (k * L) + (k : ℝ) ^ 2 * (K * err n L))
      by positivity), ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at h'
  linarith only [h', max_zero_sub_max_neg_zero_eq_self
    (lX m n β μ (k * L - 3) - (k : ℝ) ^ 2 * lX m n β μ L)]

end LJ.Exp.PressureSize
