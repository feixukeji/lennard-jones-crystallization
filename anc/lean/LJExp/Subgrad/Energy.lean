import LJExp.Moment
import LJExp.Weights

/-!
# Energy per unit area

Each endpoint in the square contributes half of its interaction with the entire configuration.
The local moment bound gives absolute integrability. Campbell's formula then identifies the
expectation in any square with its area times the energy density.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local

variable {m n β μ L : ℝ} {P : Measure Config}

/-- Half the ordered pair sum with the first point in `[0,L)²` and the second in `S`.
The diagonal vanishes by `V_zero`. -/
noncomputable def rootedEnergy (m n L : ℝ) (S : Config) : ℝ :=
  (∑' x : (S.inn (Local.square 0 L)).1, wx m n S x.1) / 2

/-- The mean energy per area `𝒰` in §11.6. -/
noncomputable def energyDensity (m n : ℝ) (P : Measure Config) : ℝ :=
  ∫ S, rootedEnergy m n 1 S ∂P

lemma measurable_rootedEnergy (m n L : ℝ) : Measurable (rootedEnergy m n L) :=
  (measurable_tsum_conf (Config.measurable_inn (measurableSet_square 0 L))
    (g := wx m n) (measurable_wx2 m n)).div_const 2

namespace Subgrad

lemma abs_V_le (hn : 2 < n) (hm : n < m) {r : ℝ} (hr : 0 ≤ r) :
    |Gen.V m n r| ≤ m / (m - n) * psi m n r := by
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have hmn : 0 < m - n := sub_pos.mpr hm
  have a := Real.rpow_nonneg hr (-m)
  have b := Real.rpow_nonneg hr (-n)
  rw [Gen.V, abs_div, abs_of_pos hmn, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hmn.le
  rw [psi, abs_le]
  constructor <;> nlinarith

/-- Absolute integrability of the ordered pair sum per unit area. -/
theorem abs_pair_moment (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (hP : IsGibbs m n β μ P) :
    ∫⁻ S, ∫⁻ x in Local.square 0 1, ∫⁻ y, ENNReal.ofReal |Gen.V m n (dist x y)|
      ∂S.meas ∂S.meas ∂P ≠ ⊤ := by
  classical
  have hm0 : 0 < m := by linarith
  have hmn : 0 < m - n := sub_pos.mpr hm
  obtain ⟨C, -, hC⟩ := local_moment hn hm hβ μ
  have h := hC P hP 0
  rw [cell, intPt_zero] at h
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := m / (m - n)))
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun S => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => le_trans ?_ (mul_le_mul_right le_add_self _)
  rw [Ph, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  by_cases he : y = x
  · simp [he, V_zero hn hm]
  · rw [ite_eq_right he, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (abs_V_le hn hm dist_nonneg)

lemma abs_wx_le (m n : ℝ) (S : Config) (x : Plane) :
    ENNReal.ofReal |wx m n S x| ≤ ∫⁻ y, ENNReal.ofReal |Gen.V m n (dist x y)| ∂S.meas := by
  rw [wx, S.lintegral_meas]
  by_cases h : Summable fun y : S.1 => Gen.V m n (dist x y.1)
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) h.abs]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h.norm
  · rw [tsum_eq_zero_of_not_summable h, abs_zero, ENNReal.ofReal_zero]
    exact zero_le

lemma wx_shift (m n : ℝ) (S : Config) (z x : Plane) :
    wx m n (S.shift z) (x + z) = wx m n S x := by
  let e : S.1 ≃ (S.shift z).1 := Equiv.Set.image (fun y => y + z) S.1 (add_left_injective z)
  rw [wx, wx, ← e.tsum_eq]
  refine tsum_congr fun y => ?_
  change Gen.V m n (dist (x + z) (y.1 + z)) = _
  rw [dist_add_right]

private noncomputable def markSum (g : Config → Plane → ℝ≥0∞) (L : ℝ) (S : Config) : ℝ :=
  (∫⁻ x in Local.square 0 L, g S x ∂S.meas).toReal

private lemma mark_mean (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (hP : IsGibbs m n β μ P)
    (hs : Stationary P) {g : Config → Plane → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hshift : ∀ S z x, g (S.shift z) (x + z) = g S x)
    (hle : ∀ S x, g S x ≤ ENNReal.ofReal |wx m n S x|) (hL : 0 ≤ L) :
    Integrable (markSum g L) P ∧
    ∫ S, markSum g L S ∂P = (∫ S, markSum g 1 S ∂P) * L ^ 2 := by
  have h₁ : ∫⁻ S, ∫⁻ x in Local.square 0 1, g S x ∂S.meas ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top (abs_pair_moment hn hm hβ hP)
      (lintegral_mono fun S => lintegral_mono fun x => (hle S x).trans (abs_wx_le m n S x))
  have h := campbell_eq hs hg hshift h₁ (measurableSet_square 0 L)
  rw [volume_square 0 hL] at h
  have h₂ : ∫⁻ S, ∫⁻ x in Local.square 0 L, g S x ∂S.meas ∂P ≠ ⊤ := by
    rw [h]; exact ENNReal.mul_ne_top h₁ ENNReal.ofReal_ne_top
  have hM : ∀ t, Measurable fun S : Config => ∫⁻ x in Local.square 0 t, g S x ∂S.meas :=
    fun t => Config.measurable_setLIntegral measurable_id hg (measurableSet_square 0 t)
  refine ⟨integrable_toReal_of_lintegral_ne_top (hM L).aemeasurable h₂, ?_⟩
  unfold markSum
  rw [integral_toReal (hM L).aemeasurable (ae_lt_top (hM L) h₂),
    integral_toReal (hM 1).aemeasurable (ae_lt_top (hM 1) h₁), h, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg L)]

private lemma split_energy (m n L : ℝ) (S : Config) :
    rootedEnergy m n L S =
      (markSum (fun T x => ENNReal.ofReal (wx m n T x)) L S -
       markSum (fun T x => ENNReal.ofReal (-wx m n T x)) L S) / 2 := by
  have hfin : (S.inn (Local.square 0 L)).1.Finite := by
    rw [Config.inn_carrier]
    exact (S.2 (2 * L)).subset (inter_subset_inter_right _ (square_subset_ball_zero L))
  have := hfin.to_subtype
  rw [rootedEnergy, markSum, markSum, ← S.meas_inn (measurableSet_square 0 L),
    Config.lintegral_meas, Config.lintegral_meas,
    ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top,
    ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top,
    ← Summable.tsum_sub (Summable.of_finite) (Summable.of_finite)]
  simp only [ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]

end Subgrad

open Subgrad

/-- Expected half pair sums scale exactly with area, including pairs across the boundary. -/
theorem rootedEnergy_mean (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (hP : IsGibbs m n β μ P)
    (hs : Stationary P) (hL : 0 ≤ L) :
    Integrable (rootedEnergy m n L) P ∧
    ∫ S, rootedEnergy m n L S ∂P = energyDensity m n P * L ^ 2 := by
  have hp := fun {t : ℝ} (ht : 0 ≤ t) => mark_mean hn hm hβ hP hs
    (g := fun S x => ENNReal.ofReal (wx m n S x)) (measurable_wx2 m n).ennreal_ofReal
    (fun S z x => by rw [wx_shift]) (fun _ _ => ENNReal.ofReal_le_ofReal (le_abs_self _)) ht
  have hq := fun {t : ℝ} (ht : 0 ≤ t) => mark_mean hn hm hβ hP hs
    (g := fun S x => ENNReal.ofReal (-wx m n S x)) (measurable_wx2 m n).neg.ennreal_ofReal
    (fun S z x => by rw [wx_shift]) (fun _ _ => ENNReal.ofReal_le_ofReal (neg_le_abs _)) ht
  have e := fun t => funext (split_energy m n t)
  rw [energyDensity, e L, e 1]
  refine ⟨((hp hL).1.sub' (hq hL).1).div_const 2, ?_⟩
  rw [integral_div, integral_div, integral_sub (hp hL).1 (hq hL).1,
    integral_sub (hp zero_le_one).1 (hq zero_le_one).1, (hp hL).2, (hq hL).2]
  ring

end LJ.Exp
