import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Midpoint integral inequality in one dimension

Match the quantiles of two strictly positive continuous densities on a
closed interval. The transport is differentiable up to the endpoints:
the densities and their primitives are defined on the entire line.
-/

open Set MeasureTheory Filter Topology
namespace LJ.Exp.Transport

variable {a b : ℝ} {f g h : ℝ → ℝ}

private lemma match_deriv {F G : ℝ → ℝ} (hg : StrictMono G) (hc : Continuous G)
    {x d e : ℝ} (hF : HasDerivAt F d x)
    (hG : HasDerivAt G e (Function.invFun G (F x))) (he : e ≠ 0)
    (h : F x ∈ range G) :
    HasDerivAt (Function.invFun G ∘ F) (d / e) x := by
  let T := Function.invFun G ∘ F
  have eq : G (T x) = F x := Function.invFun_eq h
  have ev : G ∘ T =ᶠ[𝓝 x] F := by
    have h₁ : G (T x - 1) < F x := (hg (show T x - 1 < T x by linarith)).trans_eq eq
    have h₂ : F x < G (T x + 1) := eq.symm.trans_lt (hg (show T x < T x + 1 by linarith))
    filter_upwards [hF.continuousAt.eventually (Ioo_mem_nhds h₁ h₂)] with z hz
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc
      (show T x - 1 ≤ T x + 1 by linarith) hc.continuousOn (Ioo_subset_Icc_self hz)
    exact Function.invFun_eq (f := G) (b := F z) ⟨y, hy⟩
  have ht : ContinuousAt T x := by
    refine tendsto_order.mpr ⟨fun z hz => ?_, fun z hz => ?_⟩
    · filter_upwards [ev, hF.continuousAt.eventually (lt_mem_nhds ((hg hz).trans_eq eq))]
        with y hy hzy
      exact hg.lt_iff_lt.mp ((show G z < F y from hzy).trans_eq hy.symm)
    · filter_upwards [ev, hF.continuousAt.eventually (gt_mem_nhds (eq.symm.trans_lt (hg hz)))]
        with y hy hzy
      exact hg.lt_iff_lt.mp (hy.trans_lt (show F y < G z from hzy))
  exact HasDerivAt.of_comp_left ht hG hF he ev

private lemma primitive (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun z => ∫ u in a..z, f u) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private lemma inc (hf : Continuous f) (hp : ∀ x, 0 < f x) (a : ℝ) :
    StrictMono (fun z => ∫ u in a..z, f u) :=
  strictMono_of_deriv_pos fun x => by rw [(primitive hf a x).deriv]; exact hp _

lemma mass_pos (hf : Continuous f) (hp : ∀ x, 0 < f x) (hab : a < b) :
    0 < ∫ x in a..b, f x := by simpa using inc hf hp a hab

private theorem quantile (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ x, 0 < f x) (hq : ∀ x, 0 < g x) (hab : a < b)
    {k : ℝ} (hk : 0 < k) (he : k * (∫ x in a..b, f x) = ∫ x in a..b, g x) :
    ∃ T : ℝ → ℝ, T a = a ∧ T b = b ∧
      ∀ x ∈ Icc a b, HasDerivAt T (k * f x / g (T x)) x := by
  let F := fun z => k * ∫ u in a..z, f u
  let G := fun z => ∫ u in a..z, g u
  have hF : StrictMono F := fun _ _ h => mul_lt_mul_of_pos_left (inc hf hp a h) hk
  have hG : StrictMono G := inc hg hq a
  have hc : Continuous G := continuous_iff_continuousAt.mpr fun x => (primitive hg a x).continuousAt
  have ha : F a = G a := by simp [F, G]
  have hb : F b = G b := he
  refine ⟨Function.invFun G ∘ F, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, ha, Function.leftInverse_invFun hG.injective]
  · rw [Function.comp_apply, hb, Function.leftInverse_invFun hG.injective]
  intro x hx
  have h : F x ∈ Icc (G a) (G b) :=
    ⟨ha.ge.trans (hF.monotone hx.1), (hF.monotone hx.2).trans hb.le⟩
  obtain ⟨y, -, hy⟩ := intermediate_value_Icc hab.le hc.continuousOn h
  exact match_deriv hG hc ((primitive hf a x).const_mul k) (primitive hg a _)
    (hq _).ne' ⟨y, hy⟩

private lemma pointwise {u v w k : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hk : 0 < k) (h : u * v ≤ w ^ 2) :
    √k * u ≤ w * ((1 + k * u / v) / 2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hk.le, mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  have h1 := mul_nonneg (show 0 ≤ u * v / 4 by positivity) (sq_nonneg (1 - k * u / v))
  field_simp at h1 ⊢
  nlinarith

/-- Prékopa–Leindler for the midpoint, on an interval. -/
theorem midpoint_interval (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hp : ∀ x, 0 < f x) (hq : ∀ x, 0 < g x) (hr : ∀ x, 0 < h x)
    (hmid : ∀ x y, f x * g y ≤ h ((x + y) / 2) ^ 2) (hab : a < b) :
    (∫ x in a..b, f x) * (∫ x in a..b, g x) ≤ (∫ x in a..b, h x) ^ 2 := by
  let k := (∫ x in a..b, g x) / (∫ x in a..b, f x)
  have hp' := mass_pos hf hp hab
  have hk := div_pos (mass_pos hg hq hab) hp'
  have he : k * (∫ x in a..b, f x) = ∫ x in a..b, g x := div_mul_cancel₀ _ hp'.ne'
  obtain ⟨T, ha, hb, hT⟩ := quantile hf hg hp hq hab hk he
  let M := fun x => (x + T x) / 2
  let J := fun x => (1 + k * f x / g (T x)) / 2
  have hTc : ContinuousOn T (Icc a b) := fun x hx => (hT x hx).continuousAt.continuousWithinAt
  have hJ : ContinuousOn J (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact (continuousOn_const.add ((continuousOn_const.mul hf.continuousOn).div
      (hg.comp_continuousOn hTc) (fun x _ => (hq (T x)).ne'))).div_const _
  have hM : ∀ x ∈ uIcc a b, HasDerivAt M (J x) x := by
    rw [uIcc_of_le hab.le]
    exact fun x hx => ((hasDerivAt_id x).add (hT x hx)).div_const _
  have hmc : ContinuousOn M (uIcc a b) :=
    fun x hx => (hM x hx).continuousAt.continuousWithinAt
  have h1 := intervalIntegral.integral_comp_mul_deriv hM hJ hh
  rw [show M a = a by unfold M; rw [ha]; ring, show M b = b by unfold M; rw [hb]; ring] at h1
  have h2 : √k * (∫ x in a..b, f x) ≤ ∫ x in a..b, h x := by
    rw [← intervalIntegral.integral_const_mul, ← h1]
    refine intervalIntegral.integral_mono_on hab.le ((continuous_const.mul hf).intervalIntegrable _ _)
      (((hh.comp_continuousOn hmc).mul hJ).intervalIntegrable) fun x _ => ?_
    exact pointwise (hp x) (hq (T x)) (hr _) hk (hmid x (T x))
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [mul_pow, Real.sq_sqrt hk.le, pow_two (∫ x in a..b, f x), ← mul_assoc, he, mul_comm] at h3
  exact h3

end LJ.Exp.Transport
