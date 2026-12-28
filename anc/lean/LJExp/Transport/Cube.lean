import LJExp.Transport.Line
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! # Midpoint inequality by slicing into one-dimensional intervals -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace LJ.Exp.Transport

abbrev Vec (n : ℕ) := Fin n → ℝ
def cube (n : ℕ) (a b : ℝ) := Icc (fun _ : Fin n => a) (fun _ => b)
def avg {n : ℕ} (x y : Vec n) := (2 : ℝ)⁻¹ • (x + y)

variable {n : ℕ} {a b : ℝ}

private def join (n : ℕ) : ℝ × Vec n ≃ᵐ Vec (n+1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm

private lemma join_apply (x : ℝ) (y : Vec n) :
    join n (x,y) = Fin.cons x y := by
  simp only [join, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]

private lemma join_cont (n : ℕ) : Continuous (join n) := by
  refine continuous_pi fun i => ?_
  have h (p : ℝ × Vec n) : join n p = Fin.cons p.1 p.2 := join_apply p.1 p.2
  simp only [h]
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using (continuous_fst : Continuous (Prod.fst (α := ℝ) (β := Vec n)))
  | succ j =>
    simp only [Fin.cons_succ]
    exact (continuous_apply j).comp continuous_snd

private lemma join_avg (x z : ℝ) (y w : Vec n) :
    avg (join n (x,y)) (join n (z,w)) = join n ((x+z)/2, avg y w) := by
  ext i
  cases i using Fin.cases <;>
    simp [avg, join_apply, div_eq_inv_mul, mul_add]

private def slice (a b : ℝ) (f : Vec (n+1) → ℝ) (x : ℝ) :=
  ∫ y in cube n a b, f (join n (x,y))

private lemma slice_cont {f : Vec (n+1) → ℝ} (hf : Continuous f) :
    Continuous (slice a b f) :=
  continuous_parametric_integral_of_continuous
    (f := fun x y => f (join n (x, y))) (hf.comp (join_cont n)) isCompact_Icc

private lemma split_integral {f : Vec (n+1) → ℝ} (hf : Continuous f) (hab : a < b) :
    (∫ y in cube (n+1) a b, f y) = ∫ x in a..b, slice a b f x := by
  have hem : MeasurePreserving (join n) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
  have he : join n ⁻¹' cube (n+1) a b = Icc a b ×ˢ cube n a b :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) (0 : Fin (n+1))).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  rw [← hem.map_eq, setIntegral_map_equiv, he, Measure.volume_eq_prod, setIntegral_prod,
    intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc]
  · rfl
  · rw [← Measure.volume_eq_prod]
    exact (hf.comp (join_cont n)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private lemma base (f : Vec 0 → ℝ) : (∫ x in cube 0 a b, f x) = f 0 := by
  have h : cube 0 a b = univ := by
    ext x
    simp [cube]
  have e : f = fun _ => f 0 := funext fun x => congrArg f (Subsingleton.elim x 0)
  rw [h, setIntegral_univ]
  conv_lhs => rw [e, integral_const]
  simp [measureReal_def, volume_pi]

private lemma cube_pos (hab : a < b) {f : Vec n → ℝ} (hf : Continuous f)
    (hp : ∀ x, 0 < f x) : 0 < ∫ x in cube n a b, f x := by
  induction n with
  | zero => rw [base]; exact hp _
  | succ n ih =>
    rw [split_integral hf hab]
    refine mass_pos (slice_cont hf) (fun x => ih ?_ (fun _ => hp _)) hab
    exact hf.comp ((join_cont n).comp (continuous_const.prodMk continuous_id))

theorem midpoint_cube (hab : a < b) {f g h : Vec n → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hp : ∀ x, 0 < f x) (hq : ∀ x, 0 < g x) (hr : ∀ x, 0 < h x)
    (hmid : ∀ x y, f x * g y ≤ h (avg x y) ^ 2) :
    (∫ x in cube n a b, f x) * (∫ x in cube n a b, g x) ≤ (∫ x in cube n a b, h x) ^ 2 := by
  induction n with
  | zero =>
    rw [base, base, base]
    simpa only [Subsingleton.elim (avg (0 : Vec 0) 0) 0] using hmid 0 0
  | succ n ih =>
    have hc (x : ℝ) : Continuous fun y : Vec n => join n (x,y) :=
      (join_cont n).comp (continuous_const.prodMk continuous_id)
    rw [split_integral hf hab, split_integral hg hab, split_integral hh hab]
    refine midpoint_interval (slice_cont hf) (slice_cont hg) (slice_cont hh)
      (fun x => cube_pos hab (hf.comp (hc x)) (fun _ => hp _))
      (fun x => cube_pos hab (hg.comp (hc x)) (fun _ => hq _))
      (fun x => cube_pos hab (hh.comp (hc x)) (fun _ => hr _)) ?_ hab
    intro x z
    refine ih (hf.comp (hc x)) (hg.comp (hc z)) (hh.comp (hc ((x+z)/2)))
      (fun _ => hp _) (fun _ => hq _) (fun _ => hr _) ?_
    intro y w
    simpa only [Function.comp_apply, join_avg] using hmid (join n (x,y)) (join n (z,w))

private lemma cube_limit {f : Vec n → ℝ} (hf : Integrable f) :
    Tendsto (fun j : ℕ => ∫ x in cube n (-j) j, f x) atTop (𝓝 (∫ x, f x)) := by
  have hm : Monotone (fun j : ℕ => cube n (-j) j) := by
    intro i j hij
    exact Icc_subset_Icc (fun _ => neg_le_neg (Nat.cast_le.mpr hij)) (fun _ => Nat.cast_le.mpr hij)
  have hu : (⋃ j : ℕ, cube n (-j) j) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨j, hj⟩ := exists_nat_gt ‖x‖
    have h (i) : |x i| ≤ (j : ℝ) := (norm_le_pi_norm x i).trans hj.le
    exact mem_iUnion.mpr ⟨j, fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩
  have h := tendsto_setIntegral_of_monotone (s := fun j : ℕ => cube n (-j) j)
    (fun _ => measurableSet_Icc) hm hf.integrableOn
  rwa [hu, setIntegral_univ] at h

/-- Midpoint Prékopa–Leindler on a finite real coordinate space. -/
theorem midpoint_integral {f g h F G : Vec n → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hp : ∀ x, 0 < f x) (hq : ∀ x, 0 < g x) (hr : ∀ x, 0 < h x)
    (fi : Integrable F) (gi : Integrable G) (hi : Integrable h)
    (hF : F ≤ f) (hG : G ≤ g) (h0 : ∀ x, 0 ≤ F x)
    (hmid : ∀ x y, f x * g y ≤ h (avg x y) ^ 2) :
    (∫ x, F x) * (∫ x, G x) ≤ (∫ x, h x) ^ 2 := by
  refine le_of_tendsto_of_tendsto ((cube_limit fi).mul (cube_limit gi)) ((cube_limit hi).pow 2) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hab : -(j : ℝ) < j := by linarith
  refine le_trans ?_ (midpoint_cube hab hf hg hh hp hq hr hmid)
  have h1 := integral_mono fi.integrableOn
    (hf.continuousOn.integrableOn_compact (show IsCompact (cube n (-j) j) from isCompact_Icc)) hF
  have h2 := integral_mono gi.integrableOn
    (hg.continuousOn.integrableOn_compact (show IsCompact (cube n (-j) j) from isCompact_Icc)) hG
  exact (mul_le_mul_of_nonneg_left h2 (integral_nonneg h0)).trans
    (mul_le_mul_of_nonneg_right h1 (integral_nonneg fun x => (hq x).le))

end LJ.Exp.Transport
