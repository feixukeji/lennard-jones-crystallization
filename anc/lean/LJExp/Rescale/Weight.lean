import LJExp.Expansion
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Convexity after a change of length and temperature

Put `s = t ^ ((m-n)/n)`, `b = βt`. In the coordinates `x = r y`
with `r = t ^ (-1/n)`, the interaction and chemical potential terms in
the exponent are affine in `s` at fixed `b`. The log Jacobian is a
nonpositive multiple of `log s`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Rescale
open LJ LJ.Low LJ.LowStatement

def stretch (m n s : ℝ) := s ^ (n / (m - n))
def ratio (m n s : ℝ) := s ^ (-(1 / (m - n)))
def coord (m n t : ℝ) := t ^ ((m - n) / n)

variable {m n s t b L : ℝ}

lemma stretch_pos (m n : ℝ) (hs : 0 < s) : 0 < stretch m n s :=
  Real.rpow_pos_of_pos hs _

lemma ratio_pos (m n : ℝ) (hs : 0 < s) : 0 < ratio m n s :=
  Real.rpow_pos_of_pos hs _

lemma stretch_gt (hn : 2 < n) (hm : n < m) (hs : 1 < s) : 1 < stretch m n s :=
  Real.one_lt_rpow hs (div_pos (by linarith) (by linarith))

lemma coord_gt (hn : 2 < n) (hm : n < m) (ht : 1 < t) : 1 < coord m n t :=
  Real.one_lt_rpow ht (div_pos (by linarith) (by linarith))

lemma stretch_coord (hn : 2 < n) (hm : n < m) (ht : 0 < t) :
    stretch m n (coord m n t) = t := by
  have hn0 : n ≠ 0 := by linarith
  have hmn : m - n ≠ 0 := by linarith
  rw [stretch, coord, ← Real.rpow_mul ht.le, show (m - n) / n * (n / (m - n)) = 1 by
    field_simp, Real.rpow_one]

lemma ratio_eq (hn : 2 < n) (hs : 0 < s) (m : ℝ) :
    ratio m n s = stretch m n s ^ (-(1 / n)) := by
  have hn0 : n ≠ 0 := by linarith
  rw [ratio, stretch, ← Real.rpow_mul hs.le]
  congr 1
  field_simp

lemma stretch_pow (hn : 2 < n) (hm : n < m) (hs : 0 < s) :
    stretch m n s ^ (m / n) = stretch m n s * s := by
  have hn0 : n ≠ 0 := by linarith
  have hmn : m - n ≠ 0 := by linarith
  rw [stretch, ← Real.rpow_mul hs.le, show n / (m - n) * (m / n) = n / (m - n) + 1 by
    field_simp; ring, Real.rpow_add hs, Real.rpow_one]

lemma mu_scaled (hn : 2 < n) (hm : n < m) (hs : 0 < s) :
    muT m n (stretch m n s) / stretch m n s =
      |Gen.e m n| * (n * (1 + m / 2) * s - m * (1 + n / 2)) / (m - n) := by
  have ht := stretch_pos m n hs
  rw [muT_eq hn hm ht, stretch_pow hn hm hs]
  field_simp

lemma g_scaled (hn : 2 < n) (hm : n < m) (hs : 0 < s) :
    gT m n (stretch m n s) / stretch m n s =
      |Gen.e m n| * (n * m / 2) * (s - 1) / (m - n) := by
  have ht := stretch_pos m n hs
  rw [gT_eq hn hm ht, stretch_pow hn hm hs]
  field_simp

lemma r_scaled (hn : 2 < n) (hs : 0 < s) (m : ℝ) :
    ratio m n s ^ 2 * rT m n (stretch m n s) = rT m n 1 := by
  have hr := ratio_pos m n hs
  rw [rT, ell, ← ratio_eq hn hs m, mul_pow, rT, ell, Real.one_rpow, mul_one]
  rw [← mul_assoc, mul_inv, ← mul_assoc, mul_comm (ratio m n s ^ 2),
    mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

private lemma V_scaled (_hn : 2 < n) (hm : n < m) (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x) :
    Gen.V m n (ratio m n s * x) / stretch m n s =
      (n * s * x ^ (-m) - m * x ^ (-n)) / (m - n) := by
  have hr := ratio_pos m n hs
  have ht := stretch_pos m n hs
  have hmn : m - n ≠ 0 := by linarith
  have h1 : ratio m n s ^ (-n) = stretch m n s := by
    rw [ratio, stretch, ← Real.rpow_mul hs.le]; congr 1; ring
  have h2 : ratio m n s ^ (-m) = stretch m n s * s := by
    rw [ratio, stretch, ← Real.rpow_mul hs.le,
      show -(1 / (m - n)) * -m = n / (m - n) + 1 by field_simp; ring,
      Real.rpow_add hs, Real.rpow_one]
  rw [Gen.V, Real.mul_rpow hr.le hx, Real.mul_rpow hr.le hx, h1, h2]
  field_simp

def affineEnergy (m n s : ℝ) {N : ℕ} (x : Fin N → Plane) :=
  ∑ i, ∑ j ∈ Finset.Ioi i,
    (n * s * dist (x i) (x j) ^ (-m) - m * dist (x i) (x j) ^ (-n)) / (m - n)

lemma energy_scaled (hn : 2 < n) (hm : n < m) (hs : 0 < s) {N : ℕ} (x : Fin N → Plane) :
    Gen.energy m n (ratio m n s • x) / stretch m n s = affineEnergy m n s x := by
  simp only [Gen.energy, Finset.sum_div, Pi.smul_apply, dist_smul₀,
    Real.norm_of_nonneg (ratio_pos m n hs).le, V_scaled hn hm hs dist_nonneg, affineEnergy]

def logWeight (m n b s : ℝ) (N : ℕ) (x : Fin N → Plane) : ℝ :=
  2 * N * Real.log (ratio m n s) + b / stretch m n s *
    (muT m n (stretch m n s) * N - Gen.energy m n (ratio m n s • x))

lemma logWeight_meas (hn : 2 < n) (hm : n < m) (b s : ℝ) (N : ℕ) :
    Measurable (logWeight m n b s N) := by
  have he : Measurable (Gen.energy m n (N := N)) := by
    rw [show Gen.energy m n (N := N) = HF m n by funext x; exact (HF_energy hn hm x).symm]
    exact measurable_HF m n
  exact (((he.comp (measurable_const_smul (ratio m n s))).const_sub _).const_mul _).const_add _

private lemma logWeight_eq (hn : 2 < n) (hm : n < m) (hs : 0 < s) (b : ℝ)
    (N : ℕ) (x : Fin N → Plane) :
    logWeight m n b s N x = -(2 * N / (m - n)) * Real.log s +
      b * ((|Gen.e m n| * (n * (1 + m / 2) * s - m * (1 + n / 2)) / (m - n)) * N -
        affineEnergy m n s x) := by
  rw [logWeight, ← energy_scaled hn hm hs, ← mu_scaled hn hm hs,
    show Real.log (ratio m n s) = -(1 / (m - n)) * Real.log s from Real.log_rpow hs _]
  ring

lemma logWeight_convex (hn : 2 < n) (hm : n < m) (b : ℝ) (N : ℕ) (x : Fin N → Plane) :
    ConvexOn ℝ (Ioi 0) (fun s => logWeight m n b s N x) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro u hu v hv a d ha hd had
  have hs := (convex_Ioi (0 : ℝ)) hu hv ha hd had
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hu hv ha hd had
  simp only [smul_eq_mul] at hs hlog ⊢
  have hE : affineEnergy m n (a * u + d * v) x =
      a * affineEnergy m n u x + d * affineEnergy m n v x := by
    unfold affineEnergy
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    congr 1
    linear_combination m * dist (x i) (x j) ^ (-n) * had
  rw [logWeight_eq hn hm hs, logWeight_eq hn hm hu, logWeight_eq hn hm hv, hE]
  have hj := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ 2 * N / (m - n) from div_nonneg (by positivity) (sub_nonneg.mpr hm.le))
  have hconst := congrArg (fun z => b * (|Gen.e m n| * (m * (1 + n / 2)) / (m - n)) * N * z) had
  simp only [div_eq_mul_inv] at hj hconst ⊢
  linarith only [hj, hconst]

end LJ.Exp.Rescale
