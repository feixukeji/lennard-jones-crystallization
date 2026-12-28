import LJExp.Rescale.Weight
import LJLow.ProofGibbs

/-! # The scaled partition function and its thermodynamic limit -/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Rescale
open LJ LJ.Low LJ.LowStatement

variable {m n b L s : ℝ}

def total (L : ℝ) (f : ∀ N : ℕ, (Fin N → Plane) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' N : ℕ, ((N.factorial : ℝ≥0∞))⁻¹ *
    ∫⁻ x in {x : Fin N → Plane | ∀ i, x i ∈ squareBox L}, f N x

def logZ (m n b L s : ℝ) :=
  lX m n (b / stretch m n s) (muT m n (stretch m n s)) (ratio m n s * L)

private lemma scale_sector (hn : 2 < n) (hm : n < m) (hs : 0 < s) (b L : ℝ) (N : ℕ) :
    ∫⁻ x in {x : Fin N → Plane | ∀ i, x i ∈ squareBox L},
       ENNReal.ofReal (Real.exp (logWeight m n b s N x)) =
    cT (Fin N) (squareBox (ratio m n s * L))
      (gW m n (b / stretch m n s) (muT m n (stretch m n s))) := by
  let r := ratio m n s
  let t := stretch m n s
  have hr : 0 < r := ratio_pos _ _ hs
  let B := fun L => {x : Fin N → Plane | ∀ i, x i ∈ squareBox L}
  let W := fun x : Fin N → Plane =>
    ENNReal.ofReal (Real.exp (b / t * (muT m n t * N - Gen.energy m n x)))
  have he : Measurable (Gen.energy m n (N := N)) := by
    rw [show Gen.energy m n (N := N) = HF m n by funext x; exact (HF_energy hn hm x).symm]
    exact measurable_HF m n
  have hW : Measurable W := ((he.const_sub _).const_mul _).exp.ennreal_ofReal
  have hB (u) : MeasurableSet (B u) := Low.measurableSet_pi (isCompact_squareBox u).isClosed.measurableSet
  have h1 := lint_smul volume (hW.indicator (hB (r * L))) hr
  have h2 (x : Fin N → Plane) : (B (r * L)).indicator W (r • x) =
      (B L).indicator (fun y => W (r • y)) x := by
    have e : r • x ∈ B (r * L) ↔ x ∈ B L := by
      refine forall_congr' fun i => forall_congr' fun j => ?_
      change (0 ≤ r * x i j ∧ r * x i j ≤ r * L) ↔ (0 ≤ x i j ∧ x i j ≤ L)
      rw [mul_le_mul_iff_right₀ hr, mul_nonneg_iff_of_pos_left hr]
    by_cases hx : x ∈ B L
    · rw [indicator_of_mem (e.mpr hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (mt e.mp hx), indicator_of_notMem hx]
  simp_rw [h2] at h1
  rw [lintegral_indicator (hB L), lintegral_indicator (hB (r * L)), finrank_conf,
    Fintype.card_fin] at h1
  have h3 (x : Fin N → Plane) : ENNReal.ofReal (Real.exp (logWeight m n b s N x)) =
      ENNReal.ofReal (r ^ (2 * N)) * W (r • x) := by
    have ej : Real.exp (2 * N * Real.log r) = r ^ (2 * N) := by
      rw [← Real.exp_log (pow_pos hr (2 * N)), Real.log_pow]
      push_cast; rfl
    rw [logWeight, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, ej]
  simp_rw [h3]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (Local.ae_injective N)] with x hx
  rw [gW_im _ _ _ _ hx, Fintype.card_fin, HF_energy hn hm]

lemma total_eq (hn : 2 < n) (hm : n < m) (hb : 0 < b) (hs : 0 < s) (L : ℝ) :
    total L (fun N x => ENNReal.ofReal (Real.exp (logWeight m n b s N x))) =
      ENNReal.ofReal (Real.exp (logZ m n b L s)) := by
  rw [logZ, ← GB.cI_eq_lX hn hm (div_pos hb (stretch_pos _ _ hs))]
  exact tsum_congr fun N => congrArg (_ * ·) (scale_sector hn hm hs b L N)

private lemma total_norm (hn : 2 < n) (hm : n < m) (hb : 0 < b) (hs : 0 < s)
    (L c : ℝ) :
    total L (fun N x => ENNReal.ofReal (Real.exp (logWeight m n b s N x - c))) =
      ENNReal.ofReal (Real.exp (logZ m n b L s - c)) := by
  have h (y : ℝ) : ENNReal.ofReal (Real.exp (y - c)) =
      ENNReal.ofReal (Real.exp (-c)) * ENNReal.ofReal (Real.exp y) := by
    rw [sub_eq_neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [h]
  rw [← total_eq hn hm hb hs]
  unfold total
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun N => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]

private lemma total_mix {f g : ∀ N : ℕ, (Fin N → Plane) → ℝ≥0∞}
    (hf : ∀ N, Measurable (f N)) (a d : ℝ) (L : ℝ) :
    total L (fun N x => ENNReal.ofReal a * f N x + ENNReal.ofReal d * g N x) =
    ENNReal.ofReal a * total L f + ENNReal.ofReal d * total L g := by
  unfold total
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun N => ?_
  rw [lintegral_add_left ((hf N).const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_add, mul_left_comm, mul_left_comm _ (ENNReal.ofReal d)]

theorem logZ_convex (hn : 2 < n) (hm : n < m) (hb : 0 < b) (L : ℝ) :
    ConvexOn ℝ (Ioi 0) (logZ m n b L) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro u hu v hv a d ha hd had
  let F := logZ m n b L
  let w := a * u + d * v
  let c := a * F u + d * F v
  have hw : 0 < w := (convex_Ioi (0 : ℝ)) hu hv ha hd had
  let f := fun s N x => ENNReal.ofReal (Real.exp (logWeight m n b s N x - F s))
  have hmass (s : ℝ) (hs : 0 < s) : total L (f s) = 1 := by
    unfold f F
    rw [total_norm hn hm hb hs, sub_self, Real.exp_zero, ENNReal.ofReal_one]
  have hf (N) : Measurable (f u N) :=
    ((logWeight_meas hn hm b u N).sub_const _).exp.ennreal_ofReal
  have h : total L (fun N x => ENNReal.ofReal (Real.exp (logWeight m n b w N x - c))) ≤
      total L (fun N x => ENNReal.ofReal a * f u N x + ENNReal.ofReal d * f v N x) := by
    refine ENNReal.tsum_le_tsum fun N => mul_le_mul_right (lintegral_mono fun x => ?_) _
    have h1 := (logWeight_convex hn hm b N x).2 hu hv ha hd had
    have h2 := convexOn_exp.2 (mem_univ (logWeight m n b u N x - F u))
      (mem_univ (logWeight m n b v N x - F v)) ha hd had
    simp only [smul_eq_mul] at h1 h2
    dsimp only [f]
    rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hd,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact le_trans (Real.exp_le_exp.mpr (by unfold w c; linarith only [h1])) h2
  rw [total_norm hn hm hb hw, total_mix hf, hmass _ hu, hmass _ hv, mul_one, mul_one,
    ← ENNReal.ofReal_add ha hd, had] at h
  exact sub_nonpos.mp (Real.exp_le_one_iff.mp ((ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h))

def scaled (m n b s : ℝ) := ratio m n s ^ 2 * (b / stretch m n s *
  pressure m n (b / stretch m n s) (muT m n (stretch m n s)))

lemma logZ_limit (hn : 2 < n) (hm : n < m) (hb : 0 < b) (hs : 0 < s) :
    Tendsto (fun L => logZ m n b L s / L ^ 2) atTop (𝓝 (scaled m n b s)) := by
  have hr := ratio_pos m n hs
  have ht := stretch_pos m n hs
  have h := (GB.lX_rate hn hm (div_pos hb ht) (muT m n (stretch m n s))).comp
    (tendsto_id.const_mul_atTop hr)
  refine ((h.const_mul _).const_mul _).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  simp only [Function.comp_apply, logZ, id_eq]
  field_simp

theorem scaled_convex (hn : 2 < n) (hm : n < m) (hb : 0 < b) :
    ConvexOn ℝ (Ioi 0) (scaled m n b) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro u hu v hv a d ha hd had
  have hw : 0 < a * u + d * v := (convex_Ioi (0 : ℝ)) hu hv ha hd had
  refine le_of_tendsto_of_tendsto (logZ_limit hn hm hb hw)
    (((logZ_limit hn hm hb hu).const_mul a).add ((logZ_limit hn hm hb hv).const_mul d)) ?_
  refine Eventually.of_forall fun L => ?_
  dsimp only
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right ((logZ_convex hn hm hb L).2 hu hv ha hd had) (sq_nonneg _)

end LJ.Exp.Rescale
