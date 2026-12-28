import LJExp.Rescale.Integral
import LJExp.Rescale.Compact

/-!
# Uniform pressure expansion on compact chemical potential intervals

After subtracting an affine function of `s = t^((m-n)/n)` the scaled
pressure converges pointwise on `s > 1`. Convexity at fixed `b = βt`
gives convergence uniformly on compact subsets. All the estimates
are for the original pressure defined by the grand canonical integral.
-/

open Filter Set Topology
noncomputable section
namespace LJ.Exp
open LJ LJ.Low LJ.LowStatement

/-- The last display of Theorem 1.8 with one threshold for a whole interval. -/
def UniformPressureExpansion : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ μ₁ μ₂ : ℝ, Gen.e m n < μ₁ → μ₁ ≤ μ₂ →
    ∀ ε : ℝ, 0 < ε → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ μ ∈ Icc μ₁ μ₂,
      ∀ t : ℝ, 1 < t → muT m n t = μ →
      |pressure m n β μ - (pT m n t +
        1 / β * rT m n t * (Real.log (1 / β) + fHar m n (ell m n t)))| ≤ ε * (1 / β)

namespace Rescale
variable {m n b s t β : ℝ}

def affine (m n s : ℝ) := |Gen.e m n| * (n * m / 2) * (s - 1) / (m - n)

def remainder (m n b s : ℝ) :=
  scaled m n b s - rT m n 1 * (b * affine m n s - Real.log b)

def limitValue (m n s : ℝ) :=
  rT m n 1 * (Real.log (stretch m n s) - thL m n (ell m n (stretch m n s)))

def error (m n β t : ℝ) :=
  pressure m n β (muT m n t) -
    (pT m n t - 1 / β * rT m n t * (Real.log β + thL m n (ell m n t)))

lemma remainder_convex (hn : 2 < n) (hm : n < m) (hb : 0 < b) :
    ConvexOn ℝ (Ioi 0) (remainder m n b) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro u hu v hv a d ha hd had
  have h := (scaled_convex hn hm hb).2 hu hv ha hd had
  have he : affine m n (a * u + d * v) = a * affine m n u + d * affine m n v := by
    simp only [affine, div_eq_mul_inv]
    linear_combination |Gen.e m n| * (n * m / 2) * (m - n)⁻¹ * had
  simp only [smul_eq_mul, remainder, he] at h ⊢
  linarith only [h, congrArg (fun z => rT m n 1 * Real.log b * z) had]

lemma remainder_sub (hn : 2 < n) (hm : n < m) (hs : 0 < s) (hb : 0 < b) :
    remainder m n b s - limitValue m n s =
      ratio m n s ^ 2 * (b / stretch m n s * error m n (b / stretch m n s) (stretch m n s)) := by
  have ht := stretch_pos m n hs
  have hb' := div_pos hb ht
  have hg : affine m n s = gT m n (stretch m n s) / stretch m n s := (g_scaled hn hm hs).symm
  rw [remainder, limitValue, scaled, error, pT, hg, ← r_scaled hn hs m, Real.log_div hb.ne' ht.ne']
  field_simp
  ring

theorem remainder_limit (hn : 2 < n) (hm : n < m) (hs : 1 < s) :
    Tendsto (fun b => remainder m n b s) atTop (𝓝 (limitValue m n s)) := by
  have hs' := zero_lt_one.trans hs
  have hr := ratio_pos m n hs'
  have ht := stretch_gt hn hm hs
  have ht' := zero_lt_one.trans ht
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨B, hB, h⟩ := expansion hn hm ht (ε := ε / 2 / ratio m n s ^ 2) (by positivity)
  filter_upwards [eventually_ge_atTop (B * stretch m n s)] with b hb
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hbb := (le_div_iff₀ ht').mpr hb
  have hpos := div_pos hb' ht'
  rw [Real.dist_eq, remainder_sub hn hm hs' hb', abs_mul, abs_of_pos (by positivity : 0 < ratio m n s ^ 2),
    abs_mul, abs_of_pos hpos]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h _ hbb) hpos.le) (sq_nonneg _)) ?_
  field_simp
  linarith

theorem compact_expansion (hn : 2 < n) (hm : n < m) {t₁ t₂ : ℝ}
    (ht₁ : 1 < t₁) (ht₂ : 1 < t₂) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, B ≤ β → ∀ t ∈ Icc t₁ t₂,
      |error m n β t| ≤ ε * (1 / β) := by
  let x := coord m n t₁
  let y := coord m n t₂
  have hx : 1 < x := coord_gt hn hm ht₁
  have hy : 1 < y := coord_gt hn hm ht₂
  have hr := ratio_pos m n (zero_lt_one.trans hy)
  have hconv := convex_uniform (fun _ => remainder_convex hn hm) (fun _ => remainder_limit hn hm)
    (K := Icc x y) isCompact_Icc (fun _ hz => hx.trans_le hz.1)
    (ε := ratio m n y ^ 2 * ε) (by positivity)
  obtain ⟨B, hB⟩ := eventually_atTop.mp hconv
  refine ⟨max 1 B, by positivity, ?_⟩
  intro β hβ t ht
  have hb := zero_lt_one.trans_le ((le_max_left _ _).trans hβ)
  have ht' : 1 < t := ht₁.trans_le ht.1
  have ht0 := zero_lt_one.trans ht'
  have hn0 : 0 < n := by linarith
  have hmn : 0 < m - n := by linarith
  let s := coord m n t
  have hs : 0 < s := zero_lt_one.trans (coord_gt hn hm ht')
  have hxy : s ∈ Icc x y := ⟨Real.rpow_le_rpow (zero_lt_one.trans ht₁).le ht.1 (by positivity),
    Real.rpow_le_rpow ht0.le ht.2 (by positivity)⟩
  have hby : B ≤ β * t := ((le_max_right _ _).trans hβ).trans (le_mul_of_one_le_right hb.le ht'.le)
  have h := hB _ hby s hxy
  have hst : stretch m n s = t := stretch_coord hn hm ht0
  rw [remainder_sub hn hm hs (mul_pos hb ht0), hst, mul_div_cancel_right₀ _ ht0.ne',
    abs_mul, abs_of_pos (pow_pos (ratio_pos m n hs) 2), abs_mul, abs_of_pos hb] at h
  have hmono : ratio m n y ≤ ratio m n s :=
    Real.rpow_le_rpow_of_nonpos hs hxy.2 (neg_nonpos.mpr (by positivity))
  have h1 := le_of_mul_le_mul_left (h.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hmono 2) he.le))
    (pow_pos (ratio_pos m n hs) 2)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ hb, mul_comm]
  exact h1

lemma mu_strict (hn : 2 < n) (hm : n < m) {u v : ℝ} (_hu : 1 < u) (hv : 1 < v)
    (h : muT m n u ≤ muT m n v) : u ≤ v := by
  by_contra! h'
  have h1 := muT_rate hn hm hv.le h'.le
  have h2 := mul_pos (mul_pos (abs_e hn hm).2 (show 0 < m / 2 by linarith)) (sub_pos.mpr h')
  linarith

end Rescale

theorem uniformPressureExpansion : UniformPressureExpansion := by
  intro m n hn hm μ₁ μ₂ h₁ h₂ ε he
  obtain ⟨u, ⟨hu, hmu⟩, -⟩ := exists_unique_t hn hm h₁
  obtain ⟨v, ⟨hv, hmv⟩, -⟩ := exists_unique_t hn hm (h₁.trans_le h₂)
  obtain ⟨B, hB, h⟩ := Rescale.compact_expansion hn hm hu hv he
  refine ⟨B, hB, ?_⟩
  intro β hb μ hi t ht hμ
  have h1 := Rescale.mu_strict hn hm hu ht (by rw [hmu, hμ]; exact hi.1)
  have h2 := Rescale.mu_strict hn hm ht hv (by rw [hmv, hμ]; exact hi.2)
  have h3 := h β hb t ⟨h1, h2⟩
  have e : harmConst m n (ell m n t) = thL m n (ell m n t) := by
    rw [harmConst_eq hn hm (ell_pos hn hm (by linarith))]; unfold thL; ring
  rw [← hμ, fHar, e, one_div, Real.log_inv, ← one_div]
  refine le_of_eq_of_le ?_ h3
  unfold Rescale.error
  congr 1
  ring

end LJ.Exp
