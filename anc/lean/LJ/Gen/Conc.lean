import LJ.Gen.Sharp
import LJ.Gen.Limit
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Large exponents: the weight moves to infinity

For the normalised potential `v(s) = (q t^{-p} s^{-p} - p t^{-q} s^{-q}) / (p - q)`, `t = a²` the
squared optimal spacing, `W` is small on every bounded interval when `q` is large, uniformly in
`p > q`, and `v(1) → -1`.  Hence the sharp minorants converge uniformly to the limit of the
normalised direct profiles.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq hexNat h Node CardinalData)
open LJCheck (dD Interp)

/-- `v(s) = (q t^{-p} s^{-p} - p t^{-q} s^{-q}) / (p - q)`. -/
structure PowPair.Norm (L : PowPair) (t : ℝ) : Prop where
  t0 : 0 < t
  hA : L.A = L.q * t ^ (-L.p) / (L.p - L.q)
  hB : L.B = L.p * t ^ (-L.q) / (L.p - L.q)

/-! ### The logarithmic sum -/

/-- `∑_{v ≠ 0} |v|^{-2q} log |v|²`. -/
noncomputable def Sl (q : ℝ) : ℝ := ∑' p : NZ, (hexNat p.1 : ℝ) ^ (-q) * Real.log (hexNat p.1)

lemma log_term {q : ℝ} (hq : 3 ≤ q) (p : NZ) :
    0 ≤ (hexNat p.1 : ℝ) ^ (-q) * Real.log (hexNat p.1) ∧
    (hexNat p.1 : ℝ) ^ (-q) * Real.log (hexNat p.1) ≤
      (2 : ℝ) ^ (3 - q) * (hexNat p.1 : ℝ) ^ (-(2 : ℝ)) := by
  have h0 := hexNat_pos p
  have h1 : (1 : ℝ) ≤ hexNat p.1 := by exact_mod_cast one_le_hexNat p
  have hl := Real.log_nonneg h1
  refine ⟨mul_nonneg (Real.rpow_nonneg h0.le _) hl, ?_⟩
  by_cases h : hexNat p.1 = 1
  · rw [h]; simp only [Nat.cast_one, Real.log_one, mul_zero, Real.one_rpow, mul_one]
    exact Real.rpow_nonneg (by norm_num) _
  · have h2 : (2 : ℝ) ≤ hexNat p.1 := by
      have h3 : 1 ≤ hexNat p.1 := by exact_mod_cast h1
      have h4 : 2 ≤ hexNat p.1 := by omega
      exact_mod_cast h4
    calc (hexNat p.1 : ℝ) ^ (-q) * Real.log (hexNat p.1)
        ≤ (hexNat p.1 : ℝ) ^ (-q) * (hexNat p.1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h0.le _)
          linarith [Real.log_le_sub_one_of_pos h0]
      _ = (hexNat p.1 : ℝ) ^ (3 - q) * (hexNat p.1 : ℝ) ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_add_one h0.ne', ← Real.rpow_add h0]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)) (Real.rpow_nonneg h0.le _)

lemma Sl_bound {q : ℝ} (hq : 3 ≤ q) :
    Summable (fun p : NZ => (hexNat p.1 : ℝ) ^ (-q) * Real.log (hexNat p.1)) ∧
    0 ≤ Sl q ∧ Sl q ≤ (2 : ℝ) ^ (3 - q) * Zs 2 := by
  have h2 := (summable_Zs (σ := 2) (by norm_num)).mul_left ((2 : ℝ) ^ (3 - q))
  have h1 := Summable.of_nonneg_of_le (fun p => (log_term hq p).1) (fun p => (log_term hq p).2) h2
  refine ⟨h1, tsum_nonneg fun p => (log_term hq p).1, ?_⟩
  unfold Sl Zs
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun p => (log_term hq p).2) h1 h2

lemma one_le_Zs {q : ℝ} (hq : 1 < q) : 1 ≤ Zs q := by
  have h1 := (summable_Zs hq).le_tsum (⟨(1, 0), by decide⟩ : NZ)
    fun p _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2 : hexNat ((1, 0) : ℤ × ℤ) = 1 := by decide
  dsimp only at h1
  rw [h2, Nat.cast_one, Real.one_rpow] at h1
  exact h1

section

variable {p q : ℝ} (hq : 3 ≤ q) (hpq : q < p)

include hq hpq

lemma Zs_anti : Zs p ≤ Zs q := by
  refine Summable.tsum_le_tsum (fun r => ?_) (summable_Zs (by linarith)) (summable_Zs (by linarith))
  have h1 : (1 : ℝ) ≤ hexNat r.1 := by exact_mod_cast one_le_hexNat r
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

/-- `Z(q) - Z(p) ≤ (p - q) S(q)`. -/
lemma Zs_diff : Zs q - Zs p ≤ (p - q) * Sl q := by
  have h1 := summable_Zs (σ := q) (by linarith)
  have h2 := summable_Zs (σ := p) (by linarith)
  unfold Zs Sl
  rw [← h1.tsum_sub h2, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun r => ?_) (h1.sub h2) ((Sl_bound hq).1.mul_left _)
  have h0 := hexNat_pos r
  have h3 : (hexNat r.1 : ℝ) ^ (-p) = (hexNat r.1 : ℝ) ^ (-q) * (hexNat r.1 : ℝ) ^ (-(p - q)) := by
    rw [← Real.rpow_add h0]; congr 1; ring
  have h4 : 1 - (p - q) * Real.log (hexNat r.1) ≤ (hexNat r.1 : ℝ) ^ (-(p - q)) := by
    rw [Real.rpow_def_of_pos h0]
    have := Real.add_one_le_exp (Real.log (hexNat r.1) * -(p - q))
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg h0.le (-q))
  rw [h3]
  linarith

/-- A lower bound for `a^{2(p-q)}`. -/
lemma Zs_ratio_gen {ρ : ℝ} (hρ : 0 < ρ) (hS : Sl q ≤ Real.log ρ⁻¹) :
    ρ ^ (p - q) * Zs q ≤ Zs p := by
  have h1 := summable_Zs (σ := q) (by linarith)
  have h2 := summable_Zs (σ := p) (by linarith)
  have hs := (Sl_bound hq).1
  have hd : 0 < p - q := by linarith
  have hZ := one_le_Zs (q := q) (by linarith)
  set l := Real.log ρ⁻¹ with hl
  have key : ρ ^ (p - q) * ((1 + (p - q) * l) * Zs q - (p - q) * Sl q) ≤ Zs p := by
    have e : (1 + (p - q) * l) * Zs q - (p - q) * Sl q =
        ∑' r : NZ, ((1 + (p - q) * l) * (hexNat r.1 : ℝ) ^ (-q) -
          (p - q) * ((hexNat r.1 : ℝ) ^ (-q) * Real.log (hexNat r.1))) := by
      rw [(h1.mul_left _).tsum_sub (hs.mul_left _), tsum_mul_left, tsum_mul_left]; rfl
    rw [e, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun r => ?_)
      (((h1.mul_left _).sub (hs.mul_left _)).mul_left _) h2
    have h0 := hexNat_pos r
    have h3 : (hexNat r.1 : ℝ) ^ (-p) = ρ ^ (p - q) * ((hexNat r.1 : ℝ) ^ (-q) *
        (ρ⁻¹ / (hexNat r.1 : ℝ)) ^ (p - q)) := by
      rw [Real.div_rpow (by positivity) h0.le,
        Real.inv_rpow hρ.le, show -p = -q - (p - q) by ring, Real.rpow_sub h0]
      have := (Real.rpow_pos_of_pos hρ (p - q)).ne'
      field_simp
    rw [h3]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hρ.le _)
    have h4 : 1 + (p - q) * (l - Real.log (hexNat r.1)) ≤
        (ρ⁻¹ / (hexNat r.1 : ℝ)) ^ (p - q) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_div (by positivity) h0.ne', ← hl]
      have := Real.add_one_le_exp ((l - Real.log (hexNat r.1)) * (p - q))
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg h0.le (-q))
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hρ.le _)) key
  have hl0 : 0 ≤ l := (Sl_bound hq).2.1.trans hS
  have : Sl q ≤ l * Zs q := by nlinarith
  nlinarith

lemma Zs_ratio (hS : Sl q ≤ 1 / 3) : (2 / 3 : ℝ) ^ (p - q) * Zs q ≤ Zs p := by
  refine Zs_ratio_gen hq hpq (by norm_num) (hS.trans ?_)
  have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < (2 / 3)⁻¹)
  norm_num at this ⊢; linarith

end

/-! ### Auxiliary bounds -/

lemma uMt_le {u : ℝ} (hu : 0 < u) : u * Mt u ≤ 18 := by
  rcases le_or_gt u kappa with h | h
  · have h1 := Nt_le (dual_arg hu h)
    have hk := kappa_pos
    have h2 : kappa ≤ 4 := by
      unfold kappa
      rw [div_le_iff₀ b_pos]
      have h1 := Real.pi_lt_d2
      nlinarith [b_sq, b_pos]
    rw [Mt_dual hu]
    calc u * (kappa / u * Nt (kappa ^ 2 / u)) = kappa * Nt (kappa ^ 2 / u) := by field_simp
      _ ≤ kappa * 1 := mul_le_mul_of_nonneg_left h1 hk.le
      _ ≤ 18 := by linarith
  · have h1 := Mt_le_large (kappa_large.trans h.le)
    have h2 := Real.pow_div_factorial_le_exp u hu.le 2
    have h3 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-u)).le
    rw [h3] at h4
    norm_num [Nat.factorial] at h4
    have h5 := mul_le_mul_of_nonneg_left h1 hu.le
    nlinarith

/-- `φ_σ` is bounded uniformly on `[0, ∞)` for `σ ≤ κ`. -/
lemma phi_bound_unif : ∃ D, 0 ≤ D ∧ ∀ τ : ℝ, 0 < τ → τ ≤ kappa → ∀ s, 0 ≤ s → |phi τ s| ≤ D := by
  obtain ⟨D, hD, h⟩ := phi_bound_small
  refine ⟨D + 1, by positivity, fun τ τ0 hτ s hs => ?_⟩
  have h1 := h τ τ0 hτ 0 le_rfl
  have hM := Mt_pos τ0
  have hk := kappa_pos
  have h2 := Mt_ge_small τ0 hτ
  have e0 : phi τ 0 = -(Mt' τ / Mt τ ^ 2) := by unfold phi ef; simp
  have he := Real.exp_pos (-τ * s)
  have he1 : Real.exp (-τ * s) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  have h3 : τ * s * Real.exp (-τ * s) ≤ 1 := by
    have h4 := Real.add_one_le_exp (τ * s)
    have h5 : Real.exp (τ * s) * Real.exp (-τ * s) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have h6 : s * Real.exp (-τ * s) ≤ Mt τ := by
    refine le_trans ?_ h2
    rw [le_div_iff₀ (by positivity)]
    nlinarith [kappa_large]
  have e1 : phi τ s = phi τ 0 * Real.exp (-τ * s) - s * Real.exp (-τ * s) / Mt τ := by
    rw [e0]; unfold phi ef; ring
  rw [e1]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos he]
    have : |phi τ 0| ≤ D := by linarith
    exact (mul_le_of_le_one_right (abs_nonneg _) he1).trans this
  · rw [abs_of_nonneg (by positivity), div_le_one hM]; exact h6

lemma Gamma_ge {q Y : ℝ} (hq : 1 ≤ q) (hY : 0 < Y) : Y ^ q * Real.exp (-(2 * Y)) ≤ Real.Gamma q := by
  have hq0 : 0 < q := by linarith
  rw [Real.Gamma_eq_integral hq0]
  have hi := Real.GammaIntegral_convergent hq0
  have hs : Ioc Y (2 * Y) ⊆ Ioi 0 := fun x hx => hY.trans hx.1
  calc Y ^ q * Real.exp (-(2 * Y))
      = ∫ _ in Ioc Y (2 * Y), Real.exp (-(2 * Y)) * Y ^ (q - 1) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith),
          Real.rpow_sub_one hY.ne']
        field_simp; ring
    _ ≤ ∫ x in Ioc Y (2 * Y), Real.exp (-x) * x ^ (q - 1) := by
        refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) (hi.mono_set hs)
          measurableSet_Ioc fun x hx => ?_
        exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hx.2]))
          (Real.rpow_le_rpow hY.le hx.1.le (by linarith)) (Real.rpow_nonneg hY.le _)
          (Real.exp_pos _).le
    _ ≤ _ := by
        refine setIntegral_mono_set hi ?_ (Eventually.of_forall hs)
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hx) _)

/-- `Γ(q + 1 + d) ≤ Γ(q + 1) (q + 1)^d` for `0 < d ≤ 1`. -/
lemma Gamma_add_le {q d : ℝ} (hq : 0 < q) (hd : 0 < d) (hd1 : d ≤ 1) :
    Real.Gamma (q + 1 + d) ≤ Real.Gamma (q + 1) * (q + 1) ^ d := by
  have h0 := Real.Gamma_pos_of_pos (by linarith : 0 < q + 1)
  have h2 : Real.Gamma (q + 1 + 1) = (q + 1) * Real.Gamma (q + 1) :=
    Real.Gamma_add_one (by linarith)
  rcases hd1.eq_or_lt with h | h
  · rw [h, h2, Real.rpow_one, mul_comm]
  · have h1 := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := q + 1) (t := q + 1 + 1)
      (a := 1 - d) (b := d) (by linarith) (by linarith) (by linarith) hd (by ring)
    rw [show (1 - d) * (q + 1) + d * (q + 1 + 1) = q + 1 + d by ring, h2,
      Real.mul_rpow (by linarith) h0.le, mul_left_comm, ← Real.rpow_add h0,
      show 1 - d + d = 1 by ring, Real.rpow_one] at h1
    linarith

namespace PowPair

variable (L : PowPair) {t : ℝ} (N : L.Norm t)

lemma d_pos : 0 < L.p - L.q := sub_pos.mpr L.hpq

include N

lemma t_rpow : t ^ (L.p - L.q) * Zs L.q = Zs L.p := by
  have hd := L.d_pos
  have h1 := L.stat
  have hp := L.p0
  have hq := L.q0
  have t1 := Real.rpow_pos_of_pos N.t0 (-L.p)
  have e : t ^ (-L.q) = t ^ (L.p - L.q) * t ^ (-L.p) := by
    rw [← Real.rpow_add N.t0]; congr 1; ring
  rw [N.hA, N.hB, e] at h1
  have h2 : (L.p * L.q * t ^ (-L.p) / (L.p - L.q)) * (t ^ (L.p - L.q) * Zs L.q) =
      (L.p * L.q * t ^ (-L.p) / (L.p - L.q)) * Zs L.p := by
    linear_combination -h1
  exact mul_left_cancel₀ (by positivity) h2

variable (hq3 : 3 ≤ L.q)

include hq3

lemma t_le_one : t ≤ 1 := by
  by_contra h
  have h1 := Real.one_lt_rpow (not_le.mp h) L.d_pos
  have h2 := L.t_rpow N
  have h3 := Zs_anti hq3 L.hpq
  have h4 := one_le_Zs L.hq
  nlinarith

lemma t_ge_gen {ρ : ℝ} (hρ : 0 < ρ) (hS : Sl L.q ≤ Real.log ρ⁻¹) : ρ ≤ t := by
  by_contra h
  have h1 := Real.rpow_lt_rpow N.t0.le (not_le.mp h) L.d_pos
  have h2 := L.t_rpow N
  have h3 := Zs_ratio_gen hq3 L.hpq hρ hS
  have h4 := one_le_Zs L.hq
  nlinarith

lemma t_ge (hS : Sl L.q ≤ 1 / 3) : 2 / 3 ≤ t := by
  by_contra h
  have h1 := Real.rpow_lt_rpow N.t0.le (not_le.mp h) L.d_pos
  have h2 := L.t_rpow N
  have h3 := Zs_ratio hq3 L.hpq hS
  have h4 := one_le_Zs L.hq
  nlinarith

/-- `v(1)` is close to `-1`. -/
lemma v_one (hS : L.q * Sl L.q ≤ 1) : -1 ≤ L.v 1 ∧ L.v 1 ≤ -1 + L.q * Sl L.q := by
  have hd := L.d_pos
  have hq := L.q0
  have hp := L.p0
  have ht := N.t0
  have e : L.v 1 = L.A - L.B := by unfold v; simp
  constructor
  · have h1 := one_add_mul_self_le_rpow_one_add (s := t ^ (-L.q) - 1) (p := L.p / L.q)
      (by linarith [Real.rpow_pos_of_pos ht (-L.q)]) (by rw [le_div_iff₀ hq]; linarith [L.hpq])
    rw [add_sub_cancel, ← Real.rpow_mul ht.le, show -L.q * (L.p / L.q) = -L.p by field_simp] at h1
    rw [e, N.hA, N.hB, ← sub_div, le_div_iff₀ hd]
    have h2 := mul_le_mul_of_nonneg_left h1 hq.le
    have h3 : L.q * (1 + L.p / L.q * (t ^ (-L.q) - 1)) = L.q + L.p * (t ^ (-L.q) - 1) := by
      field_simp
    rw [h3] at h2
    linarith
  · have hs := L.t_rpow N
    have h1 := Zs_diff hq3 L.hpq
    have hZp := one_le_Zs L.p1
    have hSl := (Sl_bound hq3).2.1
    have hT : 1 ≤ t ^ (-L.q) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht (L.t_le_one N hq3) (by linarith)
    set T := t ^ (-L.q) with hTd
    set R := Zs L.q / Zs L.p with hR
    have e1 : t ^ (-L.p) = T * R := by
      have h2 : T * Zs L.q = t ^ (-L.p) * Zs L.p := by
        rw [← hs, hTd, ← mul_assoc, ← Real.rpow_add ht]; congr 2; ring
      rw [hR, ← mul_div_assoc, h2, mul_div_cancel_right₀ _ (by linarith)]
    have h2 : R ≤ 1 + (L.p - L.q) * Sl L.q := by
      rw [hR, div_le_iff₀ (by linarith)]
      have : 0 ≤ (L.p - L.q) * Sl L.q := mul_nonneg hd.le hSl
      nlinarith
    rw [e, N.hA, N.hB, e1, ← sub_div, div_le_iff₀ hd]
    have h3 : L.q * R - L.p ≤ -((L.p - L.q) * (1 - L.q * Sl L.q)) := by nlinarith
    have h4 : 0 ≤ (L.p - L.q) * (1 - L.q * Sl L.q) := mul_nonneg hd.le (by linarith)
    calc L.q * (T * R) - L.p * T = T * (L.q * R - L.p) := by ring
      _ ≤ T * -((L.p - L.q) * (1 - L.q * Sl L.q)) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
      _ ≤ 1 * -((L.p - L.q) * (1 - L.q * Sl L.q)) :=
          mul_le_mul_of_nonpos_right hT (by linarith)
      _ = _ := by ring

/-- The negative part of the density. -/
lemma neg_rho_le {u : ℝ} (hu : 0 < u) : -L.rho u ≤
    t ^ (-L.q) / Real.Gamma L.q * (L.q + 1) ^ 2 * (u ^ (L.q - 1) * (1 + 1 / u)) := by
  have hd := L.d_pos
  have hq := L.q0
  have hp := L.p0
  have ht := N.t0
  have gq := Real.Gamma_pos_of_pos hq
  have gp := Real.Gamma_pos_of_pos hp
  set T := t ^ (-L.q) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos ht _
  have hu1 : 0 < u ^ (L.q - 1) := Real.rpow_pos_of_pos hu _
  set d := L.p - L.q with hdd
  set y := L.A / Real.Gamma L.p * u ^ d / (L.B / Real.Gamma L.q) with hy
  have hB := L.cB
  have hA := L.cA
  have hud := Real.rpow_pos_of_pos hu d
  have hy0 : 0 < y := by positivity
  have e1 : -L.rho u = L.B / Real.Gamma L.q * u ^ (L.q - 1) * (1 - y) := by
    have h1 : u ^ (L.p - 1) = u ^ (L.q - 1) * u ^ d := by
      rw [← Real.rpow_add hu]; congr 1; rw [hdd]; ring
    have h2 : L.B / Real.Gamma L.q * y = L.A / Real.Gamma L.p * u ^ d := by
      rw [hy, mul_div_cancel₀ _ hB.ne']
    unfold rho
    rw [h1]
    linear_combination (u ^ (L.q - 1)) * h2
  have main : L.B * (1 - y) ≤ T * ((L.q + 1) ^ 2 * (1 + 1 / u)) := by
    have hu' : 0 < 1 / u := by positivity
    rcases le_or_gt d 1 with h1 | h1
    · -- close exponents
      have hG := Gamma_add_le hq hd h1
      rw [show L.q + 1 + d = L.p + 1 by rw [hdd]; ring, Real.Gamma_add_one hp.ne',
        Real.Gamma_add_one hq.ne'] at hG
      have htd : t ^ d ≤ 1 := Real.rpow_le_one ht.le (L.t_le_one N hq3) hd.le
      have hq1 : 0 < (L.q + 1) ^ d := Real.rpow_pos_of_pos (by linarith) _
      have e2 : L.A = L.q * T * (t ^ d)⁻¹ / d := by
        rw [N.hA, hT, ← Real.rpow_neg ht.le, mul_assoc, ← Real.rpow_add ht]
        congr 3; rw [hdd]; ring
      have htd0 := Real.rpow_pos_of_pos ht d
      have e3 : y = u ^ d * (L.q * Real.Gamma L.q) / (t ^ d * (L.p * Real.Gamma L.p)) := by
        rw [hy, e2, N.hB, ← hT, ← hdd]; field_simp
      have h2 : (u / (L.q + 1)) ^ d ≤ y := by
        rw [e3, Real.div_rpow hu.le (by linarith), div_le_div_iff₀ hq1 (by positivity)]
        have h3 : t ^ d * (L.p * Real.Gamma L.p) ≤ L.q * Real.Gamma L.q * (L.q + 1) ^ d :=
          (mul_le_of_le_one_left (by positivity) htd).trans hG
        have := mul_le_mul_of_nonneg_left h3 hud.le
        linarith
      have h4 : 1 - d * ((L.q + 1) / u) ≤ (u / (L.q + 1)) ^ d := by
        rw [Real.rpow_def_of_pos (by positivity)]
        have h5 := Real.add_one_le_exp (Real.log (u / (L.q + 1)) * d)
        have h6 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < u / (L.q + 1))
        rw [inv_div] at h6
        nlinarith
      have h7 : L.B * (1 - y) ≤ L.B * (d * ((L.q + 1) / u)) :=
        mul_le_mul_of_nonneg_left (by linarith) L.hB.le
      refine h7.trans ?_
      have e4 : L.B * (d * ((L.q + 1) / u)) = T * (L.p * (L.q + 1) * (1 / u)) := by
        rw [N.hB, ← hT, ← hdd]; field_simp
      rw [e4]
      refine mul_le_mul_of_nonneg_left ?_ hT0.le
      have h8 : L.p ≤ L.q + 1 := by linarith
      have h9 : L.p * (L.q + 1) * (1 / u) ≤ (L.q + 1) * (L.q + 1) * (1 / u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 (by linarith)) hu'.le
      nlinarith
    · have h2 : L.B * (1 - y) ≤ L.B := by nlinarith [L.hB]
      refine h2.trans ?_
      have h3 : L.B ≤ T * (L.q + 1) := by
        rw [N.hB, ← hT, ← hdd, div_le_iff₀ hd]
        have : L.p ≤ (L.q + 1) * d := by nlinarith
        nlinarith
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ hT0.le)
      have : 0 ≤ (L.q + 1) ^ 2 * (1 / u) := by positivity
      nlinarith
  rw [e1]
  have h1 := mul_le_mul_of_nonneg_right main (by positivity : 0 ≤ u ^ (L.q - 1) / Real.Gamma L.q)
  calc L.B / Real.Gamma L.q * u ^ (L.q - 1) * (1 - y)
      = L.B * (1 - y) * (u ^ (L.q - 1) / Real.Gamma L.q) := by ring
    _ ≤ T * ((L.q + 1) ^ 2 * (1 + 1 / u)) * (u ^ (L.q - 1) / Real.Gamma L.q) := h1
    _ = _ := by ring

/-- `W` is small on bounded intervals. -/
lemma W_small (hS : Sl L.q ≤ 1 / 3) {X : ℝ} (hX : 1 ≤ X) {σ : ℝ} (hσ : 0 < σ) (hσX : σ ≤ X) :
    |L.weight.W σ| ≤ 36 * X * Real.exp (6 * X) * ((L.q + 1) ^ 2 * (1 / 2 : ℝ) ^ L.q) := by
  have hq := L.q0
  have ht := N.t0
  have gq := Real.Gamma_pos_of_pos hq
  have hX0 : 0 < X := by linarith
  have hWpos : 0 < L.weight.W σ := L.weight.pos σ hσ
  rw [abs_of_pos hWpos, L.weight.W_split hσ.le, L.weight_W, zero_sub,
    ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hσ.le]
  set T := t ^ (-L.q) with hT
  set c := T / Real.Gamma L.q * (L.q + 1) ^ 2 * (36 * X ^ L.q) with hc
  have hT0 : 0 < T := Real.rpow_pos_of_pos ht _
  have hXq : 0 < X ^ L.q := Real.rpow_pos_of_pos hX0 _
  have hc0 : 0 < c := by positivity
  have hle : ∀ u ∈ Ioc 0 σ, -(L.weight.rho u * Mt u) ≤ c := by
    intro u hu
    have hu0 := hu.1
    have h1 := mul_le_mul_of_nonneg_right (L.neg_rho_le N hq3 hu0) (Mt_pos hu0).le
    have h2 := uMt_le hu0
    have h3 : u ^ (L.q - 2) ≤ X ^ L.q :=
      (Real.rpow_le_rpow hu0.le (hu.2.trans hσX) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
    have h4 : u ^ (L.q - 3) ≤ X ^ L.q :=
      (Real.rpow_le_rpow hu0.le (hu.2.trans hσX) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
    have e1 : u ^ (L.q - 1) = u ^ (L.q - 2) * u := by
      rw [← Real.rpow_add_one hu0.ne']; congr 1; ring
    have e2 : u ^ (L.q - 2) = u ^ (L.q - 3) * u := by
      rw [← Real.rpow_add_one hu0.ne']; congr 1; ring
    have p2 := Real.rpow_pos_of_pos hu0 (L.q - 2)
    have p3 := Real.rpow_pos_of_pos hu0 (L.q - 3)
    have h5 : u ^ (L.q - 1) * (1 + 1 / u) * Mt u ≤ 36 * X ^ L.q := by
      have e3 : u ^ (L.q - 1) * (1 + 1 / u) * Mt u =
          (u ^ (L.q - 2) + u ^ (L.q - 3)) * (u * Mt u) := by
        rw [e1, e2]; field_simp
      rw [e3]
      calc (u ^ (L.q - 2) + u ^ (L.q - 3)) * (u * Mt u)
          ≤ (X ^ L.q + X ^ L.q) * 18 := mul_le_mul (add_le_add h3 h4) h2
            (mul_pos hu0 (Mt_pos hu0)).le (by positivity)
        _ = _ := by ring
    calc -(L.weight.rho u * Mt u) = -L.rho u * Mt u := by
          change -(L.rho u * Mt u) = _; ring
      _ ≤ _ := h1
      _ = T / Real.Gamma L.q * (L.q + 1) ^ 2 * (u ^ (L.q - 1) * (1 + 1 / u) * Mt u) := by ring
      _ ≤ c := mul_le_mul_of_nonneg_left h5 (by positivity)
  have h1 : ∫ u in Ioc 0 σ, -(L.weight.rho u * Mt u) ≤ ∫ _ in Ioc 0 σ, c :=
    setIntegral_mono_on (L.weight.int_M.mono_set Ioc_subset_Ioi_self).neg
      (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hle
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hσ.le, sub_zero] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_right hσX hc0.le).trans ?_)
  -- the growth of the Gamma function
  have h2 := Gamma_ge (q := L.q) (Y := 3 * X) (by linarith) (by positivity)
  have h3 : T ≤ (3 / 2 : ℝ) ^ L.q := by
    rw [hT, Real.rpow_neg ht.le, ← Real.inv_rpow ht.le]
    refine Real.rpow_le_rpow (by positivity) ?_ hq.le
    rw [inv_le_comm₀ ht (by norm_num)]
    have := L.t_ge N hq3 hS
    norm_num; linarith
  have h4 : T * X ^ L.q / Real.Gamma L.q ≤ Real.exp (6 * X) * (1 / 2 : ℝ) ^ L.q := by
    rw [div_le_iff₀ gq]
    have e4 : (3 / 2 : ℝ) ^ L.q * X ^ L.q = (1 / 2 : ℝ) ^ L.q * (3 * X) ^ L.q := by
      rw [← Real.mul_rpow (by norm_num) hX0.le, ← Real.mul_rpow (by norm_num) (by positivity)]
      congr 1; ring
    have e5 : Real.exp (6 * X) * Real.exp (-(2 * (3 * X))) = 1 := by
      rw [← Real.exp_add, show 6 * X + -(2 * (3 * X)) = 0 by ring, Real.exp_zero]
    calc T * X ^ L.q ≤ (3 / 2 : ℝ) ^ L.q * X ^ L.q := mul_le_mul_of_nonneg_right h3 hXq.le
      _ = Real.exp (6 * X) * (1 / 2 : ℝ) ^ L.q * ((3 * X) ^ L.q * Real.exp (-(2 * (3 * X)))) := by
          rw [e4]; linear_combination (-(1 / 2 : ℝ) ^ L.q * (3 * X) ^ L.q) * e5
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc X * c = 36 * X * (L.q + 1) ^ 2 * (T * X ^ L.q / Real.Gamma L.q) := by rw [hc]; ring
    _ ≤ 36 * X * (L.q + 1) ^ 2 * (Real.exp (6 * X) * (1 / 2 : ℝ) ^ L.q) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

end PowPair

/-! ### Limits as the exponent grows -/

lemma tendsto_sq_half : Tendsto (fun q : ℝ => (q + 1) ^ 2 * (1 / 2 : ℝ) ^ q) atTop (𝓝 0) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨E, hE, h⟩ := exp_le_decay hl 3
  have h1 : Tendsto (fun q : ℝ => E / (1 + q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards with q
    positivity
  · filter_upwards [eventually_ge_atTop 0] with q hq
    have h2 := h q hq
    have h3 : (1 / 2 : ℝ) ^ q = Real.exp (-Real.log 2 * q) := by
      rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]
    rw [h3]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    field_simp; ring

lemma tendsto_q_Sl : Tendsto (fun q : ℝ => q * Sl q) atTop (𝓝 0) := by
  have h1 := tendsto_sq_half.const_mul (8 * Zs 2)
  rw [mul_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 3] with q hq
    exact mul_nonneg (by linarith) (Sl_bound hq).2.1
  · filter_upwards [eventually_ge_atTop 3] with q hq
    have h2 := (Sl_bound hq).2.2
    have h3 : (2 : ℝ) ^ (3 - q) = 8 * (1 / 2 : ℝ) ^ q := by
      rw [Real.rpow_sub (by norm_num), one_div, Real.inv_rpow (by norm_num),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num; ring
    rw [h3] at h2
    have h4 : 0 ≤ 8 * (1 / 2 : ℝ) ^ q * Zs 2 :=
      mul_nonneg (by positivity) (zero_le_one.trans (one_le_Zs (by norm_num)))
    have h5 : q ≤ (q + 1) ^ 2 := by nlinarith
    calc q * Sl q ≤ (q + 1) ^ 2 * (8 * (1 / 2 : ℝ) ^ q * Zs 2) :=
          mul_le_mul h5 h2 (Sl_bound hq).2.1 (by positivity)
      _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- The minorants converge uniformly to the limit of the normalised profiles. -/
theorem minorant_tendsto {P Q : ℝ → RadialPair} {C : ℝ} (F : IsFam P Q C) {p q : CardinalData}
    (hI : Interp uL uL' p q) (hp : p.c₀ = dD 0 ∧ p.d₀ = dD 1 ∧ p.C = dD 2)
    (hq : q.c₀ = dD 3 ∧ q.d₀ = dD 4 ∧ q.C = dD 5) {ε : ℝ} (hε : 0 < ε) :
    ∃ q0 : ℝ, ∀ (L : PowPair) (t : ℝ), L.Norm t → q0 ≤ L.q → ∀ s, 0 ≤ s →
      |L.weight.H Q s - (mkPair 0 p q).f s| ≤ ε := by
  have hk := kappa_pos
  have hC := F.pos
  obtain ⟨w, w0, wl, hw⟩ := limit_close F hI hp hq
  obtain ⟨D, hD, hφ⟩ := phi_bound_unif
  set f := (mkPair 0 p q).f with hf
  set Cf := (mkPair 0 p q).C with hCf
  have hCf0 : 0 ≤ Cf := (mkPair 0 p q).C_nonneg
  have hfb : ∀ s, 0 ≤ s → |f s| ≤ Cf := fun s hs => by
    refine ((mkPair 0 p q).bound_f s hs).trans (div_le_self hCf0 ?_)
    exact one_le_pow₀ (by linarith)
  set δ := min (1 / 8) (ε / (3 + 4 * Cf)) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ2 : (3 + 4 * Cf) * δ ≤ ε := by
    have := min_le_right (1 / 8) (ε / (3 + 4 * Cf))
    rw [← hδ, le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp (wl.eventually (gt_mem_nhds hδ0))
  set X := max X0 (kappa + 1) with hX
  have hXk : kappa < X := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hX1 : 1 ≤ X := le_trans (by linarith) (le_max_right _ _)
  have hXw : ∀ σ, X ≤ σ → w σ ≤ δ := fun σ hσ => (hX0 σ ((le_max_left _ _).trans hσ)).le
  set K := 36 * X * Real.exp (6 * X) with hK
  have hKt := tendsto_sq_half.const_mul ((kappa * D + X * C) * K)
  rw [mul_zero] at hKt
  obtain ⟨q1, hq1⟩ := eventually_atTop.mp ((hKt.eventually (gt_mem_nhds hδ0)).and
    (tendsto_q_Sl.eventually (gt_mem_nhds hδ0)))
  refine ⟨max q1 3, fun L t N hLq s hs => ?_⟩
  have hq3 : 3 ≤ L.q := (le_max_right _ _).trans hLq
  obtain ⟨g1, g2⟩ := hq1 L.q ((le_max_left _ _).trans hLq)
  have hSl := (Sl_bound hq3).2.1
  have hS : Sl L.q ≤ 1 / 3 := by nlinarith
  set W := L.weight with hWd
  set η := K * ((L.q + 1) ^ 2 * (1 / 2 : ℝ) ^ L.q) with hη
  have hη0 : 0 ≤ η := by positivity
  have hWs : ∀ σ, 0 < σ → σ ≤ X → |W.W σ| ≤ η := fun σ h0 h1 => L.W_small N hq3 hS hX1 h0 h1
  have g1' : (kappa * D + X * C) * η ≤ δ := by rw [hη]; linarith
  have hX0' : (0 : ℝ) < X := by linarith
  have hsX : Ioi X ⊆ Ioi 0 := Ioi_subset_Ioi hX0'.le
  -- the weight at infinity
  have hcm : ContinuousOn cDir (Ioi 0) := by
    have hM : ContinuousOn Mt (Ioi 0) := fun u hu =>
      (hasDerivAt_Mt hu).continuousAt.continuousWithinAt
    unfold cDir
    exact ContinuousOn.div (by fun_prop) (hM.pow 2) fun u hu => (pow_pos (Mt_pos hu) 2).ne'
  have hcb : ∀ σ, X < σ → 0 ≤ cDir σ ∧ cDir σ ≤ 24 := fun σ hσ => by
    have h1 := cDir_le (hXk.le.trans hσ.le)
    have h2 := cDir_nonneg (hX0'.trans hσ)
    have h3 : 1 ≤ σ ^ 2 := one_le_pow₀ (hX1.trans hσ.le)
    exact ⟨h2, by nlinarith⟩
  have hJi : IntegrableOn (fun σ => W.W σ * cDir σ) (Ioi X) := by
    refine Integrable.mono' ((W.int_W.mono_set hsX).norm.mul_const 24) ?_ ?_
    · exact ((W.W_cont.mul hcm).mono hsX).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ => ?_)
      obtain ⟨c0, c1⟩ := hcb σ hσ
      rw [norm_mul, Real.norm_of_nonneg c0]
      exact mul_le_mul_of_nonneg_left c1 (norm_nonneg _)
  set J := ∫ σ in Ioi X, W.W σ * cDir σ with hJ
  have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun σ hσ =>
    mul_nonneg (W.pos σ (hsX hσ)).le (hcb σ hσ).1
  have star : ∀ s, 0 ≤ s → |W.H Q s - f s * J| ≤ δ + δ * J := by
    intro s hs
    have q0 := W.fam_f_int F hs
    have i1 := q0.mono_set (Ioc_subset_Ioi_self : Ioc 0 X ⊆ Ioi (0 : ℝ))
    have i2 := q0.mono_set hsX
    have hsplit : W.Rf Q s = (∫ σ in Ioc 0 X, W.W σ * (Q σ).f s) +
        ∫ σ in Ioi X, W.W σ * (Q σ).f s := by
      unfold Weight.Rf
      rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2,
        Ioc_union_Ioi_eq_Ioi hX0'.le]
    have b1 : |W.Vl s| ≤ kappa * D * η := by
      rw [← (W.phi_parts hs).2]
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 kappa)
        (f := fun σ => W.W σ * phi σ s) (C := η * D) measure_Ioc_lt_top fun σ hσ => by
          rw [norm_mul]
          exact mul_le_mul (hWs σ hσ.1 (hσ.2.trans hXk.le)) (hφ σ hσ.1 hσ.2 s hs) (norm_nonneg _) hη0
      rw [Real.volume_real_Ioc_of_le hk.le, sub_zero] at this
      refine this.trans (le_of_eq (by ring))
    have b2 : |∫ σ in Ioc 0 X, W.W σ * (Q σ).f s| ≤ X * C * η := by
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 X)
        (f := fun σ => W.W σ * (Q σ).f s) (C := η * C) measure_Ioc_lt_top fun σ hσ => by
          rw [norm_mul]
          exact mul_le_mul (hWs σ hσ.1 hσ.2) ((F.f_le σ hσ.1 s hs).trans
            (mul_le_of_le_one_right hC.le (exp_ah_le_one hs))) (norm_nonneg _) hη0
      rw [Real.volume_real_Ioc_of_le hX0'.le, sub_zero] at this
      refine this.trans (le_of_eq (by ring))
    have b3 : |(∫ σ in Ioi X, W.W σ * (Q σ).f s) - f s * J| ≤ δ * J := by
      rw [hJ, ← integral_const_mul, ← integral_sub i2 (hJi.const_mul _), ← integral_const_mul]
      refine (norm_integral_le_integral_norm
        (fun σ => W.W σ * (Q σ).f s - f s * (W.W σ * cDir σ))).trans ?_
      refine setIntegral_mono_on (i2.sub (hJi.const_mul _)).norm (hJi.const_mul _)
        measurableSet_Ioi fun σ hσ => ?_
      have hσk : kappa < σ := hXk.trans hσ
      have h1 := (hw σ hσk s hs).1
      have hW0 := (W.pos σ (hsX hσ)).le
      have h2 := hXw σ (le_of_lt hσ)
      have h3 := (hcb σ hσ).1
      rw [F.large σ hσk, show W.W σ * (P σ).f s - f s * (W.W σ * cDir σ) =
        W.W σ * ((P σ).f s - cDir σ * f s) by ring, norm_mul,
        show ‖W.W σ‖ = W.W σ from Real.norm_of_nonneg hW0]
      calc W.W σ * ‖(P σ).f s - cDir σ * f s‖ ≤ W.W σ * (cDir σ * w σ) :=
            mul_le_mul_of_nonneg_left h1 hW0
        _ ≤ W.W σ * (cDir σ * δ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 h3) hW0
        _ = _ := by ring
    have e : W.H Q s - f s * J = W.Vl s + (∫ σ in Ioc 0 X, W.W σ * (Q σ).f s) +
        ((∫ σ in Ioi X, W.W σ * (Q σ).f s) - f s * J) := by
      unfold Weight.H; rw [hsplit]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) b3)
    have : kappa * D * η + X * C * η = (kappa * D + X * C) * η := by ring
    linarith
  -- the total mass
  have h1 := star 1 zero_le_one
  have e1 : W.H Q 1 = L.v 1 := by
    have := W.H_node F (⟨1, by decide⟩ : Node)
    simp only [Nat.cast_one] at this
    rw [this]; exact L.weight_pot one_pos
  obtain ⟨v1, v2⟩ := L.v_one N hq3 (by linarith)
  have e2 : f 1 = -1 := limit_one hI
  rw [e1, e2] at h1
  have h2 := abs_le.mp h1
  have hJ2 : J ≤ 2 := by
    have h7 := mul_le_mul_of_nonneg_right hδ1 hJ0
    linarith only [h2.2, h7, v1, hδ1]
  have hJ3 := mul_le_mul_of_nonneg_left hJ2 hδ0.le
  have hJ1 : |J - 1| ≤ 4 * δ := by
    rw [abs_le]; constructor <;> linarith only [h2.1, h2.2, hJ3, v1, v2, g2]
  have h3 := star s hs
  have h4 := hfb s hs
  have h5 : |f s * J - f s| ≤ Cf * (4 * δ) := by
    rw [show f s * J - f s = f s * (J - 1) by ring, abs_mul]
    exact mul_le_mul h4 hJ1 (abs_nonneg _) hCf0
  have h6 : W.H Q s - f s = (W.H Q s - f s * J) + (f s * J - f s) := by ring
  rw [h6]
  refine (abs_add_le _ _).trans ?_
  linarith only [h3, h5, hJ3, hδ2]

end LJ
