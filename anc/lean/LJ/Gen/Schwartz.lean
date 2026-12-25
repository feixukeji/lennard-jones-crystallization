import LJ.Gen.Limit
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.TemperateGrowth

/-!
# The limiting profile is a Schwartz function, and the contact bound

A smooth profile all of whose derivatives decay exponentially on `[0, ∞)` gives a radial Schwartz
function `x ↦ f(|x|²)`.  The second part proves that a finite set of points with mutual distances
at least one has fewer than `3N` pairs at distance one.
-/

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform SchwartzMap ContDiff Nat

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq hexNat h Node CardinalData)
open LJCheck (dD Interp HJ)

theorem exists_schwartz {f : ℝ → ℝ} {D : ℕ → ℝ → ℝ} (hD0 : D 0 = f)
    (hD : ∀ k s, HasDerivAt (D k) (D (k + 1) s) s) {c : ℝ} (hc : 0 < c)
    (hb : ∀ k, ∃ B, ∀ s, 0 ≤ s → |D k s| ≤ B * Real.exp (-c * s)) :
    ∃ H : 𝓢(Plane, ℝ), ∀ x, H x = f (‖x‖ ^ 2) := by
  have hit : ∀ k, iteratedDeriv k f = D k := by
    intro k
    induction k with
    | zero => rw [iteratedDeriv_zero, hD0]
    | succ k ih => rw [iteratedDeriv_succ, ih]; funext s; exact (hD k s).deriv
  have hf : ContDiff ℝ ∞ f := contDiff_of_differentiable_iteratedDeriv fun m _ => by
    rw [hit]; exact fun s => (hD m s).differentiableAt
  have hg := Function.hasTemperateGrowth_norm_sq (H := Plane)
  have hsm : ContDiff ℝ ∞ (f ∘ fun x : Plane => ‖x‖ ^ 2) := hf.comp hg.1
  choose B hB using hb
  refine ⟨⟨f ∘ fun x : Plane => ‖x‖ ^ 2, hsm, fun k n => ?_⟩, fun x => rfl⟩
  obtain ⟨m, C, hC, hm⟩ := hg.norm_iteratedFDeriv_le_uniform n
  obtain ⟨E, hE, hexp⟩ := exp_le_decay hc (k + m * n)
  set B1 := ∑ i ∈ Finset.range (n + 1), |B i| with hB1
  have hB10 : 0 ≤ B1 := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨n ! * B1 * (C + 1) ^ n * (2 ^ (k + m * n) * E), fun x => ?_⟩
  set r := ‖x‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg x
  have h1 : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f (‖x‖ ^ 2)‖ ≤ B1 * Real.exp (-c * r ^ 2) := by
    intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hit, Real.norm_eq_abs]
    refine (hB i _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    refine (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i|)
      (fun i _ => abs_nonneg _) (Finset.mem_range.mpr (by omega)))
  have h2 : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (fun x : Plane => ‖x‖ ^ 2) x‖ ≤
      ((C + 1) * (1 + r) ^ m) ^ i := by
    intro i hi hin
    have h3 : 1 ≤ (1 + r) ^ m := one_le_pow₀ (by linarith)
    have h4 : 1 ≤ (C + 1) * (1 + r) ^ m := by nlinarith
    calc _ ≤ C * (1 + r) ^ m := hm i hin x
      _ ≤ (C + 1) * (1 + r) ^ m := by nlinarith
      _ ≤ _ := le_self_pow₀ h4 (by omega)
  have h3 := norm_iteratedFDeriv_comp_le hf hg.1 (n := n) (by exact_mod_cast le_top) x h1 h2
  have h4 : (1 + r) ^ (k + m * n) * Real.exp (-c * r ^ 2) ≤ 2 ^ (k + m * n) * E := by
    have h5 := hexp (r ^ 2) (sq_nonneg _)
    rw [le_div_iff₀ (by positivity)] at h5
    have h6 : (1 + r) ^ (k + m * n) ≤ 2 ^ (k + m * n) * (1 + r ^ 2) ^ (k + m * n) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by nlinarith [sq_nonneg (r - 1)]) _
    calc _ ≤ 2 ^ (k + m * n) * (1 + r ^ 2) ^ (k + m * n) * Real.exp (-c * r ^ 2) :=
          mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
      _ = 2 ^ (k + m * n) * (Real.exp (-c * r ^ 2) * (1 + r ^ 2) ^ (k + m * n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  have h5 : r ^ k ≤ (1 + r) ^ k := pow_le_pow_left₀ hr0 (by linarith) k
  calc r ^ k * ‖iteratedFDeriv ℝ n (f ∘ fun x : Plane => ‖x‖ ^ 2) x‖
      ≤ (1 + r) ^ k * (n ! * (B1 * Real.exp (-c * r ^ 2)) * ((C + 1) * (1 + r) ^ m) ^ n) :=
        mul_le_mul h5 h3 (norm_nonneg _) (by positivity)
    _ = n ! * B1 * (C + 1) ^ n * ((1 + r) ^ (k + m * n) * Real.exp (-c * r ^ 2)) := by
        rw [mul_pow, pow_add, pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The operator `u ↦ u' - a u` on jets. -/
noncomputable def dampT (a : ℝ) (u : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ := fun k s => u (k + 1) s - a * u k s

/-- The limiting profile gives a Schwartz function. -/
theorem limit_schwartz (p q : CardinalData) :
    ∃ H : 𝓢(Plane, ℝ), ∀ x, H x = (mkPair 0 p q).f (‖x‖ ^ 2) := by
  have ha := ah_pos
  set a := π * h with had
  set u : ℕ → ℝ → ℝ := fun k s => (k ! : ℝ) * HJ p q k s with hu
  have good : ∀ j, (∀ k s, HasDerivAt ((dampT a)^[j] u k) ((dampT a)^[j] u (k + 1) s) s) ∧
      ∀ k, ∃ B, ∀ s, 0 ≤ s → |(dampT a)^[j] u k s| ≤ B := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun k s => ?_, fun k => ?_⟩
      · refine ((LJCheck.isJetA_HJ p q k s).const_mul (k ! : ℝ)).congr_deriv ?_
        change _ = ((k + 1) ! : ℝ) * HJ p q (k + 1) s
        rw [Nat.factorial_succ]; push_cast; ring
      · obtain ⟨B, h1⟩ : ∃ B, ∀ s, 0 ≤ s → |HJ p q k s| * 1 ^ k ≤ B := ⟨_, fun s hs =>
          LJCheck.HJ_abs_le (p₁ := p) (p₂ := q) le_rfl le_rfl k le_rfl hs zero_le_one⟩
        refine ⟨(k ! : ℝ) * B, fun s hs => ?_⟩
        change |(k ! : ℝ) * HJ p q k s| ≤ _
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k !)]
        have h2 := h1 s hs
        rw [one_pow, mul_one] at h2
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    | succ j ih =>
      obtain ⟨i1, i2⟩ := ih
      rw [Function.iterate_succ']
      refine ⟨fun k s => (i1 (k + 1) s).sub ((i1 k s).const_mul a), fun k => ?_⟩
      obtain ⟨B1, h1⟩ := i2 (k + 1)
      obtain ⟨B2, h2⟩ := i2 k
      refine ⟨B1 + a * B2, fun s hs => (abs_sub _ _).trans (add_le_add (h1 s hs) ?_)⟩
      rw [abs_mul, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left (h2 s hs) ha.le
  refine exists_schwartz (D := fun j s => Real.exp (-a * s) * (dampT a)^[j] u 0 s) (c := a) ?_ ?_
    ha ?_
  · funext s
    rw [mkPair_f, had]
    simp [hu]
  · intro j s
    have h1 : HasDerivAt (fun s => Real.exp (-a * s)) (Real.exp (-a * s) * -a) s := by
      simpa using ((hasDerivAt_id s).const_mul (-a)).exp
    refine (h1.mul ((good j).1 0 s)).congr_deriv ?_
    rw [Function.iterate_succ']
    change _ = Real.exp (-a * s) * ((dampT a)^[j] u (0 + 1) s - a * (dampT a)^[j] u 0 s)
    ring
  · intro j
    obtain ⟨B, hB⟩ := (good j).2 0
    refine ⟨B, fun s hs => ?_⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hB s hs) (Real.exp_pos _).le

/-! ### Strict positivity of the quadratic form -/

namespace RadialPair

variable (P : RadialPair)

/-- The structure factor does not vanish on an open set. -/
lemma sfac_ne_zero {N : ℕ} (hN : 0 < N) (u : Fin N → Plane) {ξ0 : Plane}
    (h0 : ∀ᶠ ξ in 𝓝 ξ0, sfac u ξ = 0) : False := by
  set S : ℝ → ℂ := fun t =>
    ∑ j, Complex.exp (2 * π * Complex.I * ((t * inner ℝ (u j) ξ0 : ℝ) : ℂ)) with hS
  have e : ∀ t, S t = sfac u (t • ξ0) := fun t => by
    rw [hS]; unfold sfac; simp only [inner_smul_right]
  have han : AnalyticOnNhd ℝ S univ := by
    intro t _
    refine Finset.analyticAt_fun_sum _ fun j _ => ?_
    have h1 : AnalyticAt ℝ (fun t : ℝ => 2 * π * Complex.I * ((t * inner ℝ (u j) ξ0 : ℝ) : ℂ)) t :=
      analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp
        (analyticAt_id.mul analyticAt_const))
    exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp h1
  have hev : S =ᶠ[𝓝 1] 0 := by
    have hc : ContinuousAt (fun t : ℝ => t • ξ0) 1 := by fun_prop
    have h1 : Tendsto (fun t : ℝ => t • ξ0) (𝓝 1) (𝓝 ξ0) := by simpa using hc.tendsto
    filter_upwards [h1.eventually h0] with t ht
    rw [e]; exact ht
  have h2 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ 1) hev (mem_univ 0)
  have h3 : S 0 = N := by simp [hS]
  rw [h3] at h2
  have h4 : (N : ℂ) = 0 := h2
  exact hN.ne' (by exact_mod_cast h4)

/-- Strict positivity when `g ≥ 0` and `f(0) ≠ 0`. -/
lemma sum_pairs_pos' (hg : ∀ y, 0 ≤ y → 0 ≤ P.g y) (hf : P.f 0 ≠ 0)
    {N : ℕ} (hN : 0 < N) (u : Fin N → Plane) :
    0 < ∑ i, ∑ j, P.f (b * ‖u j - u i‖ ^ 2) := by
  rw [P.sum_pairs_eq_integral u]
  have hnn : ∀ ξ : Plane, 0 ≤ P.g (b * ‖ξ‖ ^ 2) * Complex.normSq (sfac u ξ) := fun ξ =>
    mul_nonneg (hg _ (mul_nonneg b_pos.le (sq_nonneg _))) (Complex.normSq_nonneg _)
  refine lt_of_le_of_ne (integral_nonneg hnn) fun h0 => ?_
  have hgc : Continuous fun ξ : Plane => P.g (b * ‖ξ‖ ^ 2) := by
    have hc := Complex.continuous_re.comp P.continuous_fourier_fx
    rw [P.fourier_fx] at hc
    exact hc
  have hcont : Continuous fun ξ : Plane => P.g (b * ‖ξ‖ ^ 2) * Complex.normSq (sfac u ξ) :=
    hgc.mul (Complex.continuous_normSq.comp (continuous_sfac u))
  have h1 := (integral_eq_zero_iff_of_nonneg hnn (P.integrable_g_normSq u)).mp h0.symm
  have h2 := (hcont.ae_eq_iff_eq volume continuous_zero).mp h1
  by_cases hz : ∀ ξ : Plane, P.g (b * ‖ξ‖ ^ 2) = 0
  · refine hf ?_
    have h3 := P.inversion 0
    simp only [hz, Complex.ofReal_zero, mul_zero, integral_zero] at h3
    unfold fx at h3
    simpa using h3
  · obtain ⟨ξ0, h3⟩ := not_forall.mp hz
    refine sfac_ne_zero hN u (ξ0 := ξ0) ?_
    filter_upwards [hgc.continuousAt.eventually_ne h3] with ξ hξ
    have h4 := congrFun h2 ξ
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left hξ)

end RadialPair

/-- Fewer than `3N` contacts. -/
theorem contacts_lt (P : RadialPair) (hg : ∀ y, 0 ≤ y → 0 ≤ P.g y) (h0 : P.f 0 = 6)
    (h1 : P.f 1 = -1) (hf : ∀ s, 1 ≤ s → P.f s ≤ 0) {N : ℕ} (hN : 0 < N) (x : Fin N → Plane)
    (hx : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)) :
    (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2 ∧ dist (x p.1) (x p.2) = 1).card <
      3 * N := by
  classical
  have hb := b_pos
  have hs := P.sum_pairs_pos' hg (by rw [h0]; norm_num) hN (fun i => (Real.sqrt b)⁻¹ • x i)
  have e : ∀ i j, b * ‖(Real.sqrt b)⁻¹ • x j - (Real.sqrt b)⁻¹ • x i‖ ^ 2 =
      dist (x i) (x j) ^ 2 := by
    intro i j
    rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hb.le,
      ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul, dist_comm, dist_eq_norm]
  simp only [e] at hs
  set c : Fin N → Fin N → ℝ := fun i j =>
    if i < j ∧ dist (x i) (x j) = 1 then 1 else 0 with hc
  have hle : ∀ i j, P.f (dist (x i) (x j) ^ 2) ≤ (if i = j then 6 else 0) - c i j - c j i := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [hc, h0]
    · have hd := hx i j hij
      rw [if_neg hij, hc]
      dsimp only
      rw [dist_comm (x j) (x i)]
      by_cases hd1 : dist (x i) (x j) = 1
      · rw [hd1, one_pow, h1]
        rcases lt_or_gt_of_ne hij with h2 | h2
        · rw [if_pos ⟨h2, rfl⟩, if_neg (fun h => lt_asymm h2 h.1)]; norm_num
        · rw [if_neg (fun h => lt_asymm h2 h.1), if_pos ⟨h2, rfl⟩]; norm_num
      · rw [if_neg (fun h => hd1 h.2), if_neg (fun h => hd1 h.2)]
        have := hf _ (one_le_pow₀ (n := 2) hd)
        linarith
  have hsum := lt_of_lt_of_le hs (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j)
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [Finset.sum_comm (f := fun i j => c j i)] at hsum
  have hcard : ((Finset.univ.filter fun p : Fin N × Fin N =>
      p.1 < p.2 ∧ dist (x p.1) (x p.2) = 1).card : ℝ) = ∑ i, ∑ j, c i j := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    push_cast
    rfl
  rw [← hcard] at hsum
  have h6 : ((Finset.univ.filter fun p : Fin N × Fin N =>
      p.1 < p.2 ∧ dist (x p.1) (x p.2) = 1).card : ℝ) < 3 * N := by linarith
  exact_mod_cast h6

end LJ
