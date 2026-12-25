import LJLocal.GibbsCore

/-!
# Gibbs states: the excess in a large square

`star` is the inequality (star) of the paper for the square of side `L`, with an error
`O(L^{3/2})`.  `dual` compares two spacings `ℓ(t)`, `ℓ(t')`: the excess with respect to `t'` is
nonnegative.  This replaces the two density estimates of the paper.  `free_density` is part (a).
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace LJ.Local

open LJ

variable {P : Measure Config} {β μ t : ℝ}

/-- Errors of order `L^{3/2}` do not matter. -/
lemma limit_le {A B K : ℝ} (h : ∀ L : ℝ, 5 ≤ L → A * L ^ 2 ≤ B * L ^ 2 + K * (L * √L)) : A ≤ B := by
  by_contra hcon
  have hη : 0 < A - B := by linarith [not_le.mp hcon]
  set q := 5 + |K| / (A - B) with hq
  have hK := abs_nonneg K
  have hq5 : 5 ≤ q := by
    have : 0 ≤ |K| / (A - B) := by positivity
    linarith
  have hq0 : 0 < q := by linarith
  have h1 := h (q ^ 2) (by nlinarith)
  rw [Real.sqrt_sq hq0.le] at h1
  have h2 : |K| < (A - B) * q := by
    rw [hq, mul_add, mul_div_cancel₀ _ hη.ne']; linarith
  have h3 : K ≤ |K| := le_abs_self K
  have h4 : 0 < q ^ 3 := by positivity
  nlinarith

/-! ### The excess as a function of the configuration -/

/-- The interaction of a point with the frozen sites. -/
noncomputable def wF (t : ℝ) (T : Finset (ℤ × ℤ)) (x : Plane) : ℝ :=
  ∑' p : {p : ℤ × ℤ // p ∉ T}, V ‖x - triPoint (spc t) p.1‖

lemma measurable_wF (ht : 1 ≤ t) (T : Finset (ℤ × ℤ)) : Measurable (wF t T) := by
  have hv : Measurable fun z : Plane => V ‖z‖ := measurable_V.comp measurable_norm
  exact measurable_tsum_real (fun p => hv.comp (measurable_id.sub_const _))
    fun x => (summable_V_frozen ht x).subtype _

/-- `μ_t #S - H(S)`. -/
noncomputable def qT (t : ℝ) (T : Finset (ℤ × ℤ)) : ℝ :=
  (muT t - eT t) * T.card - bdS (spc t) T / 2

lemma pair_sum_energy {N : ℕ} (x : Fin N → Plane) :
    (∑ i, ∑ j, V ‖x i - x j‖) / 2 = energy x := by
  have h1 := sum_offdiag_eq_two_energy x
  have h2 : ∑ i, ∑ j, (if i = j then (0 : ℝ) else V (dist (x i) (x j))) =
      ∑ i, ∑ j, V ‖x i - x j‖ := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [h, sub_self, norm_zero, V_zero]
    · rw [dist_eq_norm]
  linarith

lemma frozenExcess_eq (ht : 1 ≤ t) (T : Finset (ℤ × ℤ)) {N : ℕ} (x : Fin N → Plane) :
    frozenExcess t T x = energy x - muT t * N + ∑ i, wF t T (x i) + qT t T := by
  unfold frozenExcess
  rw [frozenEnergy_sites ht T, Fintype.card_fin]
  unfold frozenEnergy qT
  rw [pair_sum_energy]
  change energy x + ∑ i, wF t T (x i) - _ - _ = _
  ring

lemma frozenExcess_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (T : Finset (ℤ × ℤ))
    (x : κ → Plane) : frozenExcess t T (fun k => x (e k)) = frozenExcess t T x := by
  unfold frozenExcess; rw [frozenEnergy_perm e, Fintype.card_congr e]

lemma measurable_pts_sum {g : Plane → ℝ} (hg : Measurable g) (M : ℝ) :
    Measurable fun S : Config => ∑ i, g (S.pts M i) := by
  have e : ∀ S : Config, ∑ i, g (S.pts M i) =
      (∫⁻ x in Metric.closedBall 0 M, ENNReal.ofReal (g x) ∂S.meas).toReal -
        (∫⁻ x in Metric.closedBall 0 M, ENNReal.ofReal (-g x) ∂S.meas).toReal := by
    intro S
    rw [S.setLIntegral_ball, S.setLIntegral_ball, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top,
      ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top, ← Finset.sum_sub_distrib, S.sum_pts]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
    rcases le_total 0 (g x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  simp only [e]
  have m1 : Measurable fun p : Config × Plane => ENNReal.ofReal (g p.2) :=
    (hg.comp measurable_snd).ennreal_ofReal
  have m2 : Measurable fun p : Config × Plane => ENNReal.ofReal (-g p.2) :=
    (hg.comp measurable_snd).neg.ennreal_ofReal
  exact (Config.measurable_setLIntegral measurable_id (f := fun _ x => ENNReal.ofReal (g x)) m1
      measurableSet_closedBall).ennreal_toReal.sub
    (Config.measurable_setLIntegral measurable_id (f := fun _ x => ENNReal.ofReal (-g x)) m2
      measurableSet_closedBall).ennreal_toReal

/-- The points in the square of side `L`. -/
noncomputable def ptsL (L : ℝ) (S : Config) :
    Fin (((S.inn (square 0 L)).trace (2 * L)).card) → Plane := (S.inn (square 0 L)).pts (2 * L)

lemma ptsL_injective (L : ℝ) (S : Config) : Function.Injective (ptsL L S) :=
  Config.pts_injective _ _

lemma ptsL_mem (L : ℝ) (S : Config) (i) : ptsL L S i ∈ S.1 ∩ square 0 L := by
  have h := ((S.inn (square 0 L)).mem_trace.mp ((S.inn (square 0 L)).pts_mem (2 * L) i)).1
  rwa [S.inn_carrier] at h

lemma norm_le_of_square {L : ℝ} {x : Plane} (hx : x ∈ square 0 L) : ‖x‖ ≤ 2 * L :=
  mem_closedBall_zero_iff.mp (square_subset_ball_zero L hx)

lemma exists_ptsL {L : ℝ} {S : Config} {x : Plane} (hx : x ∈ S.1) (hxL : x ∈ square 0 L) :
    ∃ i, ptsL L S i = x := by
  refine (S.inn (square 0 L)).exists_pts ((S.inn (square 0 L)).mem_trace.mpr ⟨?_, norm_le_of_square hxL⟩)
  rw [S.inn_carrier]; exact ⟨hx, hxL⟩

lemma sum_ptsL (L : ℝ) (S : Config) (f : Plane → ℝ≥0∞) :
    ∑ i, f (ptsL L S i) = ∫⁻ x in square 0 L, f x ∂S.meas := by
  unfold ptsL
  rw [(S.inn (square 0 L)).sum_pts, ← Config.setLIntegral_ball, S.meas_inn (measurableSet_square 0 L),
    Measure.restrict_restrict measurableSet_closedBall,
    inter_eq_right.mpr (square_subset_ball_zero L)]

lemma card_ptsL (L : ℝ) (S : Config) :
    ((((S.inn (square 0 L)).trace (2 * L)).card : ℕ) : ℝ≥0∞) = S.meas (square 0 L) := by
  have h := sum_ptsL L S fun _ => 1
  rw [setLIntegral_one] at h
  rw [← h]; simp

/-- The excess `δ_t` of the points in the square of side `L`, with the lattice frozen outside. -/
noncomputable def dL (t L : ℝ) (S : Config) : ℝ := frozenExcess t (winS (spc t) L) (ptsL L S)

lemma measurable_dL (ht : 1 ≤ t) (L : ℝ) : Measurable (dL t L) := by
  have hi : Measurable fun S : Config => S.inn (square 0 L) :=
    Config.measurable_inn (measurableSet_square 0 L)
  have h1 := (Config.measurable_energyIn (2 * L)).comp hi
  have h2 := (measurable_pts_sum (g := fun _ => 1) measurable_const (2 * L)).comp hi
  have h3 := (measurable_pts_sum (measurable_wF ht (winS (spc t) L)) (2 * L)).comp hi
  have e : dL t L = fun S => ((Config.energyIn · (2 * L)) ∘ fun S : Config => S.inn (square 0 L)) S -
      muT t * ((fun S : Config => ∑ i, (fun _ => (1 : ℝ)) (S.pts (2 * L) i)) ∘
        fun S : Config => S.inn (square 0 L)) S +
      ((fun S : Config => ∑ i, wF t (winS (spc t) L) (S.pts (2 * L) i)) ∘
        fun S : Config => S.inn (square 0 L)) S + qT t (winS (spc t) L) := by
    funext S
    unfold dL
    rw [frozenExcess_eq ht]
    simp only [Function.comp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    rfl
  rw [e]
  exact ((h1.sub (h2.const_mul _)).add h3).add_const _

/-- Frozen sites are far from the square. -/
lemma frozen_far (ht : 1 ≤ t) {L : ℝ} {p : ℤ × ℤ} (hp : p ∉ winS (spc t) L) {x : Plane}
    (hx : x ∈ square 0 L) : 2 * spc t ≤ ‖x - triPoint (spc t) p‖ := by
  have hℓ := spc_pos ht
  rw [mem_winS hℓ] at hp
  push Not at hp
  obtain ⟨i, hi⟩ := hp
  refine le_trans ?_ (abs_coord_le _ i)
  have e : (x - triPoint (spc t) p) i = x i - triPoint (spc t) p i := rfl
  have e0 : (0 : Plane) i = 0 := rfl
  have h1 := hx i
  rw [e0] at h1
  rw [e]
  by_cases h : -(2 * spc t) ≤ triPoint (spc t) p i
  · have h2 := hi h
    rw [abs_sub_comm]
    exact le_trans (by linarith [h1.2]) (le_abs_self _)
  · exact le_trans (by linarith [h1.1, not_le.mp h]) (le_abs_self _)

lemma winS_injective (ht : 1 ≤ t) {L : ℝ} {n : ℕ} {x : Fin n → Plane}
    (hxi : Function.Injective x) (hx : ∀ i, x i ∈ square 0 L) :
    Function.Injective (withFrozen (spc t) (winS (spc t) L) x) := by
  have hℓ := spc_pos ht
  refine Function.Injective.sumElim hxi (fun p q h => ?_) fun i p h => ?_
  · exact Subtype.ext (triPoint_injective hℓ h)
  · have h1 := frozen_far ht p.2 (hx i)
    have h2 : x i = triPoint (spc t) p.1 := h
    rw [h2, sub_self, norm_zero] at h1
    linarith

lemma dL_nonneg (ht : 1 ≤ t) (L : ℝ) (S : Config) : 0 ≤ dL t L S :=
  frozenExcess_nonneg ht (winS_injective ht (ptsL_injective L S) fun i => (ptsL_mem L S i).2)

lemma dL_add (S : Config) {L : ℝ} {n : ℕ} {x : Fin n → Plane} (hxi : Function.Injective x)
    (hx : ∀ i, x i ∈ square 0 L) :
    dL t L ((S.out (square 0 L)).add x) = frozenExcess t (winS (spc t) L) x := by
  obtain ⟨σ, hσ⟩ := Config.exists_equiv hxi (Config.inn_add (S := S) hx)
    fun i => norm_le_of_square (hx i)
  have e : ptsL L ((S.out (square 0 L)).add x) = fun i => x (σ i) := funext hσ
  unfold dL
  rw [e, frozenExcess_equiv σ]

lemma wF_nonpos (ht : 1 ≤ t) (ht2 : t ≤ 2) {L : ℝ} {x : Plane} (hx : x ∈ square 0 L) :
    wF t (winS (spc t) L) x ≤ 0 := by
  refine tsum_nonpos fun p => V_nonpos ?_
  have := frozen_far ht p.2 hx
  linarith [spc_ge ht ht2]

lemma spc_le_one (ht : 1 ≤ t) : spc t ≤ 1 := by
  have := spc_le ht
  linarith [aLJ_bounds.2]

lemma abs_wF_le (ht : 1 ≤ t) (ht2 : t ≤ 2) {L : ℝ} {x : Plane} (hx : x ∈ square 0 L) :
    |wF t (winS (spc t) L) x| ≤ 25 * (latOut (spc t) (winS (spc t) L) x).toReal := by
  refine abs_out_le (spc_pos ht) (spc_le_one ht) _ fun p hp => ?_
  have := frozen_far ht hp hx
  linarith [spc_ge ht ht2]

/-! ### The volume lemma in the square -/

lemma exists_cells {h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L) : ∃ M : Finset (ℤ × ℤ),
    (∀ z ∈ square 0 L, cellIdx h z ∈ M) ∧ (M.card : ℝ) ≤ (L / h + 1) ^ 2 := by
  refine ⟨Finset.Icc 0 ⌊L / h⌋ ×ˢ Finset.Icc 0 ⌊L / h⌋, fun z hz => ?_, ?_⟩
  · have key : ∀ i : Fin 2, 0 ≤ ⌊z i / h⌋ ∧ ⌊z i / h⌋ ≤ ⌊L / h⌋ := by
      intro i
      have h1 := hz i
      have e0 : (0 : Plane) i = 0 := rfl
      rw [e0, zero_add] at h1
      exact ⟨Int.floor_nonneg.mpr (div_nonneg h1.1 hh.le),
        Int.floor_mono (div_le_div_of_nonneg_right h1.2.le hh.le)⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨key 0, key 1⟩
  · have h0 : 0 ≤ ⌊L / h⌋ := Int.floor_nonneg.mpr (by positivity)
    have h1 : ((Finset.Icc 0 ⌊L / h⌋).card : ℝ) ≤ L / h + 1 := by
      rw [Int.card_Icc, sub_zero]
      have h2 : (((⌊L / h⌋ + 1).toNat : ℤ) : ℝ) = ((⌊L / h⌋ + 1 : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      rw [Int.cast_natCast] at h2
      rw [h2]; push_cast
      linarith [Int.floor_le (L / h)]
    rw [Finset.card_product, Nat.cast_mul, ← pow_two]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2

/-- The constant of the volume lemma for the frozen ensemble. -/
lemma frozen_kappa (hβ : 1e12 ≤ β) (ht : 1 ≤ t) (ht2 : t ≤ 2) {L : ℝ} (hL : 5 ≤ L) :
    ∃ κ : ℝ, 0 ≤ κ ∧ β / 1e12 * κ ≤ L ^ 2 ∧ ∀ n : ℕ,
      ∫⁻ x in univ.pi (fun _ : Fin n => square 0 L),
        ENNReal.ofReal (Real.exp (-(β / 2) * frozenExcess t (winS (spc t) L) x)) ≤
          ENNReal.ofReal (κ ^ n) := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  have hℓ := spc_pos ht
  have hℓ1 := spc_le_one ht
  have ha := aLJ_pos
  obtain ⟨M, hM, hMc⟩ := exists_cells (h := spc t / 2) (L := L) (by positivity) (by linarith)
  refine ⟨M.card * (spc t ^ 2 / aLJ ^ 2) * (2 * (49 + ((0 : ℕ) : ℝ)) ^ 6 * (1.545 / (2 * (β / 2)))),
    by positivity, ?_, fun n => frozen_volume_le ht (by norm_num at hβ ⊢; linarith) _ _ M hM 0
      (Or.inr fun z hz p hp => ?_)⟩
  · have h1 : (M.card : ℝ) * spc t ^ 2 ≤ 4.84 * L ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_right hMc (sq_nonneg (spc t))
      have e : (L / (spc t / 2) + 1) ^ 2 * spc t ^ 2 = (2 * L + spc t) ^ 2 := by field_simp
      rw [e] at h2
      refine h2.trans ?_
      nlinarith
    have ha2 := le_aLJ_sq
    have e : β / 1e12 * (M.card * (spc t ^ 2 / aLJ ^ 2) *
        (2 * (49 + ((0 : ℕ) : ℝ)) ^ 6 * (1.545 / (2 * (β / 2))))) =
        (M.card * spc t ^ 2) * (2 * 49 ^ 6 * 1.545 / 1e12) / aLJ ^ 2 := by
      push_cast; field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    have h3 : (M.card : ℝ) * spc t ^ 2 * (2 * 49 ^ 6 * 1.545 / 1e12) ≤
        4.84 * L ^ 2 * (2 * 49 ^ 6 * 1.545 / 1e12) :=
      mul_le_mul_of_nonneg_right h1 (by norm_num)
    refine h3.trans ?_
    have h4 : (4.84 : ℝ) * (2 * 49 ^ 6 * 1.545 / 1e12) ≤ 0.98048 := by norm_num
    nlinarith [sq_nonneg L]
  · have h1 := frozen_far ht hp hz
    rw [norm_sub_rev] at h1
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [pow_pos hℓ 2]

lemma rhoT_eq (t : ℝ) : rhoT t = (cv (spc t))⁻¹ := by
  unfold rhoT cv; rw [mul_inv, inv_div]; field_simp

lemma le_rhoT (ht : 1 ≤ t) {a b : ℝ} (h : a * cv (spc t) ≤ b) : a ≤ rhoT t * b := by
  have hcv := cv_pos (spc_pos ht)
  rw [rhoT_eq, inv_mul_eq_div, le_div_iff₀ hcv]; exact h

lemma rhoT_le (ht : 1 ≤ t) {a b : ℝ} (h : b ≤ a * cv (spc t)) : rhoT t * b ≤ a := by
  have hcv := cv_pos (spc_pos ht)
  rw [rhoT_eq, inv_mul_eq_div, div_le_iff₀ hcv]; exact h

lemma rhoT_pos (ht : 1 ≤ t) : 0 < rhoT t := by
  rw [rhoT_eq]; exact inv_pos.mpr (cv_pos (spc_pos ht))

lemma muT_ge_eT (ht : 1 ≤ t) : 0 ≤ muT t - eT t := by
  rw [muT_sub_eT]
  have : 0 ≤ t ^ 2 - t := by nlinarith
  positivity

lemma log_A_pos (hβ : 1e12 ≤ β) : 0 ≤ Real.log (Real.exp 1 * 2400 * β / Real.pi) := by
  refine Real.log_nonneg ?_
  rw [le_div_iff₀ Real.pi_pos, one_mul]
  have h1 := Real.pi_le_four
  have h2 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  norm_num at hβ
  nlinarith

/-- The integral of the number of points. -/
lemma lintegral_count (hG : IsGibbs β μ P) (hP : Stationary P) (hβ : 0 < β) {L : ℝ} (hL : 0 ≤ L) :
    ∫⁻ S, S.meas (square 0 L) ∂P = density P * ENNReal.ofReal (L ^ 2) := by
  rw [intensity_eq hP (density_ne_top hG hP hβ) (measurableSet_square 0 L), volume_square 0 hL]

/-- Inequality (star) of the paper in the square of side `L`, for `ζ = 10⁻¹² β`. -/
theorem star (hG : IsGibbs β μ P) (hP : Stationary P) (hβ : 1e12 ≤ β) (ht : 1 ≤ t) (ht2 : t ≤ 2)
    (hμ : μ = muT t) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 5 ≤ L →
      ENNReal.ofReal (Real.log (β / 1e12)) * (density P * ENNReal.ofReal (L ^ 2)) +
          ENNReal.ofReal (β / 2) * ∫⁻ S, ENNReal.ofReal (dL t L S) ∂P ≤
        ENNReal.ofReal ((rhoT t * Real.log (Real.exp 1 * 2400 * β / Real.pi) + 1) * L ^ 2 +
          K * (L * √L)) := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  have hℓ := spc_ge ht ht2
  have hℓ0 := spc_pos ht
  obtain ⟨K1, hK1, hA⟩ := attr_small hG hP hβ0
  obtain ⟨K2, hK2, hW⟩ := windows hℓ (spc_le_one ht)
  have hρ := rhoT_pos ht
  have hm := muT_ge_eT ht
  refine ⟨β * K1 + β * ((muT t - eT t) * (rhoT t * (2 * K2)) + K2), by positivity,
    fun L hL => ?_⟩
  have hL0 : 0 ≤ L := by linarith
  have hLL : 0 ≤ L * √L := by positivity
  obtain ⟨κ, hκ0, hκ, hvol⟩ := frozen_kappa hβ ht ht2 hL
  set ζ := β / 1e12 with hζ
  have hζ1 : 1 ≤ ζ := by rw [hζ, le_div_iff₀ (by norm_num)]; linarith
  have hζ0 : 0 < ζ := by linarith
  have hlog : 0 ≤ Real.log ζ := Real.log_nonneg hζ1
  set T := winS (spc t) L with hT
  set C := winC (spc t) L with hC
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hW L hL
  rw [← hT] at w1 w2 w5
  rw [← hC] at w3 w4 w6
  set a : Config → ℝ≥0∞ := fun S => ENNReal.ofReal (Real.log ζ) * S.meas (square 0 L) +
    ENNReal.ofReal (β / 2) * ENNReal.ofReal (dL t L S) with ha
  have hcm : Measurable fun S : Config => S.meas (square 0 L) :=
    Config.measurable_meas_set measurable_id (measurable_snd (measurableSet_square _ _))
  have hdm : Measurable fun S : Config => ENNReal.ofReal (dL t L S) :=
    (measurable_dL ht L).ennreal_ofReal
  have ham : Measurable a := (hcm.const_mul _).add (hdm.const_mul _)
  have hfinm : ∀ S : Config, S.meas (square 0 L) ≠ ⊤ := fun S =>
    (S.meas_lt_top_of_bdd (square_subset_ball_zero L)).ne
  have hat : ∀ S, a S ≠ ⊤ := fun S => ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinm S),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have hcore := gibbs_core hG hβ0 (show 0 < L by linarith) ham hat
    (U := fun n x => n * Real.log ζ + -(β / 2) * frozenExcess t T x)
    (k := -L ^ 2 + ζ * κ) (z0 := zLow β μ t L) (u0 := β * qT t T)
    (poissonInt_exp_le hL0 hζ0 hκ0 hvol) (partG_lower hβ ht ht2 hL0) (by
      intro S n
      filter_upwards [ae_injective n] with x hxi hx
      have e1 : ((S.out (square 0 L)).add x).meas (square 0 L) = n :=
        S.meas_add (measurableSet_square 0 L) hxi hx
      have e2 := dL_add (t := t) S hxi hx
      have h0 : 0 ≤ frozenExcess t T x := frozenExcess_nonneg ht (winS_injective ht hxi hx)
      have e3 : (a ((S.out (square 0 L)).add x)).toReal =
          Real.log ζ * n + β / 2 * frozenExcess t T x := by
        simp only [ha]
        rw [e1, e2, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.natCast_ne_top n)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ENNReal.ofReal_ne_top), ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hlog, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal h0, ENNReal.toReal_natCast]
      rw [e3, frozenExcess_eq ht T x, ← hμ]
      have h1 : ∑ i, wF t T (x i) ≤ 0 := Finset.sum_nonpos fun i _ => wF_nonpos ht ht2 (hx i)
      have h2 : β * ∑ i, wF t T (x i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ0.le h1
      linarith)
  have hint : ∫⁻ S, a S ∂P = ENNReal.ofReal (Real.log ζ) * (density P * ENNReal.ofReal (L ^ 2)) +
      ENNReal.ofReal (β / 2) * ∫⁻ S, ENNReal.ofReal (dL t L S) ∂P := by
    simp only [ha]
    rw [lintegral_add_left (hcm.const_mul _), lintegral_const_mul _ hcm, lintegral_const_mul _ hdm,
      lintegral_count hG hP hβ0 hL0]
  rw [hint] at hcore
  refine hcore.trans ?_
  have h1 : ENNReal.ofReal β * ∫⁻ S, attr L S ∂P ≤ ENNReal.ofReal (β * (K1 * (L * √L))) := by
    rw [ENNReal.ofReal_mul hβ0.le]
    exact mul_le_mul_right (hA L (by linarith)) _
  refine (add_le_add_left h1 _).trans ?_
  set lA := Real.log (Real.exp 1 * 2400 * β / Real.pi) with hlA
  have hlA0 : 0 ≤ lA := log_A_pos hβ
  -- the constant
  have h2 : -L ^ 2 + ζ * κ + β * qT t T - zLow β μ t L ≤
      (rhoT t * lA + 1) * L ^ 2 +
        β * ((muT t - eT t) * (rhoT t * (2 * K2)) + K2) * (L * √L) := by
    have e1 : Real.log (Real.pi / (Real.exp 1 * 2400 * β)) = -lA := by
      rw [hlA, ← Real.log_inv, inv_div]
    unfold qT zLow
    rw [← hC, e1, hμ]
    have h3 : (C.card : ℝ) ≤ rhoT t * L ^ 2 := le_rhoT ht w3
    have h4 := mul_le_mul_of_nonneg_right h3 hlA0
    have h5 : (T.card : ℝ) - C.card ≤ rhoT t * (2 * K2 * (L * √L)) := le_rhoT ht (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h5 hm
    have h7 := (abs_le.mp w5).1
    have h8 := (abs_le.mp w6).1
    have h9 : (muT t - eT t) * ((T.card : ℝ) - C.card) - bdS (spc t) T / 2 - bdS (spc t) C / 2 ≤
        (muT t - eT t) * (rhoT t * (2 * K2 * (L * √L))) + K2 * (L * √L) := by linarith
    have h10 := mul_le_mul_of_nonneg_left h9 hβ0.le
    nlinarith
  rcases le_total 0 (-L ^ 2 + ζ * κ + β * qT t T - zLow β μ t L) with h | h
  · rw [← ENNReal.ofReal_add (by positivity) h]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  · rw [ENNReal.ofReal_of_nonpos h, add_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 0 ≤ (rhoT t * lA + 1) * L ^ 2 := by positivity
    have h4 : 0 ≤ β * ((muT t - eT t) * (rhoT t * (2 * K2)) + K2) * (L * √L) := by positivity
    linarith

/-- The pressure `p_t = ρ_ℓ (μ_t - e_ℓ)`. -/
noncomputable def pT (t : ℝ) : ℝ := (muT t - eT t) * rhoT t

/-- Comparison with the lattice at another spacing. -/
theorem dual (hG : IsGibbs β μ P) (hP : Stationary P) (hβ : 0 < β) {t' : ℝ} (ht' : 1 ≤ t')
    (htt : t' ≤ t) (ht2 : t ≤ 2) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 5 ≤ L →
      ENNReal.ofReal ((pT t - pT t') * L ^ 2 - K * (L * √L)) ≤
        ∫⁻ S, ENNReal.ofReal (dL t L S) ∂P +
          ENNReal.ofReal (muT t - muT t') * (density P * ENNReal.ofReal (L ^ 2)) := by
  have ht : 1 ≤ t := ht'.trans htt
  have ht2' : t' ≤ 2 := htt.trans ht2
  haveI := hG.prob
  obtain ⟨K1, hK1, hA⟩ := latOut_small hG hP hβ (spc_pos ht) (spc_le_one ht)
  obtain ⟨K2, hK2, hW⟩ := windows (spc_ge ht ht2) (spc_le_one ht)
  obtain ⟨K3, hK3, hW'⟩ := windows (spc_ge ht' ht2') (spc_le_one ht')
  have hm := muT_ge_eT ht
  have hm' := muT_ge_eT ht'
  have hρ' := rhoT_pos ht'
  have hΔ : 0 ≤ muT t - muT t' := by
    have e : muT t - muT t' = |eTri| * ((t - t') * (7 * (t + t') - 8)) := by unfold muT; ring
    rw [e]
    exact mul_nonneg (abs_nonneg _) (mul_nonneg (by linarith) (by linarith))
  refine ⟨25 * K1 + K2 + K3 + (muT t' - eT t') * (rhoT t' * K3), by positivity, fun L hL => ?_⟩
  have hL0 : 0 ≤ L := by linarith
  have hLL : 0 ≤ L * √L := by positivity
  set T := winS (spc t) L with hT
  set T' := winS (spc t') L with hT'
  obtain ⟨w1, w2, -, -, w5, -⟩ := hW L hL
  obtain ⟨w1', w2', -, -, w5', -⟩ := hW' L hL
  -- pointwise
  have hpt : ∀ S : Config, ENNReal.ofReal (qT t T - qT t' T') ≤
      ENNReal.ofReal (dL t L S) + ENNReal.ofReal (muT t - muT t') * S.meas (square 0 L) +
        25 * ∫⁻ x in square 0 L, latOut (spc t) T x ∂S.meas := by
    intro S
    have hne : ∀ x, latOut (spc t) T x ≠ ⊤ := latOut_ne_top (spc_pos ht) (spc_le_one ht) T
    have h1 := dL_nonneg ht' L S
    have h0 := dL_nonneg ht L S
    have e1 := frozenExcess_eq ht' T' (ptsL L S)
    have e2 := frozenExcess_eq ht T (ptsL L S)
    change dL t' L S = _ at e1
    change dL t L S = _ at e2
    have h2 : ∑ i, wF t' T' (ptsL L S i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => wF_nonpos ht' ht2' (ptsL_mem L S i).2
    have h3 : -(25 * ∑ i, (latOut (spc t) T (ptsL L S i)).toReal) ≤ ∑ i, wF t T (ptsL L S i) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ => (abs_le.mp (abs_wF_le ht ht2 (ptsL_mem L S i).2)).1
    rw [← sum_ptsL, ← card_ptsL, ← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr fun i _ =>
      hne (ptsL L S i)), ENNReal.toReal_sum fun i _ => hne _, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hΔ, show (25 : ℝ≥0∞) = ENNReal.ofReal 25 by simp,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add h0 (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  have hcm : Measurable fun S : Config => S.meas (square 0 L) :=
    Config.measurable_meas_set measurable_id (measurable_snd (measurableSet_square _ _))
  have hlm : Measurable fun S : Config => ∫⁻ x in square 0 L, latOut (spc t) T x ∂S.meas :=
    Config.measurable_setLIntegral measurable_id (f := fun _ x => latOut (spc t) T x)
      ((measurable_latOut _ _).comp measurable_snd) (measurableSet_square 0 L)
  have h1 := lintegral_mono (μ := P) hpt
  rw [lintegral_const, measure_univ, mul_one, lintegral_add_right _ (hlm.const_mul _),
    lintegral_add_right _ (hcm.const_mul _), lintegral_const_mul _ hcm, lintegral_const_mul _ hlm,
    lintegral_count hG hP hβ hL0] at h1
  have h2 := hA L (by linarith) T fun p hp h => hp ((mem_winS (spc_pos ht)).mpr fun i => by
    have h3 := h i
    have e0 : (0 : Plane) i = 0 := rfl
    have := spc_pos ht
    rw [e0] at h3
    constructor <;> linarith [h3.1, h3.2])
  have h3 : ENNReal.ofReal (qT t T - qT t' T') ≤ ∫⁻ S, ENNReal.ofReal (dL t L S) ∂P +
      ENNReal.ofReal (muT t - muT t') * (density P * ENNReal.ofReal (L ^ 2)) +
        ENNReal.ofReal (25 * (K1 * (L * √L))) := by
    refine h1.trans (add_le_add_right ?_ _)
    rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 25 = 25 by simp]
    exact mul_le_mul_right h2 _
  have h4 : (pT t - pT t') * L ^ 2 - (25 * K1 + K2 + K3 + (muT t' - eT t') * (rhoT t' * K3)) *
      (L * √L) + 25 * (K1 * (L * √L)) ≤ qT t T - qT t' T' := by
    unfold qT pT
    have g1 := mul_le_mul_of_nonneg_left (rhoT_le ht w1) hm
    have g2 := mul_le_mul_of_nonneg_left (le_rhoT ht' w2') hm'
    have g3 := (abs_le.mp w5).2
    have g4 := (abs_le.mp w5').1
    have g5 : 0 ≤ K2 * (L * √L) := by positivity
    have g6 : 0 ≤ K3 * (L * √L) := by positivity
    linarith
  rcases le_total ((pT t - pT t') * L ^ 2 - (25 * K1 + K2 + K3 +
      (muT t' - eT t') * (rhoT t' * K3)) * (L * √L)) 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos h]; exact zero_le
  · have h5 : 0 ≤ 25 * (K1 * (L * √L)) := by positivity
    have h6 := (ENNReal.ofReal_le_ofReal h4).trans h3
    rw [ENNReal.ofReal_add h h5] at h6
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h6

/-! ### Part (a) -/

/-- Part (a) of Theorem 1.7. -/
theorem free_density (hG : IsGibbs β μ P) (hP : Stationary P) (hβ : 1e12 ≤ β) (hμ : μ < eTri) :
    density P ≤ ENNReal.ofReal (Real.exp (-β * (eTri - μ) / 2)) := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  have ha := aLJ_pos
  have hd := density_ne_top hG hP hβ0
  set s := β * (eTri - μ) with hs
  have hs0 : 0 < s := mul_pos hβ0 (by linarith)
  set E := Real.exp (-(s / 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set ζ := β / 2e11 * E with hζ
  have hζ0 : 0 < ζ := by positivity
  have hlog5 : 1 ≤ Real.log (β / 2e11) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h1 := Real.exp_one_lt_d9
    rw [le_div_iff₀ (by norm_num)]
    norm_num at hβ ⊢; linarith
  have hlogζ : Real.log ζ = Real.log (β / 2e11) - s / 2 := by
    rw [hζ, Real.log_mul (by positivity) hE0.ne', hE, Real.log_exp]; ring
  set c1 := Real.log ζ + s with hc1
  have hc1' : 1 ≤ c1 := by rw [hc1, hlogζ]; linarith
  obtain ⟨K1, hK1, hA⟩ := attr_small hG hP hβ0
  have key : ∀ L : ℝ, 5 ≤ L → (density P).toReal * L ^ 2 ≤ E * L ^ 2 + β * K1 * (L * √L) := by
    intro L hL
    have hL0 : 0 ≤ L := by linarith
    have hLL : 0 ≤ L * √L := by positivity
    obtain ⟨M, hM, hMc⟩ := exists_cells (h := aLJ / 2) (L := L) (by positivity) hL0
    set κ : ℝ := M.card * (2 * 49 ^ 6 * (1.545 / (2 * β))) with hκ
    have hκ0 : 0 ≤ κ := by positivity
    have hκL : ζ * κ ≤ E * L ^ 2 := by
      have e : ζ * κ = E * ((M.card : ℝ) * (2 * 49 ^ 6 * 1.545 / 4e11)) := by
        rw [hζ, hκ]; field_simp; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ hE0.le
      have h1 : L / (aLJ / 2) + 1 ≤ 2.23 * L := by
        have h2 : L / (aLJ / 2) ≤ 2.02 * L := by
          rw [div_le_iff₀ (by positivity)]; nlinarith [aLJ_bounds.1]
        linarith
      have h2 := hMc.trans (pow_le_pow_left₀ (by positivity) h1 2)
      have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 2 * 49 ^ 6 * 1.545 / 4e11 by norm_num)
      refine h3.trans ?_
      have h4 : (2.23 : ℝ) ^ 2 * (2 * 49 ^ 6 * 1.545 / 4e11) ≤ 1 := by norm_num
      nlinarith [sq_nonneg L]
    have hcm : Measurable fun S : Config => S.meas (square 0 L) :=
      Config.measurable_meas_set measurable_id (measurable_snd (measurableSet_square _ _))
    have hcore := gibbs_core hG hβ0 (show 0 < L by linarith)
      (a := fun S => ENNReal.ofReal c1 * S.meas (square 0 L)) (hcm.const_mul _)
      (fun S => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (S.meas_lt_top_of_bdd (square_subset_ball_zero L)).ne)
      (U := fun n x => n * Real.log ζ + -β * excess x)
      (k := -L ^ 2 + ζ * κ) (z0 := -L ^ 2) (u0 := 0)
      (poissonInt_exp_le hL0 hζ0 hκ0 fun n =>
        free_volume_le (by norm_num at hβ ⊢; linarith) (square 0 L) M hM)
      (partG_lower_empty hL0) (by
        intro S n
        filter_upwards [ae_injective n] with x hxi hx
        have e1 : ((S.out (square 0 L)).add x).meas (square 0 L) = n :=
          S.meas_add (measurableSet_square 0 L) hxi hx
        have e2 : excess x = energy x - n * eTri := rfl
        rw [e1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_natCast, e2,
          hc1, hs]
        linarith)
    rw [lintegral_const_mul _ hcm, lintegral_count hG hP hβ0 hL0] at hcore
    have h1 : ENNReal.ofReal β * ∫⁻ S, attr L S ∂P ≤ ENNReal.ofReal (β * (K1 * (L * √L))) := by
      rw [ENNReal.ofReal_mul hβ0.le]
      exact mul_le_mul_right (hA L (by linarith)) _
    have h2 := hcore.trans (add_le_add_left h1 _)
    rw [show -L ^ 2 + ζ * κ + 0 - -L ^ 2 = ζ * κ by ring, ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_toReal hd, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    have h3 : 0 ≤ (density P).toReal * L ^ 2 := by positivity
    nlinarith
  rw [← ENNReal.ofReal_toReal hd]
  refine ENNReal.ofReal_le_ofReal ((limit_le key).trans (le_of_eq ?_))
  rw [hE]; congr 1; rw [hs]; ring

end LJ.Local
