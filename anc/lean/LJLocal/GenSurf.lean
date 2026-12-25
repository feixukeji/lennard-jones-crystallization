import LJLocal.GenLower

/-!
# Theorem 1.5 for all exponents: the case `n = 3` and the conclusion
-/

open Filter Topology MeasureTheory Set
open Real (pi_pos)
open scoped Real

namespace LJ.Gen

open LJ
open LJ.Perim (Bs)

lemma large_facts (K₁ C κ' c₃ δ u : ℝ) (hδ : 0 < δ) (hu : 0 < u) : ∃ l₀ : ℝ, 9 ≤ l₀ ∧ ∀ l, l₀ ≤ l →
    κ' / u ≤ l ∧ C ≤ l ∧ 2 * K₁ * l ^ 7 ≤ Real.exp (l / 2) ∧ c₃ ≤ Real.exp (l / 2) ∧
    18 * Real.log l - 2 * Real.log δ ≤ l / 2 := by
  have h1 : ∀ᶠ l : ℝ in atTop, 2 * K₁ * l ^ 7 ≤ Real.exp (l / 2) := by
    have h := (isLittleO_pow_exp_pos_mul_atTop (k := 7) (b := 1 / 2) (by norm_num)).bound
      (show 0 < 1 / (2 * |K₁| + 1) by positivity)
    filter_upwards [h, eventually_ge_atTop 0] with l hl hl0
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le,
      one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hl
    have h2 : 2 * K₁ * l ^ 7 ≤ l ^ 7 * (2 * |K₁| + 1) := by
      have h3 := le_abs_self K₁
      have h4 : 0 ≤ l ^ 7 := by positivity
      nlinarith
    rw [show l / 2 = 1 / 2 * l by ring]
    exact h2.trans hl
  have h2 : ∀ᶠ l : ℝ in atTop, c₃ ≤ Real.exp (l / 2) :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      ).eventually_ge_atTop c₃
  have h3 : ∀ᶠ l : ℝ in atTop, 18 * Real.log l - 2 * Real.log δ ≤ l / 2 := by
    have h := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 72 by norm_num)
    filter_upwards [h, eventually_ge_atTop 1, eventually_ge_atTop (-8 * Real.log δ)] with l hl a b
    rw [Real.norm_of_nonneg (Real.log_nonneg a), id, Real.norm_of_nonneg (by linarith)] at hl
    linarith
  obtain ⟨l₀, h⟩ := eventually_atTop.mp ((eventually_ge_atTop (κ' / u)).and
    ((eventually_ge_atTop C).and (h1.and (h2.and h3))))
  exact ⟨max 9 l₀, le_max_left _ _, fun l hl => h l ((le_max_right _ _).trans hl)⟩

set_option maxHeartbeats 1000000 in
/-- The case `n = 3`. -/
theorem lower_eq (L : PowPair) (hq : L.q = 3 / 2) : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
    ∀ x : Fin N → Plane, Function.Injective x →
      c * (√N * Real.log N) ≤ L.exc (sq aLJ x) := by
  obtain ⟨u₀, hu₀, hneg, hpos⟩ := L.rho_sign
  obtain ⟨c₂, u₂, hc₂, hu₂, h₂⟩ := om_small L
  obtain ⟨c₃, C₃, hc₃, hC₃, h₃⟩ := Bs_ge
  obtain ⟨C, hC1, hC⟩ := Th_bound
  obtain ⟨K, hK, hbad⟩ := nBad_le L
  obtain ⟨c₀, hc₀, hsq⟩ := exc_ge_sqrt L
  have ha := aLJ_pos
  have hk := kappa_pos
  have hk1 := kappa_ge
  set K₁ := K * aLJ ^ 6 * ((aLJ / 4) ^ 2)⁻¹ with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  set δ := min 1 (c₃ / (2 * (C₃ * K₁))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  set u₄ := min (min u₀ u₂) 1 with hu₄
  have hu₄0 : 0 < u₄ := lt_min (lt_min hu₀ hu₂) one_pos
  obtain ⟨l₀, hl₀, hl⟩ := large_facts K₁ C (kappa ^ 2) (24 * kappa * C / c₃) δ u₄ hδ0 hu₄0
  set c₇ := c₃ / (8 * kappa) with hc₇
  have hc₇0 : 0 < c₇ := by positivity
  refine ⟨min (min 1 (c₂ * c₇ / 2)) (c₀ / l₀), by positivity, fun N hN x hx => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN0
  have hl1 : 0 < Real.log N := Real.log_pos (by linarith)
  set l := Real.log N with hld
  have hpr : 0 < √(N : ℝ) * l := by positivity
  by_cases hlarge : l₀ ≤ l
  swap
  · refine le_trans ?_ (hsq N x hx)
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hpr.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left (not_le.mp hlarge).le hsN.le
    nlinarith
  by_cases hexc : √(N : ℝ) * l ≤ L.exc (sq aLJ x)
  · refine le_trans ?_ hexc
    exact mul_le_of_le_one_left hpr.le ((min_le_left _ _).trans (min_le_left _ _))
  have hexc' := (not_le.mp hexc).le
  obtain ⟨g1, g2, g3, g4, g5⟩ := hl l hlarge
  have hl9 : 9 ≤ l := hl₀.trans hlarge
  have hl0 : 0 < l := by linarith
  have hNe : (N : ℝ) = Real.exp l := (Real.exp_log hN0).symm
  have hsNe : √(N : ℝ) = Real.exp (l / 2) := by
    rw [hNe, ← Real.exp_half]
  rw [← hsNe] at g3 g4
  -- the reference scale
  set c := kappa ^ 2 / (4 * l) with hc
  have hc0 : 0 < c := by positivity
  have hcu : c ≤ u₄ := by
    rw [hc, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hu₄0] at g1
    nlinarith
  have hc1 : c ≤ 1 := hcu.trans (min_le_right _ _)
  have hcu0 : c ≤ u₀ := hcu.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcu2 : c ≤ u₂ := hcu.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hk13 : 13 ≤ kappa ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hk1 2
    norm_num at this
    linarith
  have f1 : 2 / √c ≤ l := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hc0)]
    have h1 : 4 / l ^ 2 ≤ c := by
      rw [hc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : 2 / l ≤ √c := Real.le_sqrt_of_sq_le (by rw [div_pow]; norm_num; exact h1)
    rw [div_le_iff₀ hl0] at h2
    linarith
  have f2 : N * Real.exp (-(2 * c * l ^ 2)) ≤ Real.exp (-32) / 2 := by
    rw [hNe, ← Real.exp_add]
    have h1 : 2 * c * l ^ 2 = kappa ^ 2 * l / 2 := by rw [hc]; field_simp; ring
    have h2 : l + -(2 * c * l ^ 2) ≤ -33 := by rw [h1]; nlinarith
    have h3 : Real.exp (-33) ≤ Real.exp (-32) / 2 := by
      have h4 : Real.exp (-33) = Real.exp (-32) * Real.exp (-1) := by
        rw [← Real.exp_add]; norm_num
      have h5 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have := Real.add_one_le_exp 1
        norm_num at this ⊢
        linarith
      rw [h4]
      nlinarith [Real.exp_pos (-32)]
    exact (Real.exp_le_exp.mpr h2).trans h3
  -- few defective points
  have f3 : (Local.nBad (aLJ * l) (aLJ / 4) x : ℝ) ≤ √N * (K₁ * l ^ 7) := by
    refine (hbad (aLJ * l) (aLJ / 4) (by positivity) (by positivity) le_rfl N x hx).trans ?_
    have h1 : max (aLJ * l) aLJ = aLJ * l := max_eq_left (by nlinarith)
    rw [h1]
    have h2 : 0 ≤ K * (aLJ * l) ^ 6 * ((aLJ / 4) ^ 2)⁻¹ := by positivity
    refine (mul_le_mul_of_nonneg_left hexc' h2).trans (le_of_eq ?_)
    rw [hK₁]; ring
  have f4 : (Local.nBad (aLJ * l) (aLJ / 4) x : ℝ) ≤ N / 2 := by
    refine f3.trans ?_
    have h1 : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hN0.le
    nlinarith
  -- the interval
  set β := (δ / l ^ 9) ^ 2 with hβ
  have hβ0 : 0 < β := by positivity
  have hsβ : √β = δ / l ^ 9 := Real.sqrt_sq (by positivity)
  have hlogβ : Real.log β = 2 * Real.log δ - 18 * Real.log l := by
    rw [hβ, Real.log_pow, Real.log_div hδ0.ne' (by positivity), Real.log_pow]; push_cast; ring
  have hβc : β ≤ c / 2 := by
    have h1 : β ≤ 1 / l := by
      rw [hβ, div_pow, div_le_div_iff₀ (by positivity) hl0]
      have h2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0.le (min_le_left _ _)
      have h3 : l ≤ (l ^ 9) ^ 2 := by
        rw [← pow_mul]; exact le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    refine h1.trans ?_
    rw [hc, div_div, div_le_div_iff₀ hl0 (by positivity)]
    nlinarith
  have hlogq : l / 2 ≤ Real.log (β / (1 / N)) := by
    rw [div_div_eq_mul_div, div_one, Real.log_mul hβ0.ne' hN0.ne', hlogβ]
    linarith
  have hαβ : 1 / (N : ℝ) ≤ β := by
    by_contra hcon
    have h1 : β / (1 / N) ≤ 1 := (div_le_one (by positivity)).mpr (not_le.mp hcon).le
    have := Real.log_nonpos (by positivity) h1
    linarith
  -- comparison of `F` and `B`
  have f5 : ∀ u, 0 < u → u ≤ c → FX (sq aLJ x) u ≤ (Bs (un x) u / kappa - N) / 2 + C ∧
      (Bs (un x) u / kappa - N) / 2 - 2 * C ≤ FX (sq aLJ x) u := by
    intro u hu huc
    have h1 : 4 * l ≤ kappa ^ 2 / u := by
      rw [le_div_iff₀ hu]
      have := mul_le_mul_of_nonneg_left huc (by positivity : 0 ≤ 4 * l)
      refine this.trans (le_of_eq ?_)
      rw [hc]; field_simp
    have h2 : Real.exp (-(kappa ^ 2 / u / 2)) ≤ Real.exp (-(2 * l)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ C)
    have hel : (N : ℝ) ^ 2 * Real.exp (-(2 * l)) = 1 := by
      rw [hNe, ← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    refine FX_near x hC hu (huc.trans hc1) (by linarith) (h3.trans ?_) ?_ (by omega)
    · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (2 * l)
      linarith
    · calc (N : ℝ) ^ 2 * (C * Real.exp (-(kappa ^ 2 / u / 2)))
          ≤ (N : ℝ) ^ 2 * (C * Real.exp (-(2 * l))) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ = C * ((N : ℝ) ^ 2 * Real.exp (-(2 * l))) := by ring
        _ = C := by rw [hel, mul_one]
  have hI : IntervalIntegrable (fun u : ℝ => c₂ * c₇ * √N * u⁻¹) volume (1 / N) β := by
    refine (intervalIntegral.intervalIntegrable_inv (fun u hu => ?_) continuousOn_id).const_mul _
    rw [uIcc_of_le hαβ] at hu
    exact (lt_of_lt_of_le (by positivity) hu.1).ne'
  have hmain := exc_ge_int L hx hu₀ hneg hpos (by positivity : (0 : ℝ) ≤ 1 / N) hαβ _ hI (by
    rintro u ⟨hu1, hu2⟩
    have hu0 : 0 < u := lt_trans (by positivity) hu1
    have huc : u ≤ c := hu2.le.trans (hβc.trans (by linarith))
    have hsu : 0 < √u := Real.sqrt_pos.mpr hu0
    have hsu2 : √u * √u = u := Real.mul_self_sqrt hu0.le
    have hsuβ : √u ≤ δ / l ^ 9 := by rw [← hsβ]; exact Real.sqrt_le_sqrt hu2.le
    have hsu1 : √u ≤ 1 := Real.sqrt_le_one.mpr (huc.trans hc1)
    have b1 := h₃ N x l c u (by omega) hc0 hc1 (by linarith) f1 f2 f4 hu0 (hu2.le.trans hβc) (by
      rw [div_lt_iff₀ hN0] at hu1; linarith)
    -- absorb the defective points
    have b2 : C₃ * (l ^ 2 * Local.nBad (aLJ * l) (aLJ / 4) x) ≤ √N * (c₃ / √u / 2) := by
      have e1 : C₃ * (l ^ 2 * (√N * (K₁ * l ^ 7))) = √N * (C₃ * K₁ * l ^ 9) := by ring
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f3 (sq_nonneg l)) hC₃.le).trans ?_
      rw [e1]
      refine mul_le_mul_of_nonneg_left ?_ hsN.le
      rw [div_div, le_div_iff₀ (by positivity)]
      have e2 : √u * l ^ 9 ≤ δ := by rwa [le_div_iff₀ (by positivity)] at hsuβ
      have e3 : δ * (2 * (C₃ * K₁)) ≤ c₃ := by
        rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
      have e4 := mul_le_mul_of_nonneg_right e2 (by positivity : 0 ≤ 2 * (C₃ * K₁))
      linarith
    have b3 : √N * (c₃ / √u / 2) ≤ Bs (un x) c - Bs (un x) u := by
      have : √(N : ℝ) * (c₃ / √u) = √N * (c₃ / √u / 2) + √N * (c₃ / √u / 2) := by ring
      linarith
    have b4 := (f5 c hc0 le_rfl).2
    have b5 := (f5 u hu0 huc).1
    have b6 : (Bs (un x) c - Bs (un x) u) / kappa / 2 - 3 * C ≤
        FX (sq aLJ x) c - FX (sq aLJ x) u := by
      rw [sub_div]; linarith
    have b7 := FX_mono (dphi_nonneg aLJ_pos x) hc0 hcu0
    have b8 : 3 * C ≤ c₇ * √N / √u := by
      rw [le_div_iff₀ hsu]
      rw [div_le_iff₀ hc₃] at g4
      have e1 : 3 * C ≤ c₇ * √N := by
        rw [hc₇, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      refine le_trans ?_ e1
      exact mul_le_of_le_one_right (by linarith) hsu1
    have b9 : c₇ * √N / √u ≤ FX (sq aLJ x) u₀ - FX (sq aLJ x) u := by
      have e1 := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right b3 hk.le)
        (by norm_num : (0 : ℝ) ≤ 2)
      have e2 : √(N : ℝ) * (c₃ / √u / 2) / kappa / 2 = 2 * (c₇ * √N / √u) := by
        rw [hc₇]; field_simp; ring
      linarith
    have b10 := h₂ u hu0 (huc.trans hcu2)
    have e3 : u ^ (L.q - 2) = 1 / √u := by
      rw [hq, show (3 : ℝ) / 2 - 2 = -(1 / 2) by norm_num, Real.rpow_neg hu0.le,
        ← Real.sqrt_eq_rpow, one_div]
    rw [e3] at b10
    have b11 := mul_le_mul b10 b9 (by positivity) (le_trans (by positivity) b10)
    have e4 : c₂ * (1 / √u) * (c₇ * √N / √u) = c₂ * c₇ * √N * u⁻¹ := by
      have e5 : (√u)⁻¹ * (√u)⁻¹ = u⁻¹ := by rw [← mul_inv, hsu2]
      rw [← e5, div_eq_mul_inv, div_eq_mul_inv, one_mul]
      generalize (√u)⁻¹ = r
      ring
    rw [e4] at b11
    linarith)
  refine le_trans ?_ hmain
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by positivity) hβ0]
  refine (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hpr.le).trans ?_
  have := mul_le_mul_of_nonneg_left hlogq (by positivity : 0 ≤ c₂ * c₇ * √N)
  linarith

/-- Theorem 1.5 for all exponents. -/
theorem surfaceEnergy : SurfaceEnergy := by
  intro m n hn hm
  have ha := spacing_pos hn hm
  obtain ⟨C, hC, hup⟩ := surface_upper hn hm
  set L := pair hn hm with hL
  have hqn : L.q = n / 2 := rfl
  have key : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → Plane, Function.Injective x →
      c * surf n N ≤ L.exc (sq aLJ x) := by
    rcases lt_trichotomy n 3 with h | h | h
    · obtain ⟨c, hc, h1⟩ := lower_lt L (by rw [hqn]; linarith)
      refine ⟨c, hc, fun N hN x hx => ?_⟩
      have := h1 N (by omega) x hx
      unfold surf
      rw [if_pos h]; rwa [hqn] at this
    · obtain ⟨c, hc, h1⟩ := lower_eq L (by rw [hqn, h])
      refine ⟨c, hc, fun N hN x hx => ?_⟩
      have := h1 N hN x hx
      unfold surf
      rw [if_neg (by linarith), if_pos h]; exact this
    · obtain ⟨c, hc, h1⟩ := exc_ge_sqrt L
      refine ⟨c, hc, fun N hN x hx => ?_⟩
      have := h1 N x hx
      unfold surf
      rw [if_neg (by linarith), if_neg h.ne']; exact this
  obtain ⟨c, hc, h⟩ := key
  refine ⟨c, C, hc, hC, fun N hN => ⟨fun x hx => ?_, hup N hN⟩⟩
  rw [excess_resc hn hm hx]
  exact h N hN _ (resc_injective ha hx)

end LJ.Gen
