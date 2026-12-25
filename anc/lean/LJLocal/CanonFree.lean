import LJLocal.CanonHard
import LJLocal.StatementFree

/-!
# Free energies and lower bounds for the excess in the canonical ensembles
-/

open MeasureTheory Set
open scoped Real ENNReal

namespace LJ.Local

open LJ

variable {N : ℕ}

/-! ### Abstract part -/

lemma log_bounds {Z : ℝ≥0∞} {x w d : ℝ} (hx : 0 < x) (hw : 0 < w)
    (h1 : ENNReal.ofReal ((N.factorial : ℝ) * x ^ N * Real.exp (-d)) ≤ Z)
    (h2 : Z ≤ ENNReal.ofReal ((N.factorial : ℝ) * w ^ N)) :
    0 < Z.toReal / N.factorial ∧ N * Real.log x - d ≤ Real.log (Z.toReal / N.factorial) ∧
      Real.log (Z.toReal / N.factorial) ≤ N * Real.log w := by
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hZ : Z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
  have g1 := (ENNReal.ofReal_le_iff_le_toReal hZ).mp h1
  have g2 := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  have g3 : x ^ N * Real.exp (-d) ≤ Z.toReal / N.factorial := by
    rw [le_div_iff₀ hf]; linarith
  have g4 : Z.toReal / N.factorial ≤ w ^ N := by
    rw [div_le_iff₀ hf]; linarith
  have g5 : 0 < x ^ N * Real.exp (-d) := by positivity
  have hpos := g5.trans_le g3
  refine ⟨hpos, ?_, ?_⟩
  · have := Real.log_le_log g5 g3
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at this
    linarith
  · have := Real.log_le_log hpos g4
    rwa [Real.log_pow] at this

lemma weight_univ {X : Type*} [MeasurableSpace X] (ν : Measure X) {δ : X → ℝ} (hδ : Measurable δ)
    (c β : ℝ) :
    (ν.withDensity fun x => ENNReal.ofReal (Real.exp (-β * (δ x + c)))) Set.univ =
      ENNReal.ofReal (Real.exp (-β * c)) * partZ ν δ β := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, partZ,
    ← lintegral_const_mul _ (measurable_weight hδ β)]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

lemma log_weight {Z : ℝ≥0∞} {a : ℝ} (h : 0 < Z.toReal / N.factorial) :
    Real.log ((ENNReal.ofReal (Real.exp a) * Z).toReal / N.factorial) =
      a + Real.log (Z.toReal / N.factorial) := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_div_assoc,
    Real.log_mul (Real.exp_pos _).ne' h.ne', Real.log_exp]

/-- `(A N/β)^N ≤ N! (e^L/β)^N` if `A e ≤ e^L`. -/
lemma pow_fact {A β L : ℝ} (hA : 0 < A) (hβ : 0 < β) (h : A * Real.exp 1 ≤ Real.exp L) :
    (A * N / β) ^ N ≤ (N.factorial : ℝ) * (Real.exp L / β) ^ N := by
  have hpi := Real.pi_pos
  have he := Real.exp_pos 1
  have h1 := pow_ratio (N := N) (A := A) (C := π / Real.exp 1) (β := β) (L := L) hA
    (by positivity) hβ (by
      refine le_trans (le_of_eq ?_) h
      field_simp)
  refine h1.trans (le_of_eq ?_)
  have e1 : π / (Real.exp 1 * (π / Real.exp 1) * β) = 1 / β := by field_simp
  rw [e1, Real.exp_nat_mul, ← mul_assoc, mul_comm (Real.exp L ^ N), mul_assoc, ← mul_pow,
    mul_one_div]

/-- `log (2400 e / π) ≤ 7.7`. -/
lemma log_lower {β : ℝ} (hβ : 0 < β) :
    -(Real.log β + 7.7) ≤ Real.log (π / (Real.exp 1 * 2400 * β)) := by
  have hpi := Real.pi_pos
  have he := Real.exp_pos 1
  set X := Real.exp 1 * 2400 / π with hX
  have hX0 : 0 < X := by positivity
  have h1 : X ≤ 2077 := by
    rw [hX, div_le_iff₀ hpi]
    have := Real.exp_one_lt_d9
    have := Real.pi_gt_d6
    norm_num at *; linarith
  have h2 : Real.log X ≤ 7.7 := by
    have h3 : 10 * Real.log X = Real.log (X ^ 10) := by rw [Real.log_pow]; norm_num
    have h4 : Real.log (X ^ 10) ≤ 77 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have h5 : Real.exp 77 = Real.exp 1 ^ 77 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h5]
      refine (pow_le_pow_left₀ hX0.le h1 10).trans (le_trans ?_ (pow_le_pow_left₀ (by norm_num)
        (show (2.7182 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 77))
      norm_num
    norm_num; linarith
  have e : π / (Real.exp 1 * 2400 * β) = (X * β)⁻¹ := by rw [hX]; field_simp
  rw [e, Real.log_inv, Real.log_mul hX0.ne' hβ.ne']
  linarith

/-! ### Frozen boundary -/

set_option exponentiation.threshold 400 in
lemma const_free : 8 * (2 * 65 ^ 6 * 1.545) * Real.exp 1 ≤ Real.exp 29.3 := by
  set X := 8 * (2 * 65 ^ 6 * 1.545) * Real.exp 1 with hX
  have hX0 : 0 < X := by positivity
  have h1 : X ≤ 5.069e12 := by
    have h2 := mul_le_mul_of_nonneg_left Real.exp_one_lt_d9.le
      (show (0 : ℝ) ≤ 8 * (2 * 65 ^ 6 * 1.545) by norm_num)
    rw [hX]; refine h2.trans (by norm_num)
  refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (Real.exp_pos _).le ?_
  have h3 : Real.exp 29.3 ^ 10 = Real.exp 1 ^ 293 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  rw [h3]
  refine (pow_le_pow_left₀ hX0.le h1 10).trans (le_trans ?_ (pow_le_pow_left₀ (by norm_num)
    (show (2.7182 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 293))
  norm_num

lemma const_low : 8 * (2 * 65 ^ 6 * 1.545) * Real.exp 1 ^ 3 * 2400 / π ≤ 2.9e16 := by
  rw [div_le_iff₀ Real.pi_pos]
  have h1 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 8 * (2 * 65 ^ 6 * 1.545) * 2400 by norm_num)
  have h3 := Real.pi_gt_d6
  norm_num at h2 h3 ⊢
  linarith

theorem frozenFree : FrozenFree := by
  intro β hβ t ht ht2 S N hS hN Λ hΛ
  have hβ0 : 0 < β := by norm_num at hβ; linarith
  have hpi := Real.pi_pos
  have he := Real.exp_pos 1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hℓ := spc_ge ht ht2
  obtain ⟨h0, htop, -⟩ := frozen_ratio hβ ht ht2 hS hΛ
  have hm := measurable_frozenExcess (N := N) ht S
  have hnn : ∀ᵐ x ∂((volume : Measure (Fin N → Plane)).restrict (Set.univ.pi fun _ : Fin N => Λ)),
      0 ≤ frozenExcess t S x := by
    filter_upwards [frozen_ae ht S Λ] with x hx using frozenExcess_nonneg ht hx
  have e : Fin N ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])).symm
  have hlow := frozen_lower (S := S) ht hℓ e (Λ := Λ) (fun p hp => (fun z hz => by
      refine hΛ.1 p hp ?_
      rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      norm_num at hz hℓ
      linarith)) (C := 2400) (β := β) (by norm_num) (C2_le hℓ) hβ0
      (by norm_num at hβ ⊢; linarith)
  refine ⟨?_, ?_⟩
  · -- the expected excess
    rw [frozenGibbs_eq ht hS]
    have hup := frozen_upper (N := N) ht hS hΛ (u := 2.9e16 * β) (by norm_num at hβ ⊢; linarith)
    have h1 := pow_ratio (N := N) (A := 8 * (2 * 65 ^ 6 * 1.545) / 2.9e16) (C := 2400) (β := β)
      (L := -1) (by norm_num) (by norm_num) hβ0 (by
        have h2 := const_low
        rw [Real.exp_neg, ← one_div, le_div_iff₀ he]
        have e1 : 8 * (2 * 65 ^ 6 * 1.545) / 2.9e16 * Real.exp 1 ^ 2 * 2400 / π * Real.exp 1 =
            8 * (2 * 65 ^ 6 * 1.545) * Real.exp 1 ^ 3 * 2400 / π / 2.9e16 := by ring
        rw [e1, div_le_one (by norm_num)]; exact h2)
    have g0 : (16 * (2 * 65 ^ 6 * 1.545) * N / (2 * (2.9e16 * β))) ^ N ≤
        Real.exp (N * (-1 : ℝ)) * ((N.factorial : ℝ) * (π / (Real.exp 1 * 2400 * β)) ^ N) := by
      refine le_trans (le_of_eq ?_) h1
      congr 1; field_simp; norm_num
    have h3 := expect_ge hm hnn hβ0 h0 htop (M := 2.9e16) (G := N) (by norm_num) (by
      refine (mul_le_mul_right (hup.trans (ENNReal.ofReal_le_ofReal g0)) _).trans
        (le_trans (le_of_eq ?_) hlow)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      congr 1
      rw [mul_neg_one, add_neg_cancel, Real.exp_zero, one_mul])
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h3
    rw [le_div_iff₀ (by positivity)]
    have e1 : 3.4e-17 * N * (1 / β) * ((2.9e16 - 1) * β) = 3.4e-17 * (2.9e16 - 1) * N := by
      field_simp
    rw [e1]
    have h4 : (3.4e-17 * (2.9e16 - 1) : ℝ) ≤ 1 := by norm_num
    have := mul_le_mul_of_nonneg_right h4 hN0.le
    linarith
  · -- the free energy
    set H := frozenEnergy (spc t) S (fun s : S => triPoint (spc t) s.1) with hH
    set Z := partZ (volume.restrict (Set.univ.pi fun _ : Fin N => Λ))
      (fun x => frozenExcess t S x) β with hZ
    have hen : (fun x : Fin N → Plane => frozenEnergy (spc t) S x) =
        fun x => frozenExcess t S x + H := by
      funext x
      unfold frozenExcess
      rw [Fintype.card_fin, hS]; ring
    have hw : frozenWeight β (spc t) S Λ N Set.univ = ENNReal.ofReal (Real.exp (-β * H)) * Z := by
      unfold frozenWeight
      have := weight_univ (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)) hm H β
      rw [← this]
      congr 2; funext x; rw [congrFun hen x]
    have hup := frozen_upper (N := N) ht hS hΛ (u := β) (by norm_num at hβ ⊢; linarith)
    have hup' : Z ≤ ENNReal.ofReal ((N.factorial : ℝ) * (Real.exp 29.3 / β) ^ N) := by
      refine hup.trans (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_)
        (pow_fact (A := 8 * (2 * 65 ^ 6 * 1.545)) (by norm_num) hβ0 const_free)))
      congr 1; field_simp; norm_num
    obtain ⟨p1, p2, p3⟩ := log_bounds (N := N) (d := 0)
      (x := π / (Real.exp 1 * 2400 * β)) (w := Real.exp 29.3 / β) (by positivity) (by positivity)
      (by rw [neg_zero, Real.exp_zero, mul_one]; exact hlow) hup'
    set l := Real.log (Z.toReal / N.factorial) with hl
    refine ⟨-(l / N) - Real.log β, ?_, ?_, ?_⟩
    · rw [Real.log_div (Real.exp_pos _).ne' hβ0.ne', Real.log_exp] at p3
      have : l / N ≤ 29.3 - Real.log β := by rw [div_le_iff₀ hN0]; linarith
      linarith
    · have h1 := mul_le_mul_of_nonneg_left (log_lower hβ0) hN0.le
      have : -(Real.log β + 7.7) ≤ l / N := by rw [le_div_iff₀ hN0]; linarith
      linarith
    · unfold freeFrozen
      rw [hw, log_weight p1, ← hl]
      field_simp
      ring

/-! ### Hard walls -/

lemma excess_ge_sqrt (hN : 1 ≤ N) {x : Fin N → Plane} (hx : Function.Injective x) :
    √N / (√10 * 4.01e7) ≤ excess x := by
  classical
  have h1 := card_le_ten_sq hN x
  have h2 := card_nonhexagonal_le x hx
  set I : ℝ := ((Finset.univ.filter fun i => ¬ Hexagonal (1 / 50) x i).card : ℝ) with hI
  have hI0 : 0 ≤ I := Nat.cast_nonneg _
  have h3 : √N ≤ √10 * I := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, h1.trans (le_of_eq ?_)⟩
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [div_le_iff₀ (by positivity)]
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 10)
  linarith

theorem hardWallFree : HardWallFree := by
  intro ρ k hρ hρ0
  have hpi := Real.pi_pos
  have he := Real.exp_pos 1
  by_cases hk1 : 1.84 ≤ k
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun β _ N hN Λ h => absurd (hard_k hρ hρ0 hN h) hk1⟩
  have hk : 0 < k := lt_of_lt_of_le (by norm_num) hk1
  have hc := cM_pos hρ hk
  have hcB := cB_ge hρ hρ0 hk
  set K := 180 * k + 70 with hK
  have hK0 : 0 < K := by positivity
  set A := cM ρ k * (2 * 49 ^ 6 * 1.545) / 2 with hA
  have hA0 : 0 < A := by positivity
  set L := Real.log (A * Real.exp 1) with hL
  set M := A * Real.exp 1 ^ 3 * 2400 / π + 1 with hM
  have hM1 : 1 < M := by
    have : 0 < A * Real.exp 1 ^ 3 * 2400 / π := by positivity
    linarith
  set c1 := 1 / (√10 * 4.01e7) with hc1
  have hc10 : 0 < c1 := by positivity
  refine ⟨min (c1 / (2 * K + 1)) (1 / (4 * M)), |L| + 7.7 + cB ρ k + 2 * K,
    lt_min (by positivity) (by positivity), by positivity, fun β hβ N hN Λ h => ?_⟩
  have hβ0 : 0 < β := by norm_num at hβ; linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN0
  have hss : √(N : ℝ) * √N = N := Real.mul_self_sqrt hN0.le
  obtain ⟨h0, htop⟩ := hard_finite hβ hρ hk hN h
  have hm := measurable_excess N
  have hE1 : ENNReal.ofReal (√N / (√10 * 4.01e7)) ≤
      ∫⁻ x, ENNReal.ofReal (excess x) ∂(gibbs β Λ N) := by
    rw [gibbs_eq]
    haveI := boltz_prob hm h0 htop
    have h1 : ∀ᵐ x ∂(boltz (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)) excess β),
        ENNReal.ofReal (√N / (√10 * 4.01e7)) ≤ ENNReal.ofReal (excess x) := by
      filter_upwards [boltz_ac.ae_le (hard_ae Λ N)] with x hx
      exact ENNReal.ofReal_le_ofReal (excess_ge_sqrt hN hx)
    have h2 := lintegral_mono_ae h1
    rwa [lintegral_const, measure_univ, mul_one] at h2
  refine ⟨hE1, fun hNk => ?_⟩
  obtain ⟨dc, hdc0, hdc, hlow⟩ := hard_lower hβ hρ hρ0 hN hNk h
  refine ⟨?_, ?_, ?_⟩
  · -- lower bound of order `N T + √N`
    have e1 : √N / (√10 * 4.01e7) = c1 * √N := by rw [hc1]; ring
    rw [e1] at hE1
    by_cases hcase : 2 * β * K * √N ≤ N
    · -- the thermal part dominates
      have hup := hard_upper (u := M * β) (by
        have := mul_le_mul_of_nonneg_right hM1.le hβ0.le
        norm_num at hβ this ⊢; linarith) hρ hρ0 hN hNk h
      have h1 := pow_ratio (N := N) (A := A / M) (C := 2400) (β := β) (L := -1)
        (by positivity) (by norm_num) hβ0 (by
          rw [Real.exp_neg, ← one_div, le_div_iff₀ he]
          have e2 : A / M * Real.exp 1 ^ 2 * 2400 / π * Real.exp 1 =
              A * Real.exp 1 ^ 3 * 2400 / π / M := by ring
          rw [e2, div_le_one (by positivity), hM]; linarith)
      have g0 : (cM ρ k * (2 * 49 ^ 6 * 1.545) * N / (2 * (M * β))) ^ N ≤
          Real.exp (N * (-1 : ℝ)) * ((N.factorial : ℝ) * (π / (Real.exp 1 * 2400 * β)) ^ N) := by
        refine le_trans (le_of_eq ?_) h1
        congr 1; rw [hA]; field_simp
      have h3 := expect_ge hm (hard_nonneg Λ N) hβ0 h0 htop (M := M) (G := N - β * dc) hM1 (by
        refine (mul_le_mul_right (hup.trans (ENNReal.ofReal_le_ofReal g0)) _).trans
          (le_trans (le_of_eq ?_) hlow)
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
        congr 1
        rw [show (N : ℝ) - β * dc + N * -1 = -β * dc by ring]; ring)
      rw [gibbs_eq] at hE1 ⊢
      have h4 : N / (2 * M * β) ≤ (N - β * dc) / ((M - 1) * β) := by
        have h5 : (N : ℝ) / 2 ≤ N - β * dc := by
          have := mul_le_mul_of_nonneg_left hdc hβ0.le
          linarith
        rw [div_le_div_iff₀ (by positivity) (mul_pos (by linarith) hβ0)]
        have h6 : (N : ℝ) * ((M - 1) * β) ≤ N * (M * β) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hβ0.le) hN0.le
        have h7 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 2 * M * β by positivity)
        linarith
      have h3' := (ENNReal.ofReal_le_ofReal h4).trans h3
      set m := min (c1 / (2 * K + 1)) (1 / (4 * M)) with hmd
      have hm0 : 0 < m := lt_min (by positivity) (by positivity)
      rcases le_total (N * (1 / β)) √N with h8 | h8
      · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hE1
        have h9 : m ≤ c1 / 2 := (min_le_left _ _).trans
          (div_le_div_of_nonneg_left hc10.le (by norm_num) (by linarith [hK, hk]))
        calc m * (N * (1 / β) + √N) ≤ m * (2 * √N) :=
              mul_le_mul_of_nonneg_left (by linarith) hm0.le
          _ ≤ c1 / 2 * (2 * √N) := mul_le_mul_of_nonneg_right h9 (by positivity)
          _ = _ := by ring
      · refine le_trans (ENNReal.ofReal_le_ofReal ?_) h3'
        calc m * (N * (1 / β) + √N) ≤ m * (2 * (N * (1 / β))) :=
              mul_le_mul_of_nonneg_left (by linarith) hm0.le
          _ ≤ 1 / (4 * M) * (2 * (N * (1 / β))) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = _ := by field_simp; norm_num
    · -- the surface part dominates
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hE1
      have h1 : N * (1 / β) ≤ 2 * K * √N := by
        rw [mul_one_div, div_le_iff₀ hβ0]; linarith [not_le.mp hcase]
      calc min (c1 / (2 * K + 1)) (1 / (4 * M)) * (N * (1 / β) + √N) ≤
            c1 / (2 * K + 1) * ((2 * K + 1) * √N) :=
            mul_le_mul (min_le_left _ _) (by linarith) (by positivity) (by positivity)
        _ = _ := by field_simp
  · -- upper bound
    refine (hard_expect hβ hρ hρ0 hN hNk h).trans (ENNReal.ofReal_le_ofReal ?_)
    have a1 : 0 ≤ N * (1 / β) := by positivity
    have a2 := mul_le_mul_of_nonneg_right (show cB ρ k ≤ |L| + 7.7 + cB ρ k + 2 * K by
      linarith [abs_nonneg L]) a1
    have a3 := mul_le_mul_of_nonneg_right (show 2 * K ≤ |L| + 7.7 + cB ρ k + 2 * K by
      linarith [abs_nonneg L]) hsN.le
    linarith
  · -- free energy
    set Z := partZ (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)) excess β with hZ
    have hw : gibbsWeight β Λ N Set.univ =
        ENNReal.ofReal (Real.exp (-β * (N * eTri))) * Z := by
      unfold gibbsWeight
      rw [← weight_univ (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)) hm (N * eTri) β]
      congr 2; funext x; unfold excess; congr 3; ring
    have hup := hard_upper (u := β) (by norm_num at hβ ⊢; linarith) hρ hρ0 hN hNk h
    have hexpL : A * Real.exp 1 = Real.exp L := by rw [hL, Real.exp_log (by positivity)]
    have hup' : Z ≤ ENNReal.ofReal ((N.factorial : ℝ) * (Real.exp L / β) ^ N) := by
      refine hup.trans (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_)
        (pow_fact (A := A) hA0 hβ0 hexpL.le)))
      congr 1; rw [hA]; field_simp
    obtain ⟨p1, p2, p3⟩ := log_bounds (N := N) (d := β * dc)
      (x := π / (Real.exp 1 * 2400 * β)) (w := Real.exp L / β) (by positivity) (by positivity)
      (by rw [← neg_mul]; exact hlow) hup'
    set l := Real.log (Z.toReal / N.factorial) with hl
    have e1 : freeHard β Λ N / N - (eTri + 1 / β * Real.log β) =
        -(1 / β) * (l / N + Real.log β) := by
      unfold freeHard
      rw [hw, log_weight p1, ← hl]
      field_simp
      ring
    have b1 : l / N + Real.log β ≤ L := by
      rw [Real.log_div (Real.exp_pos _).ne' hβ0.ne', Real.log_exp] at p3
      have : l / N ≤ L - Real.log β := by rw [div_le_iff₀ hN0]; linarith
      linarith
    have b2 : -7.7 - β * (K / √N) ≤ l / N + Real.log β := by
      have h1 := mul_le_mul_of_nonneg_left (log_lower hβ0) hN0.le
      have h2 : dc / N ≤ K / √N := by
        rw [div_le_div_iff₀ hN0 hsN]
        calc dc * √N ≤ K * √N * √N := mul_le_mul_of_nonneg_right hdc hsN.le
          _ = _ := by rw [mul_assoc, hss]
      have h3 : -(Real.log β + 7.7) - β * (dc / N) ≤ l / N := by
        rw [le_div_iff₀ hN0]
        have e2 : (-(Real.log β + 7.7) - β * (dc / N)) * N =
            N * -(Real.log β + 7.7) - β * dc := by field_simp
        rw [e2]; linarith
      have h4 := mul_le_mul_of_nonneg_left h2 hβ0.le
      linarith
    have hT : 0 < 1 / β := by positivity
    have hS : 0 < 1 / √(N : ℝ) := by positivity
    rw [e1, abs_le]
    have g1 := mul_le_mul_of_nonneg_left b1 hT.le
    have g2 := mul_le_mul_of_nonneg_left b2 hT.le
    have e3 : 1 / β * (-7.7 - β * (K / √N)) = -(7.7 * (1 / β)) - K * (1 / √N) := by field_simp
    rw [e3] at g2
    have g3 := mul_le_mul_of_nonneg_left (le_abs_self L) hT.le
    have c0 : 0 ≤ (7.7 + cB ρ k + 2 * K) * (1 / β) := by positivity
    have c2 : 0 ≤ (|L| + 7.7 + cB ρ k + K) * (1 / √N) := by positivity
    have c3 : 0 ≤ (|L| + cB ρ k + 2 * K) * (1 / β) := by positivity
    have c4 : 0 ≤ K * (1 / √N) := by positivity
    constructor <;> linarith

end LJ.Local
