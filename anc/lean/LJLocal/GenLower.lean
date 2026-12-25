import LJ.Gen.Weight
import LJLocal.GenReg

/-!
# Theorem 1.5 for all exponents
-/

open Filter Topology MeasureTheory Set
open Real (pi_pos)
open scoped Real

namespace LJ.Gen

open LJ
open LJ.Perim (Bs)
open OAI.SharpPlanar (hexNat)

/-! ### Theta functions near zero -/

lemma Th_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 2 ≤ t →
    Th 0 t ≤ C * Real.exp (-(t / 2)) ∧ t * Th 1 t ≤ C * Real.exp (-(t / 2)) := by
  refine ⟨max 1 (Real.exp 1 * Th 0 1), le_max_left _ _, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have h2 : 0 < t / 2 := by linarith
  have a : Th 0 (t / 2) ≤ Real.exp 1 * Th 0 1 * Real.exp (-(t / 2)) := by
    unfold Th
    rw [mul_right_comm, ← Real.exp_add, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun p => ?_) (summable_Th 0 h2) ((summable_Th 0 one_pos).mul_left _)
    have hn := one_le_hexNat p
    rw [pow_zero, one_mul, one_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have b : Real.exp 1 * Th 0 1 * Real.exp (-(t / 2)) ≤
      max 1 (Real.exp 1 * Th 0 1) * Real.exp (-(t / 2)) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  constructor
  · refine le_trans ?_ (a.trans b)
    unfold Th
    refine Summable.tsum_le_tsum (fun p => ?_) (summable_Th 0 ht0) (summable_Th 0 h2)
    have hn := one_le_hexNat p
    rw [pow_zero, one_mul, one_mul]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · refine le_trans ?_ (a.trans b)
    unfold Th
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun p => ?_) ((summable_Th 1 ht0).mul_left _) (summable_Th 0 h2)
    have hn := one_le_hexNat p
    rw [pow_zero, one_mul, pow_one]
    set z := t * (hexNat p.1 : ℝ) with hz
    have hz0 : 0 ≤ z := by positivity
    have h3 : z ≤ Real.exp (z / 2) := by
      have h4 := Real.add_one_le_exp (z / 4)
      have h5 : Real.exp (z / 2) = Real.exp (z / 4) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h5]
      nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ z / 4 + 1) h4 2, sq_nonneg (z / 4 - 1)]
    have e1 : -t * (hexNat p.1 : ℝ) = -(z / 2) + -(z / 2) := by rw [hz]; ring
    have e2 : -(t / 2) * (hexNat p.1 : ℝ) = -(z / 2) := by rw [hz]; ring
    rw [← mul_assoc, ← hz, e1, e2, Real.exp_add, ← mul_assoc]
    refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h3

lemma kappa_one : 1 ≤ kappa := le_trans (by norm_num) kappa_ge

section

variable {N : ℕ} (x : Fin N → Plane)

/-- `F` in terms of the dual theta functions. -/
lemma FX_formula {u : ℝ} (hu : 0 < u) :
    FX (sq aLJ x) u = (Bs (un x) u / kappa - N * (1 + Th 0 (kappa ^ 2 / u))) /
      (2 * Nt (kappa ^ 2 / u)) := by
  classical
  have hk := kappa_pos
  have h1 : (∑ i, ∑ j, Real.exp (-u * ‖un x i - un x j‖ ^ 2)) =
      N + ∑ i, ∑ j ∈ Finset.univ.erase i, Real.exp (-u * sq aLJ x i j) := by
    have h2 : ∀ i, ∑ j, Real.exp (-u * ‖un x i - un x j‖ ^ 2) =
        1 + ∑ j ∈ Finset.univ.erase i, Real.exp (-u * sq aLJ x i j) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, norm_zero]
      simp only [norm_un]
      norm_num
    simp only [h2]
    rw [Finset.sum_add_distrib]
    simp
  have h3 := Th0_dual hu
  have hM := Mt_dual hu
  have hNt : Nt (kappa ^ 2 / u) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hM
    exact (Mt_pos hu).ne' hM
  unfold FX Bs
  rw [h1, hM]
  have h4 : Th 0 u = kappa / u * (1 + Th 0 (kappa ^ 2 / u)) - 1 := by linarith
  rw [h4]
  field_simp
  ring

lemma Bs_nonneg (y : Fin N → Plane) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Bs y u :=
  mul_nonneg hu (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

lemma Bs_le (y : Fin N → Plane) {u : ℝ} (hu : 0 ≤ u) : Bs y u ≤ u * (N : ℝ) ^ 2 := by
  unfold Bs
  refine mul_le_mul_of_nonneg_left ?_ hu
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∑ j, Real.exp (-u * ‖y i - y j‖ ^ 2) ≤ N := by
    intro i _
    refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => Real.exp_le_one_iff.mpr ?_).trans (by simp)
    nlinarith [sq_nonneg ‖y i - y j‖]
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Comparison of `F` with `B`, both sides. -/
lemma FX_near {C : ℝ} (hC : ∀ t : ℝ, 2 ≤ t →
    Th 0 t ≤ C * Real.exp (-(t / 2)) ∧ t * Th 1 t ≤ C * Real.exp (-(t / 2)))
    {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (h2 : 2 ≤ kappa ^ 2 / u)
    (h3 : C * Real.exp (-(kappa ^ 2 / u / 2)) ≤ 1 / 2)
    (h4 : (N : ℝ) ^ 2 * (C * Real.exp (-(kappa ^ 2 / u / 2))) ≤ C) (hN : 1 ≤ N) :
    FX (sq aLJ x) u ≤ (Bs (un x) u / kappa - N) / 2 + C ∧
      (Bs (un x) u / kappa - N) / 2 - 2 * C ≤ FX (sq aLJ x) u := by
  have hk := kappa_pos
  have hk1 := kappa_one
  obtain ⟨a1, a2⟩ := hC _ h2
  have b1 := Th_pos 0 (by linarith : 0 < kappa ^ 2 / u)
  have b2 : 0 < kappa ^ 2 / u * Th 1 (kappa ^ 2 / u) :=
    mul_pos (by linarith) (Th_pos 1 (by linarith : 0 < kappa ^ 2 / u))
  rw [FX_formula x hu]
  set b := Bs (un x) u / kappa with hb
  have hb0 : 0 ≤ b := div_nonneg (Bs_nonneg _ hu.le) hk.le
  have hbN : b ≤ (N : ℝ) ^ 2 := by
    rw [hb, div_le_iff₀ hk]
    refine (Bs_le _ hu.le).trans ?_
    have h5 : u * (N : ℝ) ^ 2 ≤ 1 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hu1 (sq_nonneg _)
    nlinarith [sq_nonneg (N : ℝ)]
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  unfold Nt
  set θ := Th 0 (kappa ^ 2 / u) with hθ
  set η := kappa ^ 2 / u * Th 1 (kappa ^ 2 / u) with hη
  set q := C * Real.exp (-(kappa ^ 2 / u / 2)) with hq
  have hD : 1 ≤ 2 * (1 + θ - η) := by linarith
  have e1 : ∀ w : ℝ, 0 ≤ w → w ≤ (N : ℝ) ^ 2 → ∀ z, 0 ≤ z → z ≤ q → w * z ≤ C := by
    intro w hw hw2 z hz hz2
    exact (mul_le_mul hw2 hz2 hz (sq_nonneg _)).trans h4
  have c1 := e1 b hb0 hbN η b2.le a2
  have c2 := e1 b hb0 hbN θ b1.le a1
  have c3 := e1 N hN0 hNN η b2.le a2
  have d1 : 0 ≤ b * η := by positivity
  have d2 : 0 ≤ b * θ := by positivity
  have d3 : 0 ≤ N * η := by positivity
  have hC0 : 0 ≤ C := d1.trans c1
  constructor
  · rw [div_le_iff₀ (by linarith)]
    nlinarith
  · rw [le_div_iff₀ (by linarith)]
    nlinarith

/-- An upper bound for small `u`. -/
lemma FX_small {u : ℝ} (hu : 0 < u) (h : 1 / 2 ≤ Nt (kappa ^ 2 / u)) :
    FX (sq aLJ x) u ≤ u * (N : ℝ) ^ 2 - N / 2 := by
  have hk := kappa_pos
  have hk1 := kappa_one
  have ht : 0 < kappa ^ 2 / u := by positivity
  rw [FX_formula x hu]
  have b2 : 0 < kappa ^ 2 / u * Th 1 (kappa ^ 2 / u) := mul_pos ht (Th_pos 1 ht)
  have hb0 : 0 ≤ Bs (un x) u / kappa := div_nonneg (Bs_nonneg _ hu.le) hk.le
  have hbN : Bs (un x) u / kappa ≤ u * (N : ℝ) ^ 2 := by
    rw [div_le_iff₀ hk]
    refine (Bs_le _ hu.le).trans ?_
    exact le_mul_of_one_le_right (by positivity) hk1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h1 : Nt (kappa ^ 2 / u) ≤ 1 + Th 0 (kappa ^ 2 / u) := by unfold Nt; linarith
  set D := Nt (kappa ^ 2 / u) with hD
  set θ := Th 0 (kappa ^ 2 / u) with hθ
  rw [div_le_iff₀ (by linarith)]
  have h2 : N * D ≤ N * (1 + θ) := mul_le_mul_of_nonneg_left h1 hN0
  have h3 : 0 ≤ u * (N : ℝ) ^ 2 := by positivity
  nlinarith

end

/-- `F` exceeds its limit `-N/2` at `0` by a multiple of `N`. -/
lemma FX_low : ∃ u₁ : ℝ, 0 < u₁ ∧ ∀ u : ℝ, 0 < u → u ≤ u₁ → 1 / 2 ≤ Nt (kappa ^ 2 / u) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (x : Fin N → Plane), (c - 1 / 2) * N ≤ FX (sq aLJ x) u := by
  obtain ⟨C, hC1, hC⟩ := Th_bound
  have hk := kappa_pos
  have hk1 := kappa_one
  refine ⟨kappa ^ 2 / (32 * C), by positivity, fun u hu hu1 => ?_⟩
  set t := kappa ^ 2 / u with ht
  have htC : 32 * C ≤ t := by
    rw [ht, le_div_iff₀ hu]
    rw [le_div_iff₀ (by positivity)] at hu1
    linarith
  have ht2 : 2 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  obtain ⟨a1, a2⟩ := hC t ht2
  have h1 : t * Real.exp (-(t / 2)) ≤ 16 / t := by
    have h4 := Real.add_one_le_exp (t / 4)
    have h5 : Real.exp (t / 2) = Real.exp (t / 4) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h6 : t ^ 2 / 16 ≤ Real.exp (t / 2) := by
      rw [h5]
      nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ t / 4 + 1) h4 2]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) ht0]
    nlinarith
  have h2 : t * (t * Th 1 t) ≤ 1 / 2 := by
    have h3 := mul_le_mul_of_nonneg_left a2 ht0.le
    have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ C)
    have h5 : C * (16 / t) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ ht0]; linarith
    linarith
  have hT := Th_pos 1 ht0
  have h3 : t * Th 1 t ≤ 1 / 2 := by nlinarith [mul_pos ht0 hT]
  have hθ := Th_pos 0 ht0
  have hNt : 1 / 2 ≤ Nt t := by unfold Nt; linarith
  refine ⟨hNt, ?_⟩
  have hM := Mt_pos hu
  have e1 : Mt u - Th 0 u = 1 - kappa / u * (t * Th 1 t) := by
    have h5 := Th0_dual hu
    have h6 := Mt_dual hu
    rw [← ht] at h5 h6
    unfold Nt at h6
    rw [h6]; linear_combination -h5
  have h7 : kappa / u * (t * Th 1 t) ≤ 1 / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (mul_pos ht0 hT).le) h2
    rw [ht]
    refine div_le_div_of_nonneg_right ?_ hu.le
    nlinarith
  refine ⟨(1 / 2) / (2 * Mt u), by positivity, fun N x => ?_⟩
  have h8 : 0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, Real.exp (-u * sq aLJ x i j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  unfold FX
  have e2 : ((1 / 2) / (2 * Mt u) - 1 / 2) * (N : ℝ) = N * (1 / 2 - Mt u) / 2 / Mt u := by
    field_simp
  rw [e2]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by norm_num)) hM.le
  have h9 : N * (1 / 2 - Mt u) ≤ N * (-Th 0 u) := mul_le_mul_of_nonneg_left (by linarith) hN0
  linarith

/-- The size of the density near zero. -/
lemma om_small (L : PowPair) : ∃ c u₁ : ℝ, 0 < c ∧ 0 < u₁ ∧
    ∀ u, 0 < u → u ≤ u₁ → c * u ^ (L.q - 2) ≤ -L.om u := by
  obtain ⟨u₂, hu₂, h₂⟩ := FX_low
  have hA := L.cA
  have hB := L.cB
  have hk := kappa_pos
  have hd : 0 < L.p - L.q := sub_pos.mpr L.hpq
  set k := L.B / Real.Gamma L.q / (L.A / Real.Gamma L.p) with hkd
  have hk0 : 0 < k := div_pos hB hA
  set w := (k / 2) ^ (1 / (L.p - L.q)) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos (by positivity) _
  have hwk : w ^ (L.p - L.q) = k / 2 := by
    rw [hw, ← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hd.ne', Real.rpow_one]
  refine ⟨L.A / Real.Gamma L.p * (k / 2) * (kappa / 2), min w u₂, by positivity, lt_min hw0 hu₂,
    fun u hu hu1 => ?_⟩
  have e : L.rho u = L.A / Real.Gamma L.p * u ^ (L.q - 1) * (u ^ (L.p - L.q) - k) := by
    have h1 : u ^ (L.p - 1) = u ^ (L.q - 1) * u ^ (L.p - L.q) := by
      rw [← Real.rpow_add hu]; congr 1; ring
    have h2 : L.A / Real.Gamma L.p * k = L.B / Real.Gamma L.q := by
      rw [hkd, mul_div_cancel₀ _ hA.ne']
    unfold PowPair.rho
    rw [h1, ← h2]; ring
  have h3 : u ^ (L.p - L.q) ≤ k / 2 := by
    rw [← hwk]; exact Real.rpow_le_rpow hu.le (hu1.trans (min_le_left _ _)) hd.le
  have h4 := (h₂ u hu (hu1.trans (min_le_right _ _))).1
  have h5 : kappa / 2 * u⁻¹ ≤ Mt u := by
    rw [Mt_dual hu]
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ kappa / u by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hU : 0 < u ^ (L.q - 1) := Real.rpow_pos_of_pos hu _
  have h6 : L.A / Real.Gamma L.p * u ^ (L.q - 1) * (k / 2) ≤ -L.rho u := by
    rw [e, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h7 : u ^ (L.q - 2) = u ^ (L.q - 1) * u⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hu]; congr 1; ring
  have h8 := mul_le_mul h6 h5 (by positivity) (le_trans (by positivity) h6)
  unfold PowPair.om
  rw [← neg_mul]
  refine le_trans (le_of_eq ?_) h8
  rw [h7]; ring

/-- The common part of the lower bounds: a bound for `F(u₀) - F(u)` on an interval near zero gives
a bound for the excess. -/
lemma exc_ge_int (L : PowPair) {N : ℕ} {x : Fin N → Plane} (hx : Function.Injective x) {u₀ : ℝ}
    (hu₀ : 0 < u₀) (hneg : ∀ u, 0 < u → u < u₀ → L.rho u < 0) (hpos : ∀ u, u₀ < u → 0 < L.rho u)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (g : ℝ → ℝ) (hg : IntervalIntegrable g volume α β)
    (h : ∀ u ∈ Ioo α β, g u ≤ L.om u * (FX (sq aLJ x) u - FX (sq aLJ x) u₀)) :
    ∫ u in α..β, g u ≤ L.exc (sq aLJ x) := by
  have hs := sq_pos aLJ_pos hx
  have h0 := dphi_nonneg aLJ_pos x
  have hS : Ioo α β ⊆ Ioi 0 := fun u hu => lt_of_le_of_lt hα hu.1
  refine le_trans ?_ (exc_ge_set h0 L hs hu₀ hneg hpos hS)
  rw [intervalIntegral.integral_of_le hαβ, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_mono_on ?_ ((exc_eq L hs u₀).1.mono_set hS) measurableSet_Ioo h
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ).mp hg).mono_set Ioo_subset_Ioc_self

/-- The case `2 < n < 3`. -/
theorem lower_lt (L : PowPair) (hq : L.q < 3 / 2) : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ x : Fin N → Plane, Function.Injective x → c * (N : ℝ) ^ (2 - L.q) ≤ L.exc (sq aLJ x) := by
  obtain ⟨u₀, hu₀, hneg, hpos⟩ := L.rho_sign
  obtain ⟨u₁, hu₁, h₁⟩ := FX_low
  obtain ⟨c₂, u₂, hc₂, hu₂, h₂⟩ := om_small L
  have hq1 := L.hq
  set u₃ := min u₀ u₁ with hu₃
  have hu₃0 : 0 < u₃ := lt_min hu₀ hu₁
  obtain ⟨-, c₃, hc₃, h₃⟩ := h₁ u₃ hu₃0 (min_le_right _ _)
  set w := min (c₃ / 2) (min u₃ u₂) with hw
  have hw0 : 0 < w := lt_min (by positivity) (lt_min hu₃0 hu₂)
  refine ⟨c₂ * (c₃ / 2) * (w ^ (L.q - 1) / (L.q - 1)), by
    have : 0 < L.q - 1 := by linarith
    positivity, fun N hN x hx => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hwN : w / N ≤ w := div_le_self hw0.le hN1
  have hI : IntervalIntegrable (fun u : ℝ => c₂ * u ^ (L.q - 2) * (c₃ / 2 * N)) volume 0 (w / N) :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _).mul_const _
  have hmain := exc_ge_int L hx hu₀ hneg hpos le_rfl (by positivity : 0 ≤ w / N) _ hI (by
    rintro u ⟨hu0, hu1⟩
    have huw : u ≤ w := hu1.le.trans hwN
    have a1 := h₂ u hu0 (huw.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have huu : u ≤ u₃ := huw.trans ((min_le_right _ _).trans (min_le_left _ _))
    have a2 := FX_small x hu0 (h₁ u hu0 (huu.trans (min_le_right _ _))).1
    have a3 := h₃ N x
    have a4 := FX_mono (dphi_nonneg aLJ_pos x) hu₃0 (min_le_left u₀ u₁)
    have a5 : u * (N : ℝ) ^ 2 ≤ c₃ / 2 * N := by
      have : u * N ≤ c₃ / 2 := by
        rw [lt_div_iff₀ hN0] at hu1
        exact hu1.le.trans (min_le_left _ _)
      nlinarith
    have a6 : c₃ / 2 * N ≤ FX (sq aLJ x) u₀ - FX (sq aLJ x) u := by linarith
    have a7 := mul_le_mul a1 a6 (by positivity) (le_trans (by positivity) a1)
    linarith)
  refine le_trans (le_of_eq ?_) hmain
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), show L.q - 2 + 1 = L.q - 1 by ring,
    Real.zero_rpow (by linarith : L.q - 1 ≠ 0), sub_zero, Real.div_rpow hw0.le hN0.le]
  have e : (N : ℝ) ^ (2 - L.q) = N / N ^ (L.q - 1) := by
    rw [show 2 - L.q = 1 - (L.q - 1) by ring, Real.rpow_sub hN0, Real.rpow_one]
  rw [e]
  have := (Real.rpow_pos_of_pos hN0 (L.q - 1)).ne'
  field_simp

end LJ.Gen
