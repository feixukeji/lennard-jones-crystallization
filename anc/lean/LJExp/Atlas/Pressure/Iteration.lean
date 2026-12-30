import LJExp.Atlas.Pressure.Smoothing

/-! # Absorbing the gradient on the enlarged square

The induction variable counts how many strips of width `8*K` are available.
Using all translated tiles avoids divisibility restrictions on either side.
-/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation
open LJ.Low (Site)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → Site → Plane}
  {A L d K N₀ : ℕ} {B C P : ℝ}

lemma G_meas (hm : ∀ i, Measurable (fun x => W x i)) (s : Finset Site) :
    Measurable (fun x => G s (W x)) := by
  unfold G gRow
  fun_prop

lemma sq_meas (hm : ∀ i, Measurable (fun x => W x i)) (s : Finset Site) :
    Measurable (fun x => sq s (W x)) := by
  unfold sq
  fun_prop

private lemma step_arith {L d j K : ℝ} (hL : d ≤ L) (hd : 0 < d)
    (hj : 0 < j) (hj' : d ≤ 3*j) (hK : 1 ≤ K)
    (hB : 0 < B) (hC : 0 < C) (hP : 0 < P)
    (h₁ : 1296*B ≤ K^2) (h₂ : 2*B*(1+18*C) ≤ P) :
    B*L^2/(K*d)^2 + B/(K*d)^2 *
      (8*d^2*(P*L^4/j^4) + 2*(9*C*L^4/d^2)) ≤ P*L^4/d^4 := by
  have hk : 0 < K := one_pos.trans_le hK
  have hl := hd.trans_le hL
  have a : B*L^2/(K*d)^2 ≤ B*L^4/d^4 := by
    have hd' : d ≤ K*L := hL.trans (le_mul_of_one_le_left hl.le hK)
    field_simp
    nlinarith only [pow_le_pow_left₀ hd.le hd' 2]
  have b : B/(K*d)^2 * (8*d^2*(P*L^4/j^4)) ≤ P/2*L^4/d^4 := by
    have he : 16*B*d^4 ≤ K^2*j^4 := by
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hj' 4) hB.le,
        mul_le_mul_of_nonneg_right h₁ (pow_nonneg hj.le 4)]
    field_simp
    linarith only [he]
  have c : B/(K*d)^2 * (2*(9*C*L^4/d^2)) ≤ 18*B*C*L^4/d^4 := by
    field_simp
    nlinarith only [hK]
  have he := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ L^4/d^4 by positivity)
  rw [mul_add]
  simp only [div_eq_mul_inv] at a b c he ⊢
  linarith only [a,b,c,he]

set_option maxHeartbeats 600000 in
theorem gradient_induction (hL : 1 ≤ L) (hK : 2 ≤ K) (hk : N₀ ≤ K)
    (hB : 0 < B) (hC : 0 < C) (hP : C ≤ P)
    (h₁ : 1296*B ≤ (K:ℝ)^2) (h₂ : 2*B*(1+18*C) ≤ P)
    (hm : ∀ i, Measurable (fun x => W x i))
    (hbase : Mean μ (fun x => G (Gap.box L) (W x)) (C*(L:ℝ)^4))
    (hv : ∀ o d, 1 ≤ d → tile o d ⊆ Gap.box L →
      Mean μ (fun x => ‖av (tile o d) (W x)-av (Gap.box L) (W x)‖^2)
        (C*(L:ℝ)^2/(d:ℝ)^2))
    (hi : ∀ A N, 1 ≤ N → N₀ ≤ N → L ≤ 4*A → A+1+2*N ≤ L →
      ∃ H, Mean μ H (B*(L:ℝ)^2/(N:ℝ)^2) ∧
        ∀ x, G (Gap.box A) (W x) ≤ H x + B/(N:ℝ)^2 * fluct (A+1+2*N) L (W x))
    (hd : 1 ≤ d) (hA : L ≤ 4*A) (ha : A+8*K*d ≤ L) :
    Mean μ (fun x => G (Gap.box A) (W x)) (P*(L:ℝ)^4/(d:ℝ)^4) := by
  induction d using Nat.strong_induction_on generalizing A with
  | h d ih =>
    by_cases h : d = 1
    · subst d
      refine (mean_le hbase (G_meas hm _).aestronglyMeasurable (fun _ => G_nn _ _)
        (fun x => G_mono (mono_box (by omega : A ≤ L)) (W x))).mono ?_
      simpa using mul_le_mul_of_nonneg_right hP (show 0 ≤ (L:ℝ)^4 by positivity)
    let N := K*d
    let U := A+1+2*N
    have hdN : 2*d ≤ N := Nat.mul_le_mul_right _ hK
    have hKN : K ≤ N := Nat.le_mul_of_pos_right _ hd
    have hN : 1 ≤ N := by omega
    have h' : A+8*N ≤ L := by rw [← mul_assoc]; exact ha
    have hd' : 1 ≤ d/2 := by omega
    have he : 2*(K*(d/2)) ≤ N := by
      rw [mul_left_comm]; exact Nat.mul_le_mul_left K (by omega)
    have hu : U+d+d+8*K*(d/2) ≤ L := by rw [mul_assoc 8]; unfold U; omega
    obtain ⟨H,hH,hstep⟩ := hi A N hN (hk.trans hKN) hA (by omega)
    have hg := ih (d/2) (by omega) hd' (A := U+d+d) (by unfold U; omega) hu
    have hm' := mean_smooth (U := U) hL hd (by omega) hC hv
    have hp := hH.add (((hg.mul (by positivity : 0 ≤ 8*(d:ℝ)^2)).add
      (hm'.mul (by norm_num : (0:ℝ) ≤ 2))).mul (by positivity : 0 ≤ B/(N:ℝ)^2))
    refine (mean_le hp (G_meas hm _).aestronglyMeasurable (fun _ => G_nn _ _)
      (fun x => (hstep x).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (smooth_fluct (W x) U L hd) (by positivity))))).mono ?_
    unfold N
    rw [Nat.cast_mul]
    exact step_arith (by exact_mod_cast (show d ≤ L by omega)) (by positivity)
      (by positivity) (by exact_mod_cast (show d ≤ 3*(d/2) by omega))
      (by exact_mod_cast (show 1 ≤ K by omega)) hB hC (hC.trans_le hP) h₁ h₂

theorem gradient_bound (N₀ : ℕ) (hB : 0 < B) (hC : 0 < C) :
    ∃ P : ℝ, 0 < P ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      {W : Ω → Site → Plane} {L : ℕ}, 1 ≤ L →
      (∀ i, Measurable (fun x => W x i)) →
      Mean μ (fun x => G (Gap.box L) (W x)) (C*(L:ℝ)^4) →
      (∀ o d, 1 ≤ d → tile o d ⊆ Gap.box L →
        Mean μ (fun x => ‖av (tile o d) (W x)-av (Gap.box L) (W x)‖^2)
          (C*(L:ℝ)^2/(d:ℝ)^2)) →
      (∀ A N, 1 ≤ N → N₀ ≤ N → L ≤ 4*A → A+1+2*N ≤ L →
        ∃ H, Mean μ H (B*(L:ℝ)^2/(N:ℝ)^2) ∧
          ∀ x, G (Gap.box A) (W x) ≤ H x + B/(N:ℝ)^2 * fluct (A+1+2*N) L (W x)) →
      Mean μ (fun x => G (Gap.box (L/2)) (W x)) P := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1296*B)
  let K := k+N₀+2
  let P := C+2*B*(1+18*C)
  have hK : 1 ≤ K := by unfold K; omega
  have hk' : N₀ ≤ K := by unfold K; omega
  have hP : C ≤ P := le_add_of_nonneg_right (by positivity)
  have h₁ : 1296*B ≤ (K:ℝ)^2 := by
    have ha : (1:ℝ) ≤ K := by exact_mod_cast hK
    have hb : (k:ℝ) ≤ K := by exact_mod_cast (show k ≤ K by unfold K; omega)
    nlinarith
  have h₂ : 2*B*(1+18*C) ≤ P := le_add_of_nonneg_left hC.le
  have hp := hC.trans_le hP
  refine ⟨P*(32*(K:ℝ))^4,by positivity,?_⟩
  intro Ω inst μ W L hL hm hbase hv hi
  by_cases h : L < 16*K
  · refine (mean_le hbase (G_meas hm _).aestronglyMeasurable (fun _ => G_nn _ _)
      (fun x => G_mono (mono_box (by omega : L/2 ≤ L)) (W x))).mono ?_
    exact mul_le_mul hP (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (show L ≤ 32*K by omega)) 4) (by positivity) hp.le
  let d := L/(16*K)
  have hd : 1 ≤ d := (Nat.one_le_div_iff (by positivity)).mpr (le_of_not_gt h)
  have ha : L/2 + 8*K*d ≤ L := by
    have hy : 16*K*d ≤ L := Nat.mul_div_le L (16*K)
    rw [mul_assoc 16] at hy
    rw [mul_assoc 8]; omega
  have he : L ≤ 32*K*d := by
    have hy : L < (d+1)*(16*K) := Nat.lt_div_mul_add (by positivity : 0 < 16*K)
      |>.trans_le (by unfold d; rw [add_mul,one_mul])
    have hkd : K ≤ K*d := Nat.le_mul_of_pos_right _ hd
    rw [add_mul,one_mul,mul_comm d, mul_assoc 16] at hy
    rw [mul_assoc 32]; omega
  refine (gradient_induction hL (show 2 ≤ K by unfold K; omega) hk' hB hC hP h₁ h₂ hm hbase hv hi hd
    (by omega) ha).mono ?_
  rw [div_le_iff₀ (by positivity),mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast he) _) hp.le

end LJ.Exp.Atlas.Pressure
