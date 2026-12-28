import LJExp.Comparison.Charges
import LJExp.Comparison.Low

/-!
# Choosing the comparison crystal by particle number

For a fixed low-energy particle count choose the spacing so that its
density times the padded area equals the count. Thus the term linear in
the occupied area has the desired sign for any nonnegative stress.
The choice is made before any labelling and does not use a derivative
of the nonlinear reference free energy.
-/

open Set
noncomputable section
namespace LJ.Exp.Comparison
open LJ LJ.Local LJ.LowStatement Reference

variable {m n L t s μ₁ μ₂ β A d : ℝ} {N : ℕ} {x : Fin N → Plane}

def area (m n L : ℝ) := (L + collar m n) ^ 2
def densityBox (m n L : ℝ) (N : ℕ) := N / area m n L

lemma area_pos (hL : 0 ≤ L) (m n : ℝ) : 0 < area m n L :=
  sq_pos_of_pos (add_pos_of_nonneg_of_pos hL (collar_pos m n))

lemma area_lower (hL : 0 ≤ L) (m n : ℝ) : L^2 ≤ area m n L :=
  pow_le_pow_left₀ hL (le_add_of_nonneg_right (collar_pos _ _).le) 2

lemma static_nonneg (hn : 2 < n) (hm : n < m) (ht : 1 < t) (hL : 0 ≤ L)
    (hi : Function.Injective x) (hx : ∀ i, x i ∈ squareBox L) :
    0 ≤ cost m n t L x := by
  obtain ⟨_,_,h⟩ := charge_uniform hn hm
  exact (h hL ht hi hx).1

lemma cost_difference (hn : 2 < n) (hm : n < m) (ht : 1 < t) (hs : 1 < s)
    (hL : 0 ≤ L) (x : Fin N → Plane) :
    cost m n s L x ≤ cost m n t L x +
      (muT m n s - muT m n t) * ((rT m n s - densityBox m n L N) * area m n L) := by
  rw [sub_mul (rT m n s), densityBox, div_mul_cancel₀ _ (area_pos hL m n).ne']
  unfold cost area
  linarith only [mul_le_mul_of_nonneg_right (crystal_support hn hm hs.le ht.le)
    (sq_nonneg (L + collar m n))]

lemma minimizes (hn : 2 < n) (hm : n < m) (ht : 1 < t) (hs : 1 < s)
    (hL : 0 ≤ L) (h : rT m n s = densityBox m n L N) (x : Fin N → Plane) :
    cost m n s L x ≤ cost m n t L x := by
  simpa only [h, sub_self, zero_mul, mul_zero, add_zero] using cost_difference hn hm ht hs hL x

lemma density_close (hn : 2 < n) (hm : n < m) (ht : 1 < t) (hL : 0 ≤ L)
    (hi : Function.Injective x) (hx : ∀ i, x i ∈ squareBox L)
    (hd : 0 < d) (hd' : Gen.e m n < muT m n t - d) :
    d * (|densityBox m n L N - rT m n t| - d / modulus m n) * area m n L ≤ cost m n t L x := by
  obtain ⟨u, ⟨hu,hu'⟩, -⟩ := exists_unique_t hn hm hd'
  obtain ⟨v, ⟨hv,hv'⟩, -⟩ := exists_unique_t hn hm
    (show Gen.e m n < muT m n t + d by linarith)
  have h₀ := (area_pos hL m n).le
  have h₁ := modulus_pos hn hm
  rcases le_total (densityBox m n L N) (rT m n t) with h | h
  · have h₂ := (static_nonneg hn hm hu hL hi hx).trans (cost_difference hn hm ht hu hL x)
    have h₃ : rT m n t - rT m n u ≤ d / modulus m n := by
      rw [le_div_iff₀ h₁, mul_comm]
      exact (mu_rate hn hm hu.le (Rescale.mu_strict hn hm hu ht (by linarith))).trans (by linarith)
    rw [hu'] at h₂
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [h₂, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hd.le) h₀]
  · have h₂ := (static_nonneg hn hm hv hL hi hx).trans (cost_difference hn hm ht hv hL x)
    have h₃ : rT m n v - rT m n t ≤ d / modulus m n := by
      rw [le_div_iff₀ h₁, mul_comm]
      exact (mu_rate hn hm ht.le (Rescale.mu_strict hn hm ht hv (by linarith))).trans (by linarith)
    rw [hv'] at h₂
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [h₂, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hd.le) h₀]

theorem uniform_close (hn : 2 < n) (hm : n < m) (hμ : Gen.e m n < μ₁)
    (hA : 0 < A) {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ {β L t : ℝ}, b ≤ β → 0 ≤ L → 1 < t → μ₁ ≤ muT m n t →
    ∀ {N : ℕ} {x : Fin N → Plane}, Function.Injective x → (∀ i, x i ∈ squareBox L) →
      β * cost m n t L x ≤ A * L^2 → |densityBox m n L N - rT m n t| ≤ ε := by
  let d := min ((μ₁ - Gen.e m n)/2) (ε/2 * modulus m n)
  have hp := modulus_pos hn hm
  have hd : 0 < d := lt_min (half_pos (sub_pos.mpr hμ)) (mul_pos (half_pos he) hp)
  have h₁ : d ≤ (μ₁ - Gen.e m n)/2 := min_le_left _ _
  have h₂ : d / modulus m n ≤ ε/2 := (div_le_iff₀ hp).mpr (min_le_right _ _)
  refine ⟨max 1 (A / (d * (ε/2))), le_max_left _ _, ?_⟩
  intro β L t hβ hL ht hi N x hx hbox hcost
  have hb := zero_lt_one.trans_le ((le_max_left _ _).trans hβ)
  have h₃ := (div_le_iff₀ (show 0 < d * (ε/2) by positivity)).mp ((le_max_right _ _).trans hβ)
  have h₄ := density_close hn hm ht hL hx hbox hd (by linarith)
  have h₅ := (mul_le_mul_of_nonneg_left h₄ hb.le).trans
    (hcost.trans ((mul_le_mul_of_nonneg_left (area_lower hL m n) hA.le).trans
      (mul_le_mul_of_nonneg_right h₃ (area_pos hL m n).le)))
  have h₆ := le_of_mul_le_mul_left (by
    change β * d * area m n L * (|densityBox m n L N - rT m n t| - d / modulus m n) ≤
      β * d * area m n L * (ε / 2)
    linarith only [h₅]) (mul_pos (mul_pos hb hd) (area_pos hL m n))
  linarith

lemma rho_strict (hn : 2 < n) (hm : n < m) (hs : 0 < s) (hst : s < t) :
    rT m n s < rT m n t := by
  rw [rT_eq hs, rT_eq (hs.trans hst)]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hs.le hst (by positivity))
    (rT_pos hn hm one_pos)

theorem match_density (hn : 2 < n) (hm : n < m) (hμ : Gen.e m n < μ₁)
    (hi : μ₁ ≤ μ₂) {tp : ℝ} (htp : 1 < tp) (hμ' : μ₂ < muT m n tp) (hA : 0 < A) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ {β L t : ℝ}, b ≤ β → 0 ≤ L → 1 < t → muT m n t ∈ Icc μ₁ μ₂ →
    ∀ {N : ℕ} {x : Fin N → Plane}, Function.Injective x → (∀ i, x i ∈ squareBox L) →
      β * cost m n t L x ≤ A * L^2 →
      ∃ s ∈ Ioo 1 tp, rT m n s = densityBox m n L N := by
  obtain ⟨u,⟨hu,hu'⟩,-⟩ := exists_unique_t hn hm hμ
  obtain ⟨v,⟨hv,hv'⟩,-⟩ := exists_unique_t hn hm (hμ.trans_le hi)
  have hv₁ : v < tp := lt_of_le_of_ne (Rescale.mu_strict hn hm hv htp (hv'.le.trans hμ'.le))
    (fun e => hμ'.ne (hv'.symm.trans (congrArg (muT m n) e)))
  have hu₂ := rho_strict hn hm one_pos hu
  have hv₂ := rho_strict hn hm (zero_lt_one.trans hv) hv₁
  obtain ⟨b,hb,h⟩ := uniform_close hn hm hμ hA
    (half_pos (lt_min (sub_pos.mpr hu₂) (sub_pos.mpr hv₂)))
  refine ⟨b,hb,?_⟩
  intro β L t hβ hL ht hI N x hx hbox hcost
  have h₁ := h hβ hL ht hI.1 hx hbox hcost
  have h₂ := rho_mono hn hm (zero_lt_one.trans hu)
    (Rescale.mu_strict hn hm hu ht (hu'.le.trans hI.1))
  have h₃ := rho_mono hn hm (zero_lt_one.trans ht)
    (Rescale.mu_strict hn hm ht hv (hI.2.trans hv'.ge))
  rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)] at h₁
  obtain ⟨h₄,h₅⟩ := le_min_iff.mp h₁
  have hr : densityBox m n L N ∈ Ioo (rT m n 1) (rT m n tp) :=
    ⟨by linarith [(abs_le.mp h₄).1], by linarith [(abs_le.mp h₅).2]⟩
  have hc : ContinuousOn (rT m n) (Icc 1 tp) := by
    have h' : ContinuousOn (fun z : ℝ => rT m n 1 * z ^ (2 / n)) (Icc 1 tp) := fun z hz =>
      ((continuousAt_id.rpow_const (Or.inl (show z ≠ 0 by linarith [hz.1]))).const_mul
        (rT m n 1)).continuousWithinAt
    exact h'.congr fun z hz => rT_eq (by linarith [hz.1])
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc htp.le hc (Ioo_subset_Icc_self hr)
  refine ⟨s,⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩,he⟩
  · rintro rfl; exact hr.1.ne he
  · rintro rfl; exact hr.2.ne he.symm

end LJ.Exp.Comparison
