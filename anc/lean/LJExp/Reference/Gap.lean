import LJExp.DensityRate

/-!
# The zero-temperature gap in density coordinates

Compare first with the crystal halfway between the two densities. Its
support inequality gives a quadratic loss without differentiating the
maximised pressure. Below the ground-state density use the energy per
particle bound and the fixed distance of the chemical potential from `e`.
-/

open Set
noncomputable section
namespace LJ.Exp.Reference
open LJ

variable {m n μ₁ s t : ℝ}

lemma rho_mono (hn : 2 < n) (hm : n < m) (hs : 0 < s) (hst : s ≤ t) :
    rT m n s ≤ rT m n t := by
  rw [rT_eq hs, rT_eq (hs.trans_le hst)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hst (by positivity))
    (rT_pos hn hm one_pos).le

lemma rho_mid (hn : 2 < n) (hm : n < m) (hs : 1 ≤ s) (hst : s ≤ t) :
    ∃ x ∈ Icc s t, rT m n x = (rT m n s + rT m n t) / 2 := by
  have hc : ContinuousOn (rT m n) (Icc s t) := by
    have h : ContinuousOn (fun x : ℝ => rT m n 1 * x ^ (2 / n)) (Icc s t) := fun x hx =>
      ((continuousAt_id.rpow_const (Or.inl (show x ≠ 0 by linarith [hx.1]))).const_mul
        (rT m n 1)).continuousWithinAt
    exact h.congr fun x hx => rT_eq (by linarith [hx.1])
  have hr := rho_mono hn hm (zero_lt_one.trans_le hs) hst
  exact intermediate_value_Icc hst hc ⟨by linarith, by linarith⟩

def modulus (m n : ℝ) := |Gen.e m n| * (m / 2) / rT m n 1

lemma modulus_pos (hn : 2 < n) (hm : n < m) : 0 < modulus m n :=
  div_pos (mul_pos (abs_e hn hm).2 (by linarith)) (rT_pos hn hm one_pos)

lemma mu_rate (hn : 2 < n) (hm : n < m) (hs : 1 ≤ s) (hst : s ≤ t) :
    modulus m n * (rT m n t - rT m n s) ≤ muT m n t - muT m n s := by
  refine le_trans (mul_le_mul_of_nonneg_left (rT_rate hn hm hs hst)
    (modulus_pos hn hm).le) ?_
  rw [modulus, ← mul_assoc, div_mul_cancel₀ _ (rT_pos hn hm one_pos).ne']
  exact muT_rate hn hm hs hst

lemma mid_support (hn : 2 < n) (hm : n < m) (hs : 1 ≤ s) (ht : 1 ≤ t)
    {x : ℝ} (hx : 1 ≤ x) :
    (rT m n x - rT m n s) * (muT m n t - muT m n x) ≤
      pT m n t - rT m n s * (muT m n t - eT m n s) := by
  have h : pT m n s = rT m n s * (muT m n s - eT m n s) := by rw [pT, muT]; ring
  linarith only [h, crystal_support hn hm hs hx, crystal_support hn hm hx ht]

lemma gap_above (hn : 2 < n) (hm : n < m) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    modulus m n / 4 * (rT m n t - rT m n s) ^ 2 ≤
      pT m n t - rT m n s * (muT m n t - eT m n s) := by
  rcases le_total s t with h | h
  · obtain ⟨x, hx, hmid⟩ := rho_mid hn hm hs h
    have hx' := hs.trans hx.1
    have h₁ := mu_rate hn hm hx' hx.2
    have h₂ := sub_nonneg.mpr (rho_mono hn hm (zero_lt_one.trans_le hs) hx.1)
    have h₃ := mid_support hn hm hs ht hx'
    rw [hmid] at h₁ h₂ h₃
    linarith only [h₃, mul_le_mul_of_nonneg_left h₁ h₂]
  · obtain ⟨x, hx, hmid⟩ := rho_mid hn hm ht h
    have hx' := ht.trans hx.1
    have h₁ := mu_rate hn hm ht hx.1
    have h₂ := sub_nonneg.mpr (rho_mono hn hm (zero_lt_one.trans_le hx') hx.2)
    have h₃ := mid_support hn hm hs ht hx'
    rw [hmid] at h₁ h₂ h₃
    linarith only [h₃, mul_le_mul_of_nonneg_left h₁ h₂]

theorem gap (hn : 2 < n) (hm : n < m) (hμ : Gen.e m n < μ₁) :
    ∃ c : ℝ, 0 < c ∧ ∀ {s t : ℝ}, 0 < s → 1 ≤ t → μ₁ ≤ muT m n t →
      c * (rT m n t - rT m n s) ^ 2 ≤
        pT m n t - rT m n s * (muT m n t - eT m n s) := by
  let d := min (modulus m n / 4) ((μ₁ - Gen.e m n) / rT m n 1)
  have hr := rT_pos hn hm one_pos
  have hd : 0 < d := lt_min (by exact div_pos (modulus_pos hn hm) (by norm_num))
    (div_pos (sub_pos.mpr hμ) hr)
  have hd₁ : d ≤ modulus m n / 4 := min_le_left _ _
  have hd₂ : d * rT m n 1 ≤ μ₁ - Gen.e m n := (le_div_iff₀ hr).mp (min_le_right _ _)
  refine ⟨d / 2, half_pos hd, ?_⟩
  intro s t hs ht hi
  rcases le_total 1 s with h | h
  · exact (mul_le_mul_of_nonneg_right (by linarith : d / 2 ≤ modulus m n / 4)
      (sq_nonneg _)).trans (gap_above hn hm h ht)
  have h₁ := (mul_le_mul_of_nonneg_right hd₁ (sq_nonneg _)).trans (gap_above hn hm le_rfl ht)
  have he : Gen.e m n ≤ eT m n s := by
    rw [← latEnergy_ell hn hm hs]
    obtain ⟨_, he₁, he₂, -⟩ := Gen.spacingFacts m n hn hm
    by_cases e : ell m n s = Gen.spacing m n
    · rw [e, he₁]
    · exact (he₂ _ (ell_pos hn hm hs) e).le
  have h₀ : eT m n 1 = Gen.e m n := by
    rw [← latEnergy_ell hn hm one_pos, ell, Real.one_rpow, mul_one]; rfl
  rw [h₀] at h₁
  have hs' := rT_pos hn hm hs
  have hx := sub_nonneg.mpr (rho_mono hn hm hs h)
  have h₂ : d * (rT m n 1 - rT m n s) ≤ muT m n t - Gen.e m n :=
    by linarith only [hi, hd₂, mul_pos hd hs']
  have h₃ := mul_le_mul_of_nonneg_right h₂ hx
  have h₄ := mul_le_mul_of_nonneg_left he hs'.le
  linarith only [h₁, h₃, h₄, mul_nonneg hd.le
    (sq_nonneg ((rT m n t - rT m n 1) - (rT m n 1 - rT m n s)))]

end LJ.Exp.Reference
