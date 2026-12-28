import LJExp.Reference.Bound
import LJExp.Reference.Gap

/-! # Location and value of every reference maximum -/

open Set
noncomputable section
namespace LJ.Exp.Reference
open LJ

variable {m n κ β μ μ₁ s t tp η c A : ℝ} {χ : ℝ → ℝ}

lemma young_log (hb : 1 ≤ β) (hc : 0 < c) (x : ℝ) :
    x * Real.log β ≤ c / 2 * β * x ^ 2 + 2 / c := by
  have hp := zero_lt_one.trans_le hb
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at h
  have h₁ : x * Real.log β ≤ |x| * (2 * √β) :=
    mul_le_mul (le_abs_self _) (by linarith) (Real.log_nonneg hb) (abs_nonneg _)
  refine h₁.trans ?_
  apply le_of_mul_le_mul_left _ hc
  have h₂ := sq_nonneg (c * |x| * √β - 2)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hp.le, sq_abs] at h₂
  rw [mul_add c, mul_div_cancel₀ _ hc.ne']
  linarith only [h₂]

def center (m n β t : ℝ) := β * pT m n t - rT m n t * Real.log β

lemma branch_upper (hb : 1 ≤ β) (hc : 0 < c)
    (hf : |rT m n s * fBeta m n χ κ β (ell m n s)| ≤ A)
    (hg : c * (rT m n t - rT m n s) ^ 2 ≤ pT m n t - rT m n s * (muT m n t - eT m n s)) :
    β * refBranch m n χ κ β (muT m n t) s - center m n β t +
      c / 2 * β * (rT m n t - rT m n s) ^ 2 ≤ A + 2 / c := by
  have hp := zero_lt_one.trans_le hb
  have e : β * refBranch m n χ κ β (muT m n t) s =
      β * rT m n s * (muT m n t - eT m n s) +
        rT m n s * (fBeta m n χ κ β (ell m n s) - Real.log β) := by
    rw [refBranch]; field_simp
  rw [e, center]
  linarith only [(abs_le.mp hf).2, young_log hb hc (rT m n t - rT m n s),
    mul_le_mul_of_nonneg_left hg hp.le]

lemma branch_lower (hb : 0 < β) (ht : t ∈ Icc (1 - η) tp)
    (hf : |rT m n t * fBeta m n χ κ β (ell m n t)| ≤ A)
    (hs : IsMaxOn (refBranch m n χ κ β (muT m n t)) (Icc (1 - η) tp) s) :
    -A ≤ β * refBranch m n χ κ β (muT m n t) s - center m n β t := by
  have e : β * refBranch m n χ κ β (muT m n t) t =
      center m n β t + rT m n t * fBeta m n χ κ β (ell m n t) := by
    rw [refBranch, muT, center, pT]; field_simp; ring
  linarith only [e, mul_le_mul_of_nonneg_left (hs ht) hb.le, (abs_le.mp hf).1]

def MaxControl (m n : ℝ) (χ : ℝ → ℝ) (κ η tp β t D : ℝ) :=
  |β * pRef m n χ κ η tp β (muT m n t) - center m n β t| ≤ D ∧
    ∀ s ∈ Icc (1 - η) tp, IsMaxOn (refBranch m n χ κ β (muT m n t)) (Icc (1 - η) tp) s →
      β * (rT m n s - rT m n t) ^ 2 ≤ D

lemma control (hn : 2 < n) (hm : n < m) (htp : 1 < tp) (hμ : Gen.e m n < μ₁)
    (hA : 0 < A) :
    ∃ D : ℝ, 0 < D ∧ ∀ {χ : ℝ → ℝ} {κ η β t : ℝ}, 0 < η → η ≤ 1 / 2 → 1 ≤ β →
      1 < t → μ₁ ≤ muT m n t → muT m n t ≤ muT m n tp →
      (∀ s ∈ Icc (1 - η) tp, |fBeta m n χ κ β (ell m n s)| ≤ A) →
      (∃ s ∈ Icc (1 - η) tp, IsMaxOn (refBranch m n χ κ β (muT m n t)) (Icc (1 - η) tp) s) →
      MaxControl m n χ κ η tp β t D := by
  obtain ⟨c, hc, hg⟩ := gap hn hm hμ
  let B := rT m n tp * A
  have hB := show 0 < B from mul_pos (rT_pos hn hm (zero_lt_one.trans htp)) hA
  let D := B + 2 / c
  have hD : 0 < D := by unfold D; positivity
  refine ⟨max D (4 * D / c), by positivity, ?_⟩
  intro χ κ η β t he he' hb ht hi htp' hf hm'
  have hp := zero_lt_one.trans_le hb
  have hT : t ∈ Icc (1 - η) tp := ⟨by linarith, Rescale.mu_strict hn hm ht htp htp'⟩
  have hF (s : ℝ) (hs : s ∈ Icc (1 - η) tp) :
      |rT m n s * fBeta m n χ κ β (ell m n s)| ≤ B := by
    have hs' : 0 < s := by linarith [hs.1]
    rw [abs_mul, abs_of_pos (rT_pos hn hm hs')]
    exact mul_le_mul (rho_mono hn hm hs' hs.2) (hf s hs) (abs_nonneg _)
      (rT_pos hn hm (zero_lt_one.trans htp)).le
  have h₁ (s) (hs : s ∈ Icc (1 - η) tp)
      (h : IsMaxOn (refBranch m n χ κ β (muT m n t)) (Icc (1 - η) tp) s) :
      -D ≤ β * pRef m n χ κ η tp β (muT m n t) - center m n β t ∧
      β * pRef m n χ κ η tp β (muT m n t) - center m n β t +
        c / 2 * β * (rT m n s - rT m n t) ^ 2 ≤ D := by
    rw [Vibration.pRef_eq hs h, sub_sq_comm (rT m n s)]
    refine ⟨(neg_le_neg (le_add_of_nonneg_right (by positivity : 0 ≤ 2 / c))).trans
      (branch_lower hp hT (hF t hT) h), ?_⟩
    exact branch_upper hb hc (hF s hs) (hg (by linarith [hs.1]) ht.le hi)
  constructor
  · obtain ⟨s, hs, h⟩ := hm'
    obtain ⟨hL, hU⟩ := h₁ s hs h
    exact (abs_le.mpr ⟨hL, (le_add_of_nonneg_right (by positivity)).trans hU⟩).trans
      (le_max_left _ _)
  · intro s hs h
    obtain ⟨hL, hU⟩ := h₁ s hs h
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ hc]; linarith only [hL, hU]

theorem maxima (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∀ μ₁ : ℝ, Gen.e m n < μ₁ → ∃ D : ℝ, 0 < D ∧
        ∀ β : ℝ, 1 ≤ β → ∀ t : ℝ, 1 < t → μ₁ ≤ muT m n t → muT m n t ≤ muT m n tp →
          MaxControl m n χ κ η tp β t D := by
  obtain ⟨k₁, e₁, A, hk₁, he₁, he', hA, h₁⟩ := bounded hn hm hχ htp
  obtain ⟨k₂, hk₂, h₂⟩ := vibration hn hm hχ htp
  refine ⟨min k₁ k₂, lt_min hk₁ hk₂, ?_⟩
  intro κ hk hk'
  obtain ⟨e₂, he₂, h⟩ := h₂ κ hk (hk'.trans (min_le_right _ _))
  refine ⟨min e₁ e₂, lt_min he₁ he₂, (min_le_left _ _).trans he', ?_⟩
  intro η he he₀ μ₁ hμ
  obtain ⟨D, hD, hD'⟩ := control hn hm htp hμ hA
  have hη := he₀.trans (min_le_left _ _)
  refine ⟨D, hD, ?_⟩
  intro β hb t ht hi hi'
  have hp := zero_lt_one.trans_le hb
  exact hD' he (hη.trans he') hb ht hi hi'
    (fun s hs => h₁ hk (hk'.trans (min_le_left _ _)) hp ⟨(sub_le_sub_left hη _).trans hs.1, hs.2⟩)
    ((h η he (he₀.trans (min_le_right _ _)) β hp).2 _)

end LJ.Exp.Reference
