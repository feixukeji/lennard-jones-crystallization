import LJExp.Comparison.Match
import LJExp.Comparison.Sum

/-!
# Matching the zero-temperature and density-dependent tests

The interval of chemical potentials stays strictly inside the compressed
phase. At large β every nonempty low-energy sector has a corresponding
crystal of the prescribed density. The same spacing works for the whole
sector, including the mean of any class.
-/

open Set MeasureTheory
noncomputable section
namespace LJ.Exp.Comparison
open LJ LJ.Local LJ.LowStatement Reference

variable {m n t s R ε A L β μ₁ μ₂ tp : ℝ} {N : ℕ}

def Occupied (m n β t L A : ℝ) (N : ℕ) : Prop :=
  ∃ x : Fin N → Plane, Function.Injective x ∧ (∀ i, x i ∈ squareBox L) ∧
    β * cost m n t L x ≤ A * L^2

lemma test_change (hn : 2 < n) (hm : n < m) (hR : 0 < R) (hε : 0 < ε) :
    ∃ ε' δ : ℝ, 0 < ε' ∧ 0 < δ ∧ ∀ {s t : ℝ}, 1 < s → 1 < t →
      |rT m n s - rT m n t| ≤ δ →
      ∀ {S : Config} {x : Plane}, DefectAt m n (ell m n t) R ε S x →
        DefectAt m n (ell m n s) (2*R) ε' S x := by
  let a := Gen.spacing m n
  let d := min ε (a/4)
  have ha : 0 < a := Gen.spacing_pos hn hm
  have hd : 0 < d := by unfold d; positivity
  have hr := rT_pos hn hm one_pos
  refine ⟨d/4, d/2/(2*R+a) * rT m n 1, by positivity, by positivity, ?_⟩
  intro s t hs ht h S x hx
  have hl := ell_pos hn hm (zero_lt_one.trans hs)
  have hl' := ell_pos hn hm (zero_lt_one.trans ht)
  have hc : |ell m n s / ell m n t - 1| * (2 * R + a) ≤ d / 2 := by
    rw [abs_sub_comm] at h
    exact (le_div_iff₀ (by positivity)).mp
      (le_of_mul_le_mul_right ((ratio_close hn hm (zero_lt_one.trans ht) hs).trans h) hr)
  obtain ⟨hxS, hbad⟩ := hx
  refine ⟨hxS, fun hgood => hbad ?_⟩
  have hreg := regular_scale ha hR hd (min_le_right _ _) (min_le_left ε _)
    (div_pos hl hl') hc hgood
  have he : ell m n s / ell m n t * (Gen.spacing m n / ell m n s) =
      Gen.spacing m n / ell m n t := by field_simp
  simpa only [Pi.smul_def, smul_smul, he] using hreg

theorem matched_test (hn : 2 < n) (hm : n < m) (hμ : Gen.e m n < μ₁)
    (hi : μ₁ ≤ μ₂) (htp : 1 < tp) (hμ' : μ₂ < muT m n tp) (hA : 0 < A)
    (hR : 0 < R) (hε : 0 < ε) :
    ∃ ε' b : ℝ, 0 < ε' ∧ 1 ≤ b ∧ ∀ {β L t : ℝ}, b ≤ β → 0 ≤ L → 1 < t →
    muT m n t ∈ Icc μ₁ μ₂ → ∀ N : ℕ, Occupied m n β t L A N →
      ∃ s ∈ Ioo 1 tp, rT m n s = densityBox m n L N ∧
        ∀ {S : Config} {x : Plane}, DefectAt m n (ell m n t) R ε S x →
          DefectAt m n (ell m n s) (2*R) ε' S x := by
  obtain ⟨ε',δ,he,hd,htr⟩ := test_change hn hm hR hε
  obtain ⟨b₀,hb₀,h₀⟩ := match_density hn hm hμ hi htp hμ' hA
  obtain ⟨b₁,_,h₁⟩ := uniform_close hn hm hμ hA hd
  refine ⟨ε', max b₀ b₁, he, hb₀.trans (le_max_left _ _), ?_⟩
  rintro β L t hβ hL ht hI N ⟨x,hx,hy,hcost⟩
  obtain ⟨s,hs,heq⟩ := h₀ ((le_max_left _ _).trans hβ) hL ht hI hx hy hcost
  refine ⟨s,hs,heq,htr hs.1 ht ?_⟩
  rw [heq]
  exact h₁ ((le_max_right _ _).trans hβ) hL ht hI.1 hx hy hcost

theorem matched_energy (hL : 0 ≤ L) (he : rT m n s = densityBox m n L N)
    (y : Fin N → Plane) :
    cost m n s L y = Gen.energy m n y - N * eT m n s := by
  have h : rT m n s * (L + collar m n) ^ 2 = N := by
    rw [he, densityBox]
    exact div_mul_cancel₀ _ (area_pos hL m n).ne'
  rw [cost, pT, muT, mul_right_comm (rT m n s), h]
  ring

lemma matched_bulk {χ : ℝ → ℝ} {κ μ : ℝ} (hL : 0 ≤ L) (hb : 0 < β)
    (he : rT m n s = densityBox m n L N) :
    β * (μ-eT m n s) * N + N * (fBeta m n χ κ β (ell m n s) - Real.log β) =
      β * refBranch m n χ κ β μ s * area m n L := by
  rw [refBranch, he, densityBox]
  have ha := area_pos hL m n
  field_simp

lemma ref_le {χ : ℝ → ℝ} {η κ μ : ℝ} (he : 0 < η) (hs : s ∈ Ioo 1 tp)
    (hx : ∃ t ∈ Icc (1-η) tp, IsMaxOn (refBranch m n χ κ β μ) (Icc (1-η) tp) t) :
    refBranch m n χ κ β μ s ≤ pRef m n χ κ η tp β μ := by
  obtain ⟨t,ht,hmax⟩ := hx
  rw [Vibration.pRef_eq ht hmax]
  exact hmax ⟨by linarith [hs.1], hs.2.le⟩

lemma matched_number (hn : 2 < n) (hm : n < m) (hL : 1 ≤ L) (hs : s ∈ Ioo 1 tp)
    (he : rT m n s = densityBox m n L N) :
    (N : ℝ) ≤ rT m n tp * (1 + collar m n)^2 * L^2 := by
  have h := rho_mono hn hm (zero_lt_one.trans hs.1) hs.2.le
  rw [he, densityBox, div_le_iff₀ (area_pos (by linarith) m n)] at h
  refine h.trans ?_
  rw [mul_assoc (rT m n tp), ← mul_pow]
  have hd := collar_pos m n
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2)
    (rT_pos hn hm (by linarith [hs.1, hs.2])).le
  linarith [mul_le_mul_of_nonneg_left hL hd.le]

end LJ.Exp.Comparison
