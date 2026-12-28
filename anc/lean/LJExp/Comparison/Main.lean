import LJExp.Comparison.Defect
import LJExp.Comparison.Pressure

/-!
# Finite-volume reductions for Theorem 1.8

* `Comparison.defectUpper` uses only `FiniteDefectUpper`.
* `Comparison.exponentialBounds` uses `FiniteExponentialBounds`, which also includes
  the vibrational limit and the reference maximum. All Gibbs-state and pressure
  estimates are derived here from the finite-square assumptions and the library.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LJ.Exp.Comparison

open LJ LJ.Local

/-- The two reference estimates imply `ExponentialBounds` with a single pair of
constants for the pressure, intensities and probabilities at all tested spacings. -/
theorem exponentialBounds (h : FiniteExponentialBounds) : ExponentialBounds := by
  intro m n hn hm χ hχ tp htp
  obtain ⟨κ₀, hk₀, hk⟩ := h m n hn hm χ hχ tp htp
  refine ⟨κ₀, hk₀, ?_⟩
  intro κ hκ hκ'
  obtain ⟨η₀, hη₀, he⟩ := hk κ hκ hκ'
  refine ⟨min η₀ (1 / 2), lt_min hη₀ (by norm_num), ?_⟩
  intro η hη hη' μ₁ μ₂ hμ hi ht R ε hR hε
  obtain ⟨hη₁, hη₂⟩ := le_min_iff.mp hη'
  obtain ⟨α, c, C, θ, β₀, ha, hc, hC, hθ, hb₀, hfinite⟩ :=
    he η hη hη₁ μ₁ μ₂ hμ hi ht R ε hR hε
  obtain ⟨cl, Cl, bl, hcl, hCl, _, hl⟩ := defectLower m n hn hm μ₁ μ₂ hμ hi R ε hR hε
  obtain ⟨cu, Cu, bu, hcu, hCu, _, hu⟩ :=
    uniform_defects hn hm hμ μ₂ hR ha hc (show 0 < 2 * C by positivity) hθ
  obtain ⟨cp, Cp, bp, hcp, hCp, _, hp⟩ := uniform_pressure hn hm μ₁ μ₂ ha hc hC hθ
  let r := min cl (min cu cp)
  let A := max Cl (max Cu Cp)
  have hr : 0 < r := lt_min hcl (lt_min hcu hcp)
  have hA : 0 < A := hCl.trans_le (le_max_left _ _)
  have hrl : r ≤ cl := min_le_left _ _
  have hru : r ≤ cu := (min_le_right _ _).trans (min_le_left _ _)
  have hrp : r ≤ cp := (min_le_right _ _).trans (min_le_right _ _)
  have hAl : Cl ≤ A := le_max_left _ _
  have hAu : Cu ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hAp : Cp ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨r, A, max (max β₀ bl) (max bu bp), hr, hA,
    hb₀.trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro β hβ
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hβ
  obtain ⟨hb, hbl⟩ := max_le_iff.mp h₁
  obtain ⟨hbu, hbp⟩ := max_le_iff.mp h₂
  have hb' := (hb₀.trans_le hb).le
  obtain ⟨hv, L, hL, hbox⟩ := hfinite β hb
  refine ⟨hv, ?_⟩
  intro μ hI
  obtain ⟨hatt, hcomp⟩ := hbox μ hI
  obtain ⟨s, hs, hmax⟩ := hatt.exists_max hη htp
  have hs' : Tested m n χ κ η tp β μ s := Or.inr ⟨hs, hmax⟩
  refine ⟨⟨s, hs, hmax⟩, (hp hbp hI hL hs' hcomp).trans (weaken hb' hCp.le hrp hAp), ?_⟩
  intro t ht' P hP
  have htest : Tested m n χ κ η tp β μ t := ht'
  obtain ⟨hℓ, hℓ'⟩ := spacing_bounds hn hm (htest.half_le hη₂)
  obtain ⟨hl₁, hl₂⟩ := hl β hbl μ hI P hP _ hℓ hℓ'
  obtain ⟨hu₁, hu₂⟩ := hu hbu hI hL hℓ hℓ' (hcomp.reward htest) P hP
  have low := ENNReal.ofReal_le_ofReal (weaken hb' hr.le hAl hrl)
  have high := ENNReal.ofReal_le_ofReal (weaken hb' hCu.le hru hAu)
  exact ⟨low.trans hl₁, hu₁.trans high, (mul_le_mul_left low _).trans hl₂,
    hu₂.trans (mul_le_mul_left high _)⟩

end LJ.Exp.Comparison
