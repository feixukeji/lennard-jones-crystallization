import LJExp.Comparison.Assembly
import LJExp.Six.Main

/-! # The cutoff-free conclusions of Theorem 1.8 -/

open Set
namespace LJ.Exp

theorem standard_cutoff : IsCutoff (fun r => Real.smoothTransition (2-r)) where
  smooth := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  nonneg _ := Real.smoothTransition.nonneg _
  le_one _ := Real.smoothTransition.le_one _
  one _ _ h := Real.smoothTransition.one_of_one_le (by linarith)
  zero _ h := Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Choose an endpoint above the prescribed interval and instantiate both small
parameters. The conclusion has no reference-model parameters. -/
theorem ExponentialBounds.defects (h : ExponentialBounds) : DefectUpper := by
  intro m n hn hm μ₁ μ₂ hμ hi R ε hR hε
  obtain ⟨tp, ⟨htp, he⟩, -⟩ := exists_unique_t hn hm
    (show Gen.e m n < μ₂ + 1 by linarith)
  obtain ⟨κ₀, hk₀, hk⟩ := h m n hn hm _ standard_cutoff tp htp
  obtain ⟨η₀, hη₀, hη⟩ := hk κ₀ hk₀ le_rfl
  obtain ⟨c,C,b,hc,hC,hb,hβ⟩ := hη η₀ hη₀ le_rfl μ₁ μ₂ hμ hi (by linarith) R ε hR hε
  refine ⟨c,C,b,hc,hC,hb,?_⟩
  intro β hbt t ht ht' P hP
  obtain ⟨-, h₁, -, h₂⟩ := ((hβ β hbt).2 _ ht').2.2 t (Or.inl ⟨ht,rfl⟩) P hP
  exact ⟨h₁, h₂⟩

theorem ExponentialBounds.sixfold (h : ExponentialBounds) : SixFold :=
  sixfold_of_defectUpper h.defects

theorem Comparison.of_labels (h : Comparison.LabelledUpper) :
    ExponentialBounds ∧ DefectUpper ∧ SixFold := by
  have he := Comparison.exponential_of_labels h
  exact ⟨he, he.defects, he.sixfold⟩

end LJ.Exp
