import LJExp.Euclidean.External

/-! # Differential entropy and interpolation of a plan -/

open MeasureTheory
noncomputable section
namespace LJ.Exp.Euclidean

variable {d : ℕ}

def HasEntropy (P : Measure (Vec d)) (H : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ MemLp id 2 P ∧ ∃ p : Vec d → ℝ,
    Measurable p ∧ (∀ x, 0 ≤ p x) ∧ P = volume.withDensity (fun x => ENNReal.ofReal (p x)) ∧
    Integrable (fun x => Real.log (p x)) P ∧ H = - ∫ x, Real.log (p x) ∂P

def mix (A : Vec d →L[ℝ] Vec d) (z : Vec d × Vec d) :=
  (2 : ℝ)⁻¹ • (z.1 + z.2 + A (z.1 - z.2))

def interpolate (t : ℝ) (z : Vec d × Vec d) := (1-t) • z.1 + t • z.2

end LJ.Exp.Euclidean
