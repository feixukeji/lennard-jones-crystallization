import LJExp.Defs
import LJLocal.HexExact
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Kernel.Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! # Finite-dimensional notation for the local comparison -/
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace LJ.Exp.Euclidean

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d e k : ℕ}
def SmoothEnergy (K : Vec d → ℝ) : Prop :=
  ContDiff ℝ 2 K ∧ ∃ a b : ℝ, 0 < a ∧ ∀ x v,
    a * ‖v‖^2 ≤ fderiv ℝ (fderiv ℝ K) x v v ∧
    fderiv ℝ (fderiv ℝ K) x v v ≤ b * ‖v‖^2

def Boltzmann (K : Vec d → ℝ) (P : Measure (Vec d)) : Prop :=
  IsProbabilityMeasure P ∧ ∃ Z : ℝ, 0 < Z ∧
    P = volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-K x) / Z))

def Coupled (P : Measure (Vec d)) (Q : Measure (Vec e)) (J : Measure (Vec d × Vec e)) :=
  J.map Prod.fst = P ∧ J.map Prod.snd = Q

def cost (J : Measure (Vec d × Vec d)) := ∫ z, ‖z.1 - z.2‖^2 ∂J

end LJ.Exp.Euclidean
