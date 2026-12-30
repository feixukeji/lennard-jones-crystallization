import LJExp.Atlas.Pressure.Resolution

/-! # Per-site trace difference -/

open MeasureTheory
noncomputable section
namespace LJ.Exp.Atlas
open LJ Vibration

def tileGap {I J : Type} [Fintype J]
    (T : (J → Plane) →L[ℝ] (I → Plane)) {M : ℕ} [NeZero M]
    (F : (J → Plane) → ℝ) (H : (Tor M → Plane) → ℝ) (t : ℝ) (i : I) :=
  (∫ x, ‖T ((Euclidean.pack J).symm x) i‖^2 ∂Euclidean.prob (Euclidean.potential F t)) -
    Euclidean.trace H t/(M:ℝ)^2

end LJ.Exp.Atlas
