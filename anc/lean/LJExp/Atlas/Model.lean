import LJExp.Atlas.Reach
import LJExp.Atlas.Commutation.Main
import LJExp.Deformation.Intrinsic.Main
import LJExp.Euclidean.Torus

/-! # Intrinsic field with a uniform interaction cutoff -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Vibration

variable {I : Type} [Fintype I] {P : I → Prop} {q : ℝ} {y : I → Plane}

def model (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (M : ℕ) (s : Labels.Stars P q y)
    {J : Type} [Fintype J] (T : (J → Plane) →L[ℝ] (I → Plane)) (x : J → Plane) :=
  Intrinsic.energy m n χ κ β ℓ s (fun _ => cut M) (T x)

end LJ.Exp.Atlas
