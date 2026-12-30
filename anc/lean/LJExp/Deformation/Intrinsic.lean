import LJExp.Deformation.Gap.Main

/-! # Displacement energy in local lattice coordinates

Read the displacement at a flag by rotating its spoke number to zero.
Every lattice path transports flags by a permutation. Each physical
vertex occurs in six flags; the sum counts directed bonds.
-/

open Finset
noncomputable section
namespace LJ.Exp.Deformation.Intrinsic
open LJ Vibration
open Labels (Stars Flag)

variable {I : Type} {P : I → Prop} {q : ℝ} {y : I → Plane}

def read (u : I → Plane) (z : Flag I) := Local.rp (-z.2 : Fin 6).val (u z.1)

def step (s : Stars P q y) (u : I → Plane) (z : Flag I) (v : Low.Site) :=
  read u (Gap.move s v z) - read u z

variable [Fintype I]

def gradient (s : Stars P q y) (u : I → Plane) :=
  ∑ z, ‖step s u z (1,0)‖^2

def energy (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (s : Stars P q y)
    (bonds : Flag I → Finset NZ) (u : I → Plane) :=
  1/12 * ∑ z, ∑ v ∈ bonds z, Wz m n χ κ β (triPoint ℓ v.1) (step s u z v.1)

end LJ.Exp.Deformation.Intrinsic
