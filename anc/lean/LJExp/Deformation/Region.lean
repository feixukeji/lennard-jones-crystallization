import LJExp.Deformation.Bond

/-! # Bond vectors displaced in a common lattice chart -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation
open LJ Vibration Pinned

variable {M : ℕ} [NeZero M]

def shiftedEnergy (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ)
    (P Q : Tor M → Prop) [DecidablePred P] (p : Tor M → Plane) (x : Field P) :=
  1/2 * ∑ i, ∑ v ∈ cut M, if Q i ∧ Q (i+offset M v.1) then
    Wz m n χ κ β (triPoint ℓ v.1 + diff p v.1 i) (diff (extend P x) v.1 i) else 0

def smallOn (P Q : Tor M → Prop) (p : Tor M → Plane) (δ : ℝ) :=
  ∀ v ∈ cut M, ∀ i, Q i → Q (i+offset M v.1) → (P i ∨ P (i+offset M v.1)) →
    ‖diff p v.1 i‖ ≤ δ * rad v

def pinCost (P : Tor M → Prop) [DecidablePred P] (p : Tor M → Plane) :=
  ∑ i, if P i then 0 else ‖p i‖^2

end LJ.Exp.Deformation
