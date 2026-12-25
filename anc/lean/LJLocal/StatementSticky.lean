import LJLocal.StatementGenMin
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# The sticky disc limit: statements

As `n → ∞` (with `m > n`) the potential `V m n` tends to the sticky disc potential of Heitmann
and Radin, the optimal spacing to `1`, the energy per particle to `-3`, and the sharp minorants,
rescaled by the spacing, converge uniformly to a Schwartz function `h_HR`.  Consequently a set of
`N` points with mutual distances at least `1` has fewer than `3 N` pairs at distance `1`.
-/

open scoped FourierTransform SchwartzMap

namespace LJ.Gen

open LJ

/-- The limit of `V m n`, `a` and `e`, uniformly in `m > n`. -/
def StickyLimit : Prop :=
  (∀ r : ℝ, 0 < r → r < 1 → ∀ K : ℝ, ∃ n₀ : ℝ, ∀ m n : ℝ, n₀ ≤ n → n < m → K ≤ V m n r) ∧
  (∀ m n : ℝ, n < m → V m n 1 = -1) ∧
  (∀ r : ℝ, 1 < r → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℝ, ∀ m n : ℝ, n₀ ≤ n → n < m → |V m n r| ≤ ε) ∧
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℝ, ∀ m n : ℝ, n₀ ≤ n → n < m →
    |spacing m n - 1| ≤ ε ∧ |e m n - -3| ≤ ε

/-- The properties of `h_HR`. -/
structure IsStickyMinorant (H : 𝓢(Plane, ℝ)) : Prop where
  radial : ∀ x y : Plane, ‖x‖ = ‖y‖ → H x = H y
  fourier_nonneg : ∀ ξ : Plane, ∃ r : ℝ, 0 ≤ r ∧ 𝓕 (fun x => (H x : ℂ)) ξ = (r : ℂ)
  fourier_zero : 𝓕 (fun x => (H x : ℂ)) 0 = 0
  zero : H 0 = 6
  nonpos : ∀ x : Plane, 1 ≤ ‖x‖ → H x ≤ 0
  contact : ∀ x : Plane, ‖x‖ = 1 → H x = -1

/-- The proposition on sticky discs, first part: `h(a ·) → h_HR` uniformly for a choice of the
minorants `h` of Theorem 1.2. -/
def StickyMinorant : Prop :=
  ∃ (HR : 𝓢(Plane, ℝ)) (H : ℝ → ℝ → Plane → ℝ), IsStickyMinorant HR ∧
    (∀ m n : ℝ, 2 < n → n < m → IsSharpMinorant m n (H m n)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℝ, ∀ m n : ℝ, n₀ ≤ n → n < m →
      ∀ x : Plane, |H m n (spacing m n • x) - HR x| ≤ ε

/-- The proposition on sticky discs, second part. -/
def StickyContacts : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ x : Fin N → Plane, (∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)) →
    (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2 ∧ dist (x p.1) (x p.2) = 1).card < 3 * N

end LJ.Gen
