import LJExp.Statements
import LJExp.Reward

/-!
# Finite-volume hypotheses for Theorem 1.8

The side may be exponential or its integer part. At each temperature a single side
works throughout the chemical potential interval and for every tested spacing.
The estimates concern the finite free and rewarded partition functions. The reference
value is the one in `LJ.Exp.Statements`, defined using the vibrational integral.
-/

open Filter Set Topology

namespace LJ.Exp.Comparison

open LJ

/-- Either convention for the side of the comparison square. -/
def Scale (α β L : ℝ) : Prop :=
  L = Real.exp (α * β) ∨ L = (⌊Real.exp (α * β)⌋₊ : ℝ)

/-- The finite-volume reward estimate needed for `DefectUpper` alone. -/
def FiniteDefectUpper : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ μ₁ μ₂ : ℝ, Gen.e m n < μ₁ → μ₁ ≤ μ₂ →
    ∀ R ε : ℝ, 0 < R → 0 < ε →
      ∃ α c C θ β₀ : ℝ, 0 < α ∧ 0 < c ∧ 0 < C ∧ 0 < θ ∧ 0 < β₀ ∧
        ∀ β : ℝ, β₀ ≤ β → ∃ L : ℝ, Scale α β L ∧
          ∀ μ ∈ Icc μ₁ μ₂, ∀ t : ℝ, 1 < t → muT m n t = μ →
            RewardBound m n β μ (ell m n t) R ε θ L
              (Low.lX m n β μ (L - 3) + C * β * L ^ 2 * Real.exp (-c * β))

/-- Both the zero-temperature solution and *every* maximiser of the reference branch. -/
def Tested (m n : ℝ) (χ : ℝ → ℝ) (κ η tp β μ t : ℝ) : Prop :=
  (1 < t ∧ muT m n t = μ) ∨
    (t ∈ Icc (1 - η) tp ∧ IsMaxOn (refBranch m n χ κ β μ) (Icc (1 - η) tp) t)

/-- The two comparison inequalities use the same reference area `L²`, also in the
lower bound for the free square with side `L-3`. -/
structure ReferenceBox (m n : ℝ) (χ : ℝ → ℝ) (κ η tp R ε c C θ β μ L : ℝ) : Prop where
  lower : β * pRef m n χ κ η tp β μ * L ^ 2 - C * β * L ^ 2 * Real.exp (-c * β) ≤
    Low.lX m n β μ (L - 3)
  upper : ∀ t : ℝ, Tested m n χ κ η tp β μ t →
    RewardBound m n β μ (ell m n t) R ε θ L
      (β * pRef m n χ κ η tp β μ * L ^ 2 + C * β * L ^ 2 * Real.exp (-c * β))

/-- The maximum may be supplied directly or obtained from continuity on the closed interval. -/
def Attainment (m n : ℝ) (χ : ℝ → ℝ) (κ η tp β μ : ℝ) : Prop :=
  (∃ t ∈ Icc (1 - η) tp, IsMaxOn (refBranch m n χ κ β μ) (Icc (1 - η) tp) t) ∨
    ContinuousOn (refBranch m n χ κ β μ) (Icc (1 - η) tp)

/-- The finite-square comparison and the two reference-integral facts. The order of
the cutoff, endpoint, interval and defect parameters is that of `ExponentialBounds`.
No assumption is made about pressure or a Gibbs law. -/
def FiniteExponentialBounds : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ χ : ℝ → ℝ, IsCutoff χ → ∀ tp : ℝ, 1 < tp →
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∀ μ₁ μ₂ : ℝ, Gen.e m n < μ₁ → μ₁ ≤ μ₂ → μ₂ < muT m n tp →
          ∀ R ε : ℝ, 0 < R → 0 < ε →
            ∃ α c C θ β₀ : ℝ, 0 < α ∧ 0 < c ∧ 0 < C ∧ 0 < θ ∧ 0 < β₀ ∧
              ∀ β : ℝ, β₀ ≤ β →
                (∀ t ∈ Icc (1 - η) tp, ∃ y : ℝ,
                  Tendsto (fun k : ℕ => fB m n χ κ β k (ell m n t)) atTop (𝓝 y)) ∧
                ∃ L : ℝ, Scale α β L ∧ ∀ μ ∈ Icc μ₁ μ₂,
                  Attainment m n χ κ η tp β μ ∧ ReferenceBox m n χ κ η tp R ε c C θ β μ L

end LJ.Exp.Comparison
