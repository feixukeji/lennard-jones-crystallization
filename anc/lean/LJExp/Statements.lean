import LJExp.Expansion
import LJLocal.StatementCanon
import LJLocal.StatementHard
import LJLocal.StatementPer
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Theorem 1.8, Corollary 1.9 and Theorem 1.10: statements

Proofs are tracked separately in `STATUS.md`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local
open LJ.LowStatement (pressure)

/-! ### The vibrational integral, `eq:vibref` -/

/-- A smooth cutoff `0 ≤ χ ≤ 1` on `[0, ∞)`, equal to one on `[0, 1]` and zero on `[2, ∞)`. -/
structure IsCutoff (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) χ
  nonneg : ∀ r, 0 ≤ χ r
  le_one : ∀ r, χ r ≤ 1
  one : ∀ r, 0 ≤ r → r ≤ 1 → χ r = 1
  zero : ∀ r, 2 ≤ r → χ r = 0

/-- `L_z(d) = ½ dᵀ V''(z) d`. -/
noncomputable def Lz (m n : ℝ) (z d : Plane) : ℝ := 1 / 2 * iteratedDeriv 2 (fun s : ℝ => Gen.V m n ‖z + s • d‖) 0

/-- The energy `W_z(d)` of a bond `z` with scaled displacement difference `d`: the exact energy for
`|d| ≤ κ √β |z|` and the quadratic part for `|d| ≥ 2 κ √β |z|`.  (`κ` is `ε` in the paper.) -/
noncomputable def Wz (m n : ℝ) (χ : ℝ → ℝ) (κ β : ℝ) (z d : Plane) : ℝ :=
  Lz m n z d + χ (‖d‖ / (κ * √β * ‖z‖)) *
    (β * (Gen.V m n ‖z + (√β)⁻¹ • d‖ - Gen.V m n ‖z‖) - √β * deriv (fun s : ℝ => Gen.V m n ‖z + s • d‖) 0 - Lz m n z d)

/-- `K_per(u)` on the torus `A₂ / M A₂`, with the bonds `0 < |v| ≤ M/4`. -/
noncomputable def Kper (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (M : ℕ) [NeZero M] (u : ZMod M × ZMod M → Plane) : ℝ :=
  1 / 2 * ∑ i, ∑' v : {v : ℤ × ℤ // v ≠ 0 ∧ ‖triPoint 1 v‖ ≤ M / 4},
    Wz m n χ κ β (triPoint ℓ v.1) (u (i + ((v.1.1 : ZMod M), (v.1.2 : ZMod M))) - u i)

/-- `f_{β,B}(ℓ)` with `B = k + 1`, `M = 100 B`, `h₀ = 1/B`. -/
noncomputable def fB (m n : ℝ) (χ : ℝ → ℝ) (κ β : ℝ) (k : ℕ) (ℓ : ℝ) : ℝ :=
  ((100 * (k + 1) : ℕ) : ℝ)⁻¹ ^ 2 * Real.log (∫ u : ZMod (100 * (k + 1)) × ZMod (100 * (k + 1)) → Plane,
    Real.exp (-Kper m n χ κ β ℓ (100 * (k + 1)) u - ((k : ℝ) + 1)⁻¹ ^ 2 * (∑ i, ‖u i‖ ^ 2) / 2))

/-- `f_β(ℓ) = lim_{B → ∞} f_{β,B}(ℓ)`. -/
noncomputable def fBeta (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) : ℝ := limUnder atTop fun k : ℕ => fB m n χ κ β k ℓ

/-- `r_t {μ - e_t + T [f_β(ℓ_t) - log β]}`. -/
noncomputable def refBranch (m n : ℝ) (χ : ℝ → ℝ) (κ β μ t : ℝ) : ℝ :=
  rT m n t * (μ - eT m n t + 1 / β * (fBeta m n χ κ β (ell m n t) - Real.log β))

/-- `p_ref(β, μ)`, the maximum of `refBranch` over `1 - η ≤ t ≤ t₊`. -/
noncomputable def pRef (m n : ℝ) (χ : ℝ → ℝ) (κ η tp β μ : ℝ) : ℝ := sSup (refBranch m n χ κ β μ '' Icc (1 - η) tp)

/-- **Theorem 1.8** except for the expansion of the pressure, which is `PressureExpansion`.
* The limit defining `f_β` exists on the range of spacings, and the maximum `p_ref` is attained.
* `|p - p_ref| ≤ C e^{-c/T}`.
* `c e^{-C/T} ≤ z ≤ C e^{-c/T}` for the intensity `z = ρ_u` of the `(R, ε)`-defective particles and
  for `z = ρ_u/ρ`, at the spacing `ℓ_{t₀}`, `μ_{t₀} = μ`, and at the spacing of a maximiser.
The constants are uniform in `μ` and in the Gibbs state. -/
def ExponentialBounds : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ χ : ℝ → ℝ, IsCutoff χ → ∀ tp : ℝ, 1 < tp → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∀ μ₁ μ₂ : ℝ, Gen.e m n < μ₁ → μ₁ ≤ μ₂ → μ₂ < muT m n tp → ∀ R ε : ℝ, 0 < R → 0 < ε →
        ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
          (∀ t ∈ Icc (1 - η) tp, ∃ y : ℝ, Tendsto (fun k : ℕ => fB m n χ κ β k (ell m n t)) atTop (𝓝 y)) ∧
          ∀ μ ∈ Icc μ₁ μ₂,
            (∃ t ∈ Icc (1 - η) tp, IsMaxOn (refBranch m n χ κ β μ) (Icc (1 - η) tp) t) ∧
            |pressure m n β μ - pRef m n χ κ η tp β μ| ≤ C * Real.exp (-c * β) ∧
            ∀ t : ℝ, (1 < t ∧ muT m n t = μ) ∨ (t ∈ Icc (1 - η) tp ∧ IsMaxOn (refBranch m n χ κ β μ) (Icc (1 - η) tp) t) →
              ∀ P : Measure Config, IsGibbs m n β μ P →
                ENNReal.ofReal (c * Real.exp (-C * β)) ≤ defectDensity m n (ell m n t) R ε P ∧
                defectDensity m n (ell m n t) R ε P ≤ ENNReal.ofReal (C * Real.exp (-c * β)) ∧
                ENNReal.ofReal (c * Real.exp (-C * β)) * density P ≤ defectDensity m n (ell m n t) R ε P ∧
                defectDensity m n (ell m n t) R ε P ≤ ENNReal.ofReal (C * Real.exp (-c * β)) * density P

/-- The upper bound for the defect density alone, at the spacing `ℓ_{t₀}`: the part of Theorem 1.8
which does not mention `p_ref`. -/
def DefectUpper : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ μ₁ μ₂ : ℝ, Gen.e m n < μ₁ → μ₁ ≤ μ₂ → ∀ R ε : ℝ, 0 < R → 0 < ε →
    ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ t : ℝ, 1 < t → muT m n t ∈ Icc μ₁ μ₂ →
      ∀ P : Measure Config, IsGibbs m n β (muT m n t) P →
        defectDensity m n (ell m n t) R ε P ≤ ENNReal.ofReal (C * Real.exp (-c * β)) ∧
        defectDensity m n (ell m n t) R ε P ≤ ENNReal.ofReal (C * Real.exp (-c * β)) * density P

/-! ### Corollary 1.9 -/

/-- The neighbours of `x` in `S` within `1.3 ℓ`. -/
def nbrs (ℓ : ℝ) (S : Set Plane) (x : Plane) : Set Plane := {y | y ∈ S ∧ y ≠ x ∧ ‖y - x‖ ≤ 13 / 10 * ℓ}

/-- The point `x` is `q`-hexagonal in `S` in units of `ℓ`: it has exactly six neighbours within
`1.3 ℓ`, and in counterclockwise order they form nearly a regular hexagon. -/
def HexAt (ℓ q : ℝ) (S : Set Plane) (x : Plane) : Prop := x ∈ S ∧ ∃ ν : Fin 6 → Plane, Function.Injective ν ∧
  range ν = nbrs ℓ S x ∧ (∀ k, |‖ν k - x‖ ^ 2 / ℓ ^ 2 - 1| ≤ q) ∧ (∀ k, |‖ν (k + 1) - ν k‖ ^ 2 / ℓ ^ 2 - 1| ≤ q) ∧
  ∀ k, 0 < Local.cross (ν k - x) (ν (k + 1) - x)

/-- A vector as a complex number. -/
noncomputable def toC (v : Plane) : ℂ := ⟨v 0, v 1⟩

open Classical in
/-- The mark `ψ(x) = ⅙ ∑_j (p_j/|p_j|)⁶` of a `q`-hexagonal particle; zero at the other particles. -/
noncomputable def psi6 (ℓ q : ℝ) (S : Set Plane) (x : Plane) : ℂ :=
  if HexAt ℓ q S x then 1 / 6 * ∑' y : nbrs ℓ S x, (toC (y.1 - x) / (‖y.1 - x‖ : ℂ)) ^ 6 else 0

/-- `x` is the closest particle to `z`, at distance at most `0.7 ℓ`; ties are broken lexicographically. -/
def IsClosest (ℓ : ℝ) (S : Set Plane) (z x : Plane) : Prop := x ∈ S ∧ ‖x - z‖ ≤ 7 / 10 * ℓ ∧
  ∀ y ∈ S, ‖x - z‖ < ‖y - z‖ ∨ ‖x - z‖ = ‖y - z‖ ∧ (x 0 < y 0 ∨ x 0 = y 0 ∧ x 1 ≤ y 1)

open Classical in
/-- `U(z)`: the mark of the closest particle within `0.7 ℓ` of `z`, or zero if there is none. -/
noncomputable def markAt (ℓ q : ℝ) (S : Set Plane) (z : Plane) : ℂ :=
  if h : ∃ x, IsClosest ℓ S z x then psi6 ℓ q S h.choose else 0

/-- **Corollary 1.9**.  Lengths are in units of `ℓ_{t₀}`, so `U(y)` is the mark at the point `ℓ_{t₀} y`. -/
def SixFold : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ μ₁ μ₂ : ℝ, Gen.e m n < μ₁ → μ₁ ≤ μ₂ → ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ →
    ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ t : ℝ, 1 < t → muT m n t ∈ Icc μ₁ μ₂ →
      ∀ P : Measure Config, IsGibbs m n β (muT m n t) P → ∀ y : Plane,
        Integrable (fun S : Config => markAt (ell m n t) q S.1 (ell m n t • y) * (starRingEnd ℂ) (markAt (ell m n t) q S.1 0)) P ∧
        1 - C * (√(1 / β) + (1 + ‖y‖) ^ 2 * Real.exp (-c * β)) ≤
          (∫ S : Config, markAt (ell m n t) q S.1 (ell m n t • y) * (starRingEnd ℂ) (markAt (ell m n t) q S.1 0) ∂P).re

/-! ### Theorem 1.10 -/

open Classical in
/-- `b_n(u)`. -/
noncomputable def bn (n u : ℝ) : ℝ := if n < 3 then u ^ (2 - n) else if n = 3 then (1 + Real.log u) / u else 1 / u

/-- The mean of `f` under the canonical law of `N` particles in `Λ` with energy `U`. -/
noncomputable def canonMean (β : ℝ) (Λ : Set Plane) {N : ℕ} (U f : (Fin N → Plane) → ℝ) : ℝ :=
  (∫ x in {x : Fin N → Plane | ∀ i, x i ∈ Λ}, f x * Real.exp (-β * U x)) / ∫ x in {x : Fin N → Plane | ∀ i, x i ∈ Λ}, Real.exp (-β * U x)

/-- The energy of the mobile particles with frozen particles at the sites of `ℓ A₂` outside `S`. -/
noncomputable def frozenE (m n ℓ : ℝ) (S : Finset (ℤ × ℤ)) {N : ℕ} (x : Fin N → Plane) : ℝ :=
  Gen.energy m n x + ∑ i, ∑' p : {p : ℤ × ℤ // p ∉ S}, Gen.V m n ‖x i - triPoint ℓ p.1‖

/-- The proportion of mobile particles which are `(R, ε)`-defective at spacing `ℓ` in the full configuration. -/
noncomputable def frozenDef (m n ℓ R ε : ℝ) (S : Finset (ℤ × ℤ)) {N : ℕ} (x : Fin N → Plane) : ℝ :=
  (Nat.card {i : Fin N // ¬ Gen.Regular (Gen.spacing m n) R ε
    (fun k => (Gen.spacing m n / ℓ) • withFrozen ℓ S x k) (Sum.inl i)} : ℝ) / N

/-- `b(S)`: the number of sites in `S` with a nearest neighbour outside `S`. -/
noncomputable def bdry (S : Finset (ℤ × ℤ)) : ℕ := Nat.card {p : S // ∃ q : ℤ × ℤ, q ∉ S ∧ ‖triPoint 1 (q - p.1)‖ = 1}

/-- `h_Λ`: the number of sites of `S` whose Voronoi cells are not contained in `Λ` up to null sets. -/
noncomputable def hLam (ℓ : ℝ) (S : Finset (ℤ × ℤ)) (Λ : Set Plane) : ℕ := Nat.card {p : S // volume (voronoi ℓ p.1 \ Λ) ≠ 0}

/-- **Theorem 1.10**, frozen boundaries.  The first bound holds for `1 ≤ u ≤ ⌊e^{αβ}⌋`; for
`1 ≤ u ≤ ⌊e^{α₁√β}⌋` the term `h_Λ/N` can be omitted. -/
def FiniteFrozen : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ tp R ε : ℝ, 1 < tp → 0 < R → 0 < ε → ∃ α α₁ C β₀ : ℝ, 0 < α ∧ 0 < α₁ ∧ 0 < C ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ t ∈ Icc 1 tp, ∀ S : Finset (ℤ × ℤ), S.Nonempty → ∀ Λ : Set Plane, MeasurableSet Λ →
      FrozenBox (ell m n t) S Λ → ∀ u : ℝ, 1 ≤ u →
        (u ≤ ⌊Real.exp (α * β)⌋₊ →
          canonMean β Λ (N := S.card) (frozenE m n (ell m n t) S) (frozenDef m n (ell m n t) R ε S) ≤
            C * (bn n u + u ^ 2 * bdry S / S.card + hLam (ell m n t) S Λ / S.card)) ∧
        (u ≤ ⌊Real.exp (α₁ * √β)⌋₊ →
          canonMean β Λ (N := S.card) (frozenE m n (ell m n t) S) (frozenDef m n (ell m n t) R ε S) ≤
            C * (bn n u + u ^ 2 * bdry S / S.card))

/-- **Theorem 1.10**, hard walls; the spacing is `a`. -/
def FiniteHard : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ k R ε : ℝ, 0 < k → 0 < R → 0 < ε → ∃ α C β₀ : ℝ, 0 < α ∧ 0 < C ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N → ∀ Λ : Set Plane, HardBox ρ k N Λ →
      canonMean β Λ (N := N) (Gen.energy m n) (fun x => (Gen.nDefective (Gen.spacing m n) R ε x : ℝ) / N) ≤
        C * bn n (min (⌊Real.exp (α * β)⌋₊ : ℝ) √N)

/-- All periodic images, for the periods `a b₁`, `a b₂` in `a A₂`. -/
noncomputable def lift (m n : ℝ) (b₁ b₂ : ℤ × ℤ) {N : ℕ} (x : Fin N → Plane) (q : Fin N × (ℤ × ℤ)) : Plane :=
  x q.1 + triPoint (Gen.spacing m n) (perShift b₁ b₂ q.2)

/-- Energy per period, including the interaction with the periodic images. -/
noncomputable def perE (m n : ℝ) (b₁ b₂ : ℤ × ℤ) {N : ℕ} (x : Fin N → Plane) : ℝ :=
  1 / 2 * ∑ i, ∑' q : {q : Fin N × (ℤ × ℤ) // q ≠ (i, 0)}, Gen.V m n ‖x i - lift m n b₁ b₂ x q.1‖

/-- The half-open fundamental parallelogram of the periods. -/
def perDom (m n : ℝ) (b₁ b₂ : ℤ × ℤ) : Set Plane :=
  {z | ∃ s t : ℝ, s ∈ Ico (0 : ℝ) 1 ∧ t ∈ Ico (0 : ℝ) 1 ∧ z = s • triPoint (Gen.spacing m n) b₁ + t • triPoint (Gen.spacing m n) b₂}

/-- `w_Γ`: the length of a shortest nonzero period. -/
noncomputable def wPer (m n : ℝ) (b₁ b₂ : ℤ × ℤ) : ℝ :=
  sInf {r | ∃ s : ℤ × ℤ, s ≠ 0 ∧ r = ‖triPoint (Gen.spacing m n) (perShift b₁ b₂ s)‖}

/-- **Theorem 1.10**, periodic boundary conditions; the index of `Γ` in `a A₂` is `N`. -/
def FinitePeriodic : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ α C β₀ : ℝ, 0 < α ∧ 0 < C ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ N : ℕ, 1 ≤ N → ∀ b₁ b₂ : ℤ × ℤ, (b₁.1 * b₂.2 - b₁.2 * b₂.1).natAbs = N →
      canonMean β (perDom m n b₁ b₂) (N := N) (perE m n b₁ b₂)
        (fun x => (Nat.card {i : Fin N // ¬ Gen.Regular (Gen.spacing m n) R ε (lift m n b₁ b₂ x) (i, 0)} : ℝ) / N) ≤
          C * bn n (min (⌊Real.exp (α * β)⌋₊ : ℝ) (max 1 (wPer m n b₁ b₂)))

end LJ.Exp
