import LJLocal.StatementCanon
import LJLocal.StatementHard

/-!
# Free energies and lower bounds for the excess in the canonical ensembles: statements

These are the claims of the text following the proofs of Theorem 1.6 (a) and (b).
-/

open MeasureTheory

namespace LJ.Local

open LJ

/-- `F_N = -T log ((1/N!) ∫ e^{-βH})` for the frozen boundary ensemble. -/
noncomputable def freeFrozen (β ℓ : ℝ) (S : Finset (ℤ × ℤ)) (Λ : Set Plane) (N : ℕ) : ℝ :=
  -(1 / β) * Real.log ((frozenWeight β ℓ S Λ N Set.univ).toReal / N.factorial)

/-- `F_N` for hard walls. -/
noncomputable def freeHard (β : ℝ) (Λ : Set Plane) (N : ℕ) : ℝ :=
  -(1 / β) * Real.log ((gibbsWeight β Λ N Set.univ).toReal / N.factorial)

/-- Frozen boundary: `E δ_t ≥ c N T` with `c = 3.4e-17`, and
`F_N = H(S) + N T log β + N T ϑ` with `ϑ ∈ [-29.3, 7.7]`. -/
def FrozenFree : Prop :=
  ∀ β : ℝ, 4e10 ≤ β → ∀ t : ℝ, 1 ≤ t → t ≤ 2 → ∀ (S : Finset (ℤ × ℤ)) (N : ℕ), S.card = N →
    1 ≤ N → ∀ Λ : Set Plane, FrozenBox (spc t) S Λ →
      ENNReal.ofReal (3.4e-17 * N * (1 / β)) ≤
        ∫⁻ x, ENNReal.ofReal (frozenExcess t S x) ∂(frozenGibbs β (spc t) S Λ N) ∧
      ∃ ϑ : ℝ, -29.3 ≤ ϑ ∧ ϑ ≤ 7.7 ∧ freeFrozen β (spc t) S Λ N =
        frozenEnergy (spc t) S (fun s : S => triPoint (spc t) s.1) + N * (1 / β) * Real.log β +
          N * (1 / β) * ϑ

/-- Hard walls: `E δ ≥ √N/(√10 K₁)`; and, for `N ≥ (5.9 k)²`, `E δ` is of order `N T + √N`, and
`F_N/N = e + T log β + O(T) + O(N^{-1/2})`, with constants depending on `ρ` and `k`. -/
def HardWallFree : Prop :=
  ∀ ρ k : ℝ, 0 < ρ → ρ ≤ 2 / (√3 * aLJ ^ 2) → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ β : ℝ, 4e10 ≤ β → ∀ N : ℕ, 1 ≤ N → ∀ Λ : Set Plane, HardBox ρ k N Λ →
      ENNReal.ofReal (√N / (√10 * 4.01e7)) ≤
        ∫⁻ x, ENNReal.ofReal (excess x) ∂(gibbs β Λ N) ∧
      ((5.9 * k) ^ 2 ≤ N →
        ENNReal.ofReal (c * (N * (1 / β) + √N)) ≤
          ∫⁻ x, ENNReal.ofReal (excess x) ∂(gibbs β Λ N) ∧
        ∫⁻ x, ENNReal.ofReal (excess x) ∂(gibbs β Λ N) ≤
          ENNReal.ofReal (C * (N * (1 / β) + √N)) ∧
        |freeHard β Λ N / N - (eTri + 1 / β * Real.log β)| ≤ C * (1 / β + 1 / √N))

end LJ.Local
