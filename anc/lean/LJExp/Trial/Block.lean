import LJExp.Trial.Lift
import LJExp.Trial.Seam
import LJExp.Trial.Mass
import LJExp.Trial.Cell

/-! # The free trial block

The only extensive terms are the perfect lattice energy, the physical integral,
and the exact Jacobian. Dropping the positive mass from the Hamiltonian is in
the direction of the desired inequality.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Trial
open LJ LJ.Low Vibration Transport

variable {M : ℕ} [NeZero M] {m n μ β κ ℓ c E : ℝ} {χ : ℝ → ℝ}

def trialLog (m n β μ ℓ κ E : ℝ) (M : ℕ) [NeZero M] :=
  (M : ℝ) ^ 2 * (β * (μ - Gen.latEnergy m n ℓ - E) +
    physicalFree m n β ℓ κ M - Real.log β) - 1

private lemma bond_density (μ : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ) (hb : 0 < β) (hl : 0 < ℓ)
    {u : Tor M → Plane} (hu : u ∈ goodSet M (κ * √β * ℓ / 2))
    (he : HF m n (move β ℓ u) ≤ (M : ℝ) ^ 2 * Gen.latEnergy m n ℓ +
      deltaE m n β ℓ u + (M : ℝ) ^ 2 * E) :
    ENNReal.ofReal (Real.exp ((M : ℝ) ^ 2 * (β * (μ - Gen.latEnergy m n ℓ - E)))) *
      ENNReal.ofReal (weight m n χ κ β ℓ M u) ≤ labelled m n β μ (move β ℓ u) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, weight, ← Real.exp_add, labelled]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  rw [Vibration.energy, energy_eq hχ hk hb hl m n hu]
  linarith only [mul_le_mul_of_nonneg_left he hb.le,
    mul_nonneg (mass_pos M).le (massSq_nonneg u)]

private lemma integrate_density {X : Type} [MeasurableSpace X] {ν : Measure X} {S : Set X}
    {f : X → ℝ} {g : X → ℝ≥0∞} {a b : ℝ} (hS : MeasurableSet S)
    (hi : Integrable f ν) (hp : ∀ x, 0 ≤ f x) (hf : Real.exp b ≤ ∫ x in S, f x ∂ν)
    (hg : ∀ x ∈ S, ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (f x) ≤ g x) :
    ENNReal.ofReal (Real.exp (a+b)) ≤ ∫⁻ x in S, g x ∂ν := by
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hf) _).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hp),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae ((ae_restrict_mem hS).mono hg)

/-- A grand partition lower bound, before taking any thermodynamic limit.
`E` is the per-site cost of opening the torus, in physical energy units. -/
theorem trial_block (μ : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1 / 8)
    (hb : 1 ≤ β) (hl : 0 < ℓ)
    (h₀ : ∀ u, 0 ≤ Kper m n χ κ β ℓ M u)
    (hc : 0 < c) (hs : ∀ u v : Tor M → Plane, c * gradSq v ≤
      Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u)
    (hedge : 8 * (M : ℝ) ^ 2 * Real.exp (-(c * (κ * ℓ) ^ 2 / 64) * β) ≤ 1/2)
    (hsite : 4 * (M : ℝ) ^ 2 * Real.exp (-pen c M * margin M ^ 2) ≤ 1/4)
    (he : ∀ u ∈ goodSet M (κ * √β * ℓ / 2), HF m n (move β ℓ u) ≤
      (M : ℝ) ^ 2 * Gen.latEnergy m n ℓ + deltaE m n β ℓ u + (M : ℝ) ^ 2 * E) :
    ENNReal.ofReal (Real.exp (trialLog m n β μ ℓ κ E M)) ≤
      cI (patch (M * ℓ) (margin M)) (gW m n β μ) := by
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨hi, hf⟩ := retained_mass hχ hk hk' hb' hl hk le_rfl h₀ hc hs hedge hsite
  have ha := measurable_allowed β ℓ κ M
  have h₁ := integrate_density ha hi (fun _ => (Real.exp_pos _).le) hf
    (fun u hu => bond_density μ hχ hk hb' hl hu.1 (he u hu.1))
  have h₂ := insert_trial m n μ hk (by linarith) hb' hl ha inter_subset_left
    (fun u hu => move_mem hb hl hu.2)
  have h := h₁.trans h₂
  refine (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr (Real.exp_pos ((M : ℝ) ^ 2 * Real.log β))).ne'
    ENNReal.ofReal_ne_top).mp ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact le_trans (le_of_eq (by unfold trialLog; congr 2; ring)) h

end LJ.Exp.Trial
