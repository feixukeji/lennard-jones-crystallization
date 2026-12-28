import LJExp.Transport.Trial
import LJExp.Vibration.Lattice

/-!
# Physical energy in the region of small gradients

On a torus the linear term vanishes for each offset separately. In the
restricted integral we can therefore remove the cutoff, including its
Taylor subtraction. The range of offsets remains the one specified in `fB`.
-/

open MeasureTheory Set
noncomputable section
namespace LJ.Exp.Transport
open LJ LJ.Low Vibration

variable {M : ℕ} [NeZero M] {ℓ β κ r : ℝ}

/-- Change of the actual truncated interaction energy from the perfect lattice. -/
def deltaE (m n β ℓ : ℝ) (u : Tor M → Plane) : ℝ :=
  1 / 2 * ∑ v ∈ cut M, ∑ i,
    (Gen.V m n ‖triPoint ℓ v.1 + (√β)⁻¹ • diff u v.1 i‖ -
      Gen.V m n ‖triPoint ℓ v.1‖)

lemma sum_linear (m n : ℝ) (z : Plane) (u : Tor M → Plane) (v : Site) :
    ∑ i, LV m n z (diff u v i) = 0 := by
  have h (i : Tor M) :
      LV m n z (diff u v i) = LV m n z (u (i + offset M v)) - LV m n z (u i) := by
    unfold diff LV pL
    rw [inner_sub_right]
    ring
  simp_rw [h, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (offset M v)) (fun i => LV m n z (u i)))

theorem energy_eq {χ : ℝ → ℝ} (hχ : IsCutoff χ) (hk : 0 < κ) (hb : 0 < β)
    (hl : 0 < ℓ) (m n : ℝ) {u : Tor M → Plane}
    (hu : u ∈ goodSet M (κ * √β * ℓ / 2)) :
    Kper m n χ κ β ℓ M u = β * deltaE m n β ℓ u := by
  rw [Kper_eq, deltaE, mul_left_comm β]
  apply congrArg ((1 / 2 : ℝ) * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h (i : Tor M) :
      Wz m n χ κ β (triPoint ℓ v.1) (diff u v.1 i) =
        β * (Gen.V m n ‖triPoint ℓ v.1 + (√β)⁻¹ • diff u v.1 i‖ -
          Gen.V m n ‖triPoint ℓ v.1‖) - √β * LV m n (triPoint ℓ v.1) (diff u v.1 i) := by
    refine (bond_eq hχ hk hb hl m n hu i v.2).trans ?_
    rw [exactBond, deriv_V m n (triPoint_ne_zero hl v.2)]
    rfl
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_linear, mul_zero, sub_zero]
  rw [Finset.sum_sub_distrib]

lemma separation (hk : 0 < κ) (hb : 0 < β) (hl : 0 < ℓ) {u : Tor M → Plane}
    (hu : u ∈ goodSet M (κ * √β * ℓ / 2)) (v : Site) (i : Tor M) :
    (1 - κ) * ‖triPoint ℓ v‖ ≤ ‖triPoint ℓ v + (√β)⁻¹ • diff u v i‖ ∧
    ‖triPoint ℓ v + (√β)⁻¹ • diff u v i‖ ≤ (1 + κ) * ‖triPoint ℓ v‖ := by
  have hs := Real.sqrt_pos.mpr hb
  have h : ‖(√β)⁻¹ • diff u v i‖ ≤ κ * ‖triPoint ℓ v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hs]
    refine (long_bond hu (by positivity) i v).trans_eq ?_
    rw [norm_triPoint zero_le_one, norm_triPoint hl.le]; ring
  constructor
  · have e := norm_le_norm_add_norm_sub (triPoint ℓ v + (√β)⁻¹ • diff u v i) (triPoint ℓ v)
    rw [add_sub_cancel_left] at e
    linarith only [h, e]
  · linarith only [h, norm_add_le (triPoint ℓ v) ((√β)⁻¹ • diff u v i)]

/-- Restricted log integral per site, with no cutoff in the integrand.
`r` is the maximal allowed physical displacement increment in lattice units. -/
def physicalFree (m n β ℓ r : ℝ) (M : ℕ) [NeZero M] :=
  Real.log (∫ u in goodSet M (r * √β * ℓ / 2),
    Real.exp (-(β * deltaE m n β ℓ u + (100 / (M : ℝ)) ^ 2 * (∑ i, ‖u i‖ ^ 2) / 2))) /
    (M : ℝ) ^ 2

lemma physical_eq {χ : ℝ → ℝ} (hχ : IsCutoff χ) (hk : 0 < κ) (hb : 0 < β)
    (hl : 0 < ℓ) (m n : ℝ) (hr : r ≤ κ) :
    physicalFree m n β ℓ r M =
      Real.log (∫ u in goodSet M (r * √β * ℓ / 2),
        Real.exp (-torusK m n χ κ β ℓ (100 / (M : ℝ)) u)) / (M : ℝ) ^ 2 := by
  unfold physicalFree
  congr 2
  refine setIntegral_congr_fun (measurable_goodSet _ _) fun u hu => ?_
  have h : u ∈ goodSet M (κ * √β * ℓ / 2) :=
    fun i b => (hu i b).trans (by gcongr)
  rw [torusK, energy_eq hχ hk hb hl m n h]

end LJ.Exp.Transport
