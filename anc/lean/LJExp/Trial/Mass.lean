import LJExp.Trial.Tail

/-! # Retaining a fixed fraction of the physical integral

The edge estimate keeps at least half of the unrestricted mass. The point
estimate then loses at most half of the remaining mass. Both bounds concern
the same nonlinear density, with mass parameter `100/M`.
-/

open MeasureTheory Set Filter Topology
noncomputable section
namespace LJ.Exp.Trial
open LJ Vibration Transport

variable {M : ℕ} [NeZero M] {m n β κ ℓ c r : ℝ} {χ : ℝ → ℝ}

def allowed (β ℓ r : ℝ) (M : ℕ) [NeZero M] :=
  goodSet M (r * √β * ℓ / 2) ∩ small M (margin M)

lemma measurable_allowed (β ℓ r : ℝ) (M : ℕ) [NeZero M] :
    MeasurableSet (allowed β ℓ r M) :=
  (measurable_goodSet _ _).inter (measurable_small _ _)

private lemma retain {E : Type} [MeasurableSpace E] {ν : Measure E}
    {f : E → ℝ} (hi : Integrable f ν) (hp : ∀ x, 0 ≤ f x) (hz : 0 < ∫ x, f x ∂ν)
    {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : ∫ x in Aᶜ, f x ∂ν ≤ 1/2 * ∫ x, f x ∂ν)
    (hb : ∫ x in Bᶜ, f x ∂ν ≤ 1/4 * ∫ x, f x ∂ν) :
    Real.exp (Real.log (∫ x in A, f x ∂ν) - 1) ≤ ∫ x in A ∩ B, f x ∂ν := by
  have hd : ∫ x in A \ (A ∩ B), f x ∂ν ≤ ∫ x in Bᶜ, f x ∂ν :=
    setIntegral_mono_set hi.integrableOn (ae_of_all _ hp)
      (ae_of_all _ fun _ hx h => hx.2 ⟨hx.1, h⟩)
  rw [setIntegral_sdiff (hA.inter hB) hi.integrableOn inter_subset_left] at hd
  rw [setIntegral_compl hA hi] at ha
  have hpos : 0 < ∫ x in A, f x ∂ν := by linarith
  rw [Real.exp_sub, Real.exp_log hpos]
  exact (div_le_div_of_nonneg_left hpos.le (by norm_num : (0 : ℝ) < 2)
    (by linarith [Real.add_one_le_exp 1] : (2 : ℝ) ≤ Real.exp 1)).trans (by linarith)

lemma energy_torus (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (M : ℕ) [NeZero M] :
    Vibration.energy m n χ κ β ℓ M = torusK m n χ κ β ℓ (100 / M) (M := M) := by
  funext u
  rw [Vibration.energy, mass_eq]; rfl

theorem retained_mass (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1 / 8)
    (hb : 0 < β) (hl : 0 < ℓ) (hr : 0 < r) (hr' : r ≤ κ)
    (h₀ : ∀ u, 0 ≤ Kper m n χ κ β ℓ M u)
    (hc : 0 < c) (hs : ∀ u v : Tor M → Plane, c * gradSq v ≤
      Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u)
    (hedge : 8 * (M : ℝ) ^ 2 * Real.exp (-(c * (r * ℓ) ^ 2 / 64) * β) ≤ 1/2)
    (hsite : 4 * (M : ℝ) ^ 2 * Real.exp (-pen c M * margin M ^ 2) ≤ 1/4) :
    Integrable (weight m n χ κ β ℓ M) ∧
    Real.exp ((M : ℝ) ^ 2 * physicalFree m n β ℓ r M - 1) ≤
      ∫ u in allowed β ℓ r M, weight m n χ κ β ℓ M u := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have h := bounds_of_curvature hc hχ hk hk' hb hl h₀ hs
  have hK : Continuous (Kper m n χ κ β ℓ M) := continuous_iff_continuousAt.mpr fun _ =>
    cont_Kper m n hχ hk hk' hb continuousAt_const continuousAt_id hl
  have hE : Continuous (Vibration.energy m n χ κ β ℓ M) := by
    unfold Vibration.energy massSq; fun_prop
  have h₁ := bad_sites hc (zero_le_one.trans (margin_one M)) hE h hs
  have h₂ : Real.log (∫ u in goodSet M (r * √β * ℓ / 2), weight m n χ κ β ℓ M u) =
      (M : ℝ) ^ 2 * physicalFree m n β ℓ r M := by
    rw [physical_eq hχ hk hb hl m n hr', mul_div_cancel₀ _ (by positivity)]
    unfold weight
    rw [energy_torus]
  refine ⟨h.integrable, ?_⟩
  rw [← h₂]
  refine retain h.integrable (fun _ => (Real.exp_pos _).le) h.pos (measurable_goodSet _ _)
    (measurable_small _ _) ?_ (h₁.trans (mul_le_mul_of_nonneg_right hsite h.pos.le))
  have hi := h.integrable
  unfold weight at hi ⊢
  rw [energy_torus] at hE hi ⊢
  refine (bad_edges hE hi (show 0 < c / 4 by positivity)
    (show 0 ≤ r * √β * ℓ / 2 by positivity) (edge_bound hc hs)).trans ?_
  have eq : -(c / 4) * (r * √β * ℓ / 2 / 2) ^ 2 = -(c * (r * ℓ) ^ 2 / 64) * β := by
    linear_combination -(c * r ^ 2 * ℓ ^ 2 / 64) * Real.sq_sqrt hb.le
  rw [eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hedge (integral_nonneg fun _ => (Real.exp_pos _).le)

end LJ.Exp.Trial
