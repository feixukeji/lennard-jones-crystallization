import LJExp.Comparison.Trim
import LJExp.Dictionary.Main

/-!
# The centred integral on the retained sites

Deletion is determined by the word. Relabel the retained sites in any
order. In the Boltzmann density the constant term is the energy of the
entire mean configuration, including the deleted sites. Only the
vibrational integral is evaluated on the smaller set.
-/

open MeasureTheory Set Function
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Dictionary.Fiber
open LJ LJ.Local LJ.Low Comparison

variable {N M : ℕ} {c : Fiber N} {d : Box} {p : Geometry} {χ : ℝ → ℝ} {κ J : ℝ}

abbrev Survivors (c : Fiber N) (d : Box) (p : Geometry) (z : c.Space) :=
  Labels.Kept p.τ₀ (Gen.resc d.ℓ (c.X z))

def retained (c : Fiber N) (j : Fin M → Fin N) :
    c.Space →L[ℝ] (Fin M → Plane) :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (j i)).comp c.T

lemma kept_energy (h : Regime d) {z₀ z : c.Space} (hz₀ : z₀ ∈ c.sites d p)
    (hz : z ∈ c.sites d p) (e : Fin M ≃ c.Survivors d p z₀)
    (v : Fin N → Plane) :
    Gen.energy d.m d.n (v ∘ (Subtype.val ∘ e)) =
      HF d.m d.n (Labels.restrictTo p.τ₀ (Gen.resc d.ℓ (c.X z)) v) := by
  let g : Fin M ≃ c.Survivors d p z := e.trans (Equiv.subtypeEquivRight
    (Labels.kept_same p.ok hz₀.2 hz.2))
  rw [← HF_energy h.hn h.hm, ← HF_comp d.m d.n g]
  rfl

def keptTilt (c : Fiber N) (d : Box) (p : Geometry) (χ : ℝ → ℝ) (κ : ℝ)
    (j : Fin M → Fin N) (B : c.Space →L[ℝ] ℝ) :=
  ∫⁻ v, ENNReal.ofReal (Real.exp (-(vibrationEnergy d.m d.n χ κ d.β
    (c.Y d p ∘ j) (c.retained j v) + B v)))

def Budget (c : Fiber N) (d : Box) (p : Geometry) : Prop :=
  ∀ z ∈ c.sites d p,
    |removedCost d.m d.n d.ℓ p.τ₀ (fixed c.s) (c.X z) (c.Y d p)| ≤
      cost d.m d.n d.t d.L (c.Y d p) / 4

lemma Facts.kept_exp (f : c.Facts d p) (h : Regime d) (hχ : IsCutoff χ)
    (hk : 0 < κ) (hr : p.δ/(1-p.δ) ≤ κ) (hc : c.Budget d p)
    {z₀ : c.Space} (hz₀ : z₀ ∈ c.sites d p) (e : Fin M ≃ c.Survivors d p z₀)
    (B : c.Space →L[ℝ] ℝ) :
    ENNReal.ofReal (c.Z d p) ≤
      ENNReal.ofReal (Real.exp (d.β * (cost d.m d.n d.t d.L (c.Y d p)/4 -
        Gen.energy d.m d.n (c.Y d p)) - c.l * Real.log d.β)) *
        c.keptTilt d p χ κ (Subtype.val ∘ e) B := by
  let j := Subtype.val ∘ e
  let Y := c.Y d p
  let r := cost d.m d.n d.t d.L Y / 4
  let U := d.β * (r - Gen.energy d.m d.n Y + Gen.energy d.m d.n (Y ∘ j))
  have hj : Injective j := Subtype.val_injective.comp e.injective
  have hT (z : c.Space) : Y ∘ j + c.retained j (z - c.y d p) = c.X z ∘ j :=
    congrArg (fun v => v ∘ j) (c.perturb d p z)
  have hw (z) (hz : z ∈ c.sites d p) :
      c.g d z ≤ Real.exp (U - d.β * Gen.energy d.m d.n (Y ∘ j + c.retained j (z - c.y d p))) := by
    have h₁ := removal_identity d.m d.n p.ok
      (show fixed c.s = Labels.border p.τ p.r (Gen.resc d.ℓ (c.X z)) from
        Labels.Labelled.border_eq hz.2) (c.X_same z (c.y d p))
    rw [HF_energy h.hn h.hm, HF_energy h.hn h.hm,
      ← kept_energy h hz₀ hz e, ← kept_energy h hz₀ hz e] at h₁
    have h₂ : Gen.energy d.m d.n Y - Gen.energy d.m d.n (Y ∘ j) +
        Gen.energy d.m d.n (c.X z ∘ j) - r ≤ Gen.energy d.m d.n (c.X z) := by
      change Gen.energy d.m d.n (c.X z) - Gen.energy d.m d.n Y =
        Gen.energy d.m d.n (c.X z ∘ j) - Gen.energy d.m d.n (Y ∘ j) +
        removedCost d.m d.n d.ℓ p.τ₀ (fixed c.s) (c.X z) Y at h₁
      unfold r
      unfold Y at h₁ ⊢
      linarith only [h₁, (abs_le.mp (hc z hz)).1]
    rw [hT, g, Real.exp_le_exp]
    unfold U
    linarith only [mul_le_mul_of_nonneg_left h₂ h.hb.le]
  obtain ⟨hi,hz⟩ := f.law.centered
  have h₃ := class_bound (m := d.m) (n := d.n) (Y := Y ∘ j) (c.retained j)
    hχ hk h.hb f.law.measurable f.law.finite (fun z _ => (f.law.positive z).le)
    hi hz (f.injective.comp hj) (fun z h₄ i k => c.cutoff hr (f.mean z h₄) (j i) (j k)) hw B
  rw [Z, f.law.partition]
  have he : U - d.β * Gen.energy d.m d.n (Y ∘ j) = d.β * (r - Gen.energy d.m d.n Y) := by
    unfold U; ring
  rw [he] at h₃
  exact h₃

lemma Facts.kept_log (f : c.Facts d p) (h : Regime d) (hχ : IsCutoff χ)
    (hk : 0 < κ) (hr : p.δ/(1-p.δ) ≤ κ) (hc : c.Budget d p)
    {z₀ : c.Space} (hz₀ : z₀ ∈ c.sites d p) (e : Fin M ≃ c.Survivors d p z₀)
    (ht : ∀ η : ℝ, 0 < η → ∃ B, c.keptTilt d p χ κ (Subtype.val ∘ e) B ≤
        ENNReal.ofReal (Real.exp (J+η))) :
    Real.log (c.Z d p) ≤ J + d.β * (cost d.m d.n d.t d.L (c.Y d p)/4 -
      Gen.energy d.m d.n (c.Y d p)) - c.l * Real.log d.β := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨B,hB⟩ := ht _ hη
  have hu := (f.kept_exp h hχ hk hr hc hz₀ e B).trans (mul_le_mul_right hB _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hu
  exact ((Real.log_le_iff_le_exp (show 0 < c.Z d p from f.law.pos)).mpr hu).trans_eq (by ring)

end LJ.Exp.Dictionary.Fiber
