import LJExp.Dictionary.Mean
import LJExp.Comparison.Barycenter

/-! # A centred comparison on one physical class

`Y` is the actual Boltzmann mean. `T` inserts zero displacements at
the fixed sites, so `K` includes exactly the full-space pair terms of
`Comparison.vibrationEnergy` evaluated on that subspace. No assertion
of global separation of the fixed particles is needed here.
-/

open Function MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Dictionary
open LJ LJ.Local

variable {N : ℕ} {d : Box} {p : Geometry} {κ : ℝ} {χ : ℝ → ℝ}

namespace Fiber
variable (c : Fiber N)

def K (d : Box) (p : Geometry) (χ : ℝ → ℝ) (κ : ℝ) (v : c.Space) :=
  Comparison.vibrationEnergy d.m d.n χ κ d.β (c.Y d p) (c.T v)

def tilted (d : Box) (p : Geometry) (χ : ℝ → ℝ) (κ : ℝ) (B : c.Space →L[ℝ] ℝ) :=
  ∫⁻ v, ENNReal.ofReal (Real.exp (-(c.K d p χ κ v + B v)))

/-- Arbitrarily good tilts suffice, so an infimum need not be attained.
Using an exponential bound avoids a `log ⊤` or `log 0` convention. -/
def TiltBound (d : Box) (p : Geometry) (χ : ℝ → ℝ) (κ J : ℝ) :=
  ∀ η : ℝ, 0 < η → ∃ B : c.Space →L[ℝ] ℝ,
    c.tilted d p χ κ B ≤ ENNReal.ofReal (Real.exp (J+η))

lemma tilt_of_one {J : ℝ} {B : c.Space →L[ℝ] ℝ}
    (hb : c.tilted d p χ κ B ≤ ENNReal.ofReal (Real.exp J)) : c.TiltBound d p χ κ J :=
  fun _ he => ⟨B,hb.trans (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (le_add_of_nonneg_right he.le)))⟩

/-- All of these facts are conclusions for a positive-volume class. -/
structure Facts (d : Box) (p : Geometry) : Prop where
  positive : volume (c.sites d p) ≠ 0
  law : Law (c.sites d p) (c.g d)
  injective : Injective (c.Y d p)
  square : ∀ i, c.Y d p i ∈ LowStatement.squareBox d.L
  mean : ∀ z ∈ c.sites d p, c.MeanGeometry d p z
  center : c.y d p = Comparison.meanPoint (c.sites d p) (c.g d)

theorem facts (h : Regime d) (hv : volume (c.sites d p) ≠ 0) : c.Facts d p := by
  have hl := c.integrals h hv
  exact ⟨hv,hl,c.mean_injective h hl hv,c.mean_square hl,fun _ => c.mean_geometry h hl,
    hl.mean_eq⟩

variable {c}

theorem Facts.atMean (f : c.Facts d p) {z : c.Space} (hz : z ∈ c.sites d p) :
    Labels.AtMean (fixed c.s) p.τ p.τ₀ p.q p.r p.δ (aLJ/d.ℓ*2) d.L c.w.val
      (Gen.resc d.ℓ (c.X z)) (Gen.resc d.ℓ (c.Y d p)) := (f.mean z hz).1

lemma Facts.length (f : c.Facts d p) :
    (c.w.val.length : ℝ) ≤ Labels.codeConst (aLJ/d.ℓ*2) p.δ * Real.log (2*d.L) *
      (c.k + Labels.strain p.q (Gen.resc d.ℓ (c.Y d p))) := by
  obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero f.positive
  have h := (f.atMean hz).length
  rw [k_eq] at h
  exact h

lemma Facts.energy (f : c.Facts d p) (h : Regime d) (hχ : IsCutoff χ)
    (hk : 0 < κ) (hr : p.δ/(1-p.δ) ≤ κ) {z : c.Space} (hz : z ∈ c.sites d p) :
    c.K d p χ κ (√d.β • (z-c.y d p)) =
      d.β * (Gen.energy d.m d.n (c.X z) - Gen.energy d.m d.n (c.Y d p) -
        Comparison.linearTerm d.m d.n (c.Y d p) (c.T (z-c.y d p))) := by
  rw [K,map_smul,Comparison.exact_change hχ hk h.hb f.injective
    (c.cutoff hr (f.mean z hz)),c.perturb]

theorem Facts.centered (f : c.Facts d p) (h : Regime d) (hχ : IsCutoff χ)
    (hk : 0 < κ) (hr : p.δ/(1-p.δ) ≤ κ) (B : c.Space →L[ℝ] ℝ) :
    ENNReal.ofReal (c.Z d p) ≤
      ENNReal.ofReal (Real.exp (0 - d.β*Gen.energy d.m d.n (c.Y d p) -
        c.l*Real.log d.β)) * c.tilted d p χ κ B := by
  obtain ⟨hi,hz⟩ := f.law.centered
  rw [Z,f.law.partition]
  refine Comparison.class_bound (Y := c.Y d p) (y := c.y d p) (m := d.m) (n := d.n)
    (U := 0) c.T hχ hk h.hb f.law.measurable f.law.finite
    (fun z _ => (f.law.positive z).le) hi hz f.injective
    (fun z hz => c.cutoff hr (f.mean z hz)) ?_ B
  intro z _
  rw [c.perturb]; exact le_rfl

/-- `log Z` includes the unscaled LJ energy. The factor from the
two-dimensional change of variables is exactly `-l log β`. -/
theorem Facts.log_le (f : c.Facts d p) (h : Regime d) (hχ : IsCutoff χ)
    (hk : 0 < κ) (hr : p.δ/(1-p.δ) ≤ κ) {J : ℝ} (hj : c.TiltBound d p χ κ J) :
    Real.log (c.Z d p) ≤ J - d.β * Gen.energy d.m d.n (c.Y d p) - c.l * Real.log d.β := by
  by_contra! hn
  let η := (Real.log (c.Z d p) - (J - d.β * Gen.energy d.m d.n (c.Y d p)
    - c.l * Real.log d.β))/2
  obtain ⟨B,hB⟩ := hj η (by unfold η; linarith)
  have he := (f.centered h hχ hk hr B).trans (mul_le_mul_right hB _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at he
  have hl := (Real.log_le_iff_le_exp (show 0 < c.Z d p from f.law.pos)).mpr he
  unfold η at hl
  linarith

end Fiber
end LJ.Exp.Dictionary
