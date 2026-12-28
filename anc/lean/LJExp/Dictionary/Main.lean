import LJExp.Dictionary.Canonical
import LJExp.Dictionary.Uniform
import LJExp.Comparison.Canonical

/-!
# Fixed-`N` dictionary for the canonical comparison

`canonical m n β s L` uses the prescribed density parameter `s` and
has no excess cutoff. `canonical_sites` describes its exact domains.
The code geometry `p` is independent of the particle number and spacing;
`parameters` allows arbitrary smallness and collar thresholds.

* `canonical_of_log` takes a bound on the log of the unscaled class integral.
* `canonical_slices` takes a tilted vibration bound and a scalar estimate.
* `matched_slices` expresses that scalar estimate using `Comparison.cost`
  and the excess above `l * fBeta`. Its conclusion has the form required
  by `Comparison.canonical_from_slices`. That next step adds `N/L`.
* `restricted_of_ky` is the alternative for `Comparison.restrictedWeight`.

For a class `c`, the only coordinates integrated are `c.Space`. Its `c.X`
is `Comparison.split` inverted with the fixed coordinates `c.a`. The
full mean is `c.Y`, `c.T` extends a free variation by zero. `Fiber.Facts`
is supplied by the reduction; in particular `f.atMean hz`, `f.energy`,
`f.injective`, `f.square` and `f.uniform_length` need no static estimate.
-/

open Function MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Dictionary
open LJ LJ.Local

variable {N : ℕ} {m n β s L tp R ε θ γ κ D : ℝ} {χ : ℝ → ℝ}

/-- At matched density, the remaining cost at the mean is multiplied by
`β`. `E` is the upper error in the centred vibration integral over the
free variables, relative to `l * fBeta`. The reward is tested at `X z`. -/
def MatchedClass (m n β s L : ℝ) (p : Geometry) (χ : ℝ → ℝ) (κ R ε θ γ D : ℝ)
    (c : Fiber N) : Prop :=
  let d := canonical m n β s L
  let f := fBeta m n χ κ β (ell m n s)
  ∃ E : ℝ, c.TiltBound d p χ κ (c.l*f + E) ∧
    ∀ z ∈ c.sites d p,
      E + c.k * (Real.log β - f) + Real.log 2 * c.w.val.length + γ*c.k +
        β*θ*(defectCount m n (ell m n s) R ε (Local.square 0 L) (cf (c.X z))).toReal ≤
      β * Comparison.cost m n s L (c.Y d p) + D

theorem matched_slices (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hs : 1 < s) (hL : 1 ≤ L)
    (hN : rT m n s = Comparison.densityBox m n L N)
    (p : Geometry) (hχ : IsCutoff χ) (hk : 0 < κ) (hr : p.δ/(1-p.δ) ≤ κ)
    (hc : ∀ c : Fiber N, c.Facts (canonical m n β s L) p →
      MatchedClass m n β s L p χ κ R ε θ γ D c) :
    Comparison.Slices (rewardWeight m n β 0 (ell m n s) R ε θ L N) L γ
      (N * Comparison.siteFree m n χ κ β s + D) := by
  apply canonical_of_ky hn hm hb hs hL p hχ hk hr
  intro c f
  obtain ⟨E,hE,hu⟩ := hc c f
  refine ⟨_,hE,fun z hz => ?_⟩
  have he := hu z hz
  rw [Comparison.matched_energy (zero_le_one.trans hL) hN] at he
  have hkl : (c.k:ℝ) + c.l = N := by exact_mod_cast c.counts
  simp only [Comparison.siteFree,price,defects,Box.ℓ,canonical,zero_mul,sub_zero] at he ⊢
  linarith only [he,congrArg (fun u : ℝ => u *
    (fBeta m n χ κ β (ell m n s) - Real.log β)) hkl]

/-- Separated inputs for the comparison theorem and the cost calculation.
The latter may take the class sample and use `f.atMean hz` directly. -/
theorem matched_slices_of_bound (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (hs : s ∈ Ioo 1 tp) (hL : 1 ≤ L) (hN : rT m n s = Comparison.densityBox m n L N)
    (p : Geometry) (hχ : IsCutoff χ) (hk : 0 < κ) (hr : p.δ/(1-p.δ) ≤ κ)
    (E : Fiber N → ℝ)
    (hv : ∀ c : Fiber N, c.Facts (canonical m n β s L) p →
      c.TiltBound (canonical m n β s L) p χ κ (c.l * fBeta m n χ κ β (ell m n s) + E c))
    (hu : ∀ c : Fiber N, c.Facts (canonical m n β s L) p →
      ∀ z ∈ c.sites (canonical m n β s L) p,
        E c + c.k * (Real.log β - fBeta m n χ κ β (ell m n s)) +
          Real.log 2 * c.w.val.length + γ*c.k +
          β*θ*(defectCount m n (ell m n s) R ε (Local.square 0 L) (cf (c.X z))).toReal ≤
        β * Comparison.cost m n s L (c.Y (canonical m n β s L) p) + D) :
    Comparison.Slices (rewardWeight m n β 0 (ell m n s) R ε θ L N) L γ
      (N * Comparison.siteFree m n χ κ β s + D) :=
  matched_slices hn hm hb hs.1 hL hN p hχ hk hr fun c f => ⟨E c,hv c f,hu c f⟩

end LJ.Exp.Dictionary
