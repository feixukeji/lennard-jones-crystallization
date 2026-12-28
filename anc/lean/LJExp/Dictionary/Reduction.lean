import LJExp.Dictionary.Cover
import LJExp.Dictionary.Vibration

/-! # Fixed particle number: from a single integral to `Slices`

`d.t` is the comparison branch (called `s` when matching density).
The chemical potential `μ` in the weight is independent of it.
The unscaled class density does not include the chemical potential or
the reward. The latter is evaluated at a sample, not at the mean.
-/

open Function MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Dictionary
open LJ

variable {N : ℕ} {d : Box} {p : Geometry} {χ : ℝ → ℝ}
  {R ε θ μ U γ κ : ℝ} {F : (Fin N → Plane) → ℝ≥0∞}

def defects (d : Box) (R ε : ℝ) (x : Fin N → Plane) :=
  (defectCount d.m d.n d.ℓ R ε (Local.square 0 d.L) (cf x)).toReal

def Supported (d : Box) (F : (Fin N → Plane) → ℝ≥0∞) :=
  ∀ x, Injective x → (∀ i, x i ∈ Local.square 0 d.L) → F x ≠ 0 → InSector d x

def Dominated (d : Box) (μ R ε θ : ℝ) (F : (Fin N → Plane) → ℝ≥0∞) :=
  ∀ x, Admissible d x → F x ≤ rewardWeight d.m d.n d.β μ d.ℓ R ε θ d.L N x

/-- The exact logarithmic inequality sufficient on each non-null fibre. -/
def LogEstimate (d : Box) (p : Geometry) (μ R ε θ γ U : ℝ) (c : Fiber N) : Prop :=
  ∀ z ∈ c.sites d p, Real.log (c.Z d p) + d.β*μ*N +
    d.β*θ*defects d R ε (c.X z) + price c.w.val + γ*c.k ≤ U

/-- A finite upper exponent for the tilted integral, together with the
remaining scalar inequality including the word and fixed-site costs. -/
def KYEstimate (d : Box) (p : Geometry) (χ : ℝ → ℝ) (κ μ R ε θ γ U : ℝ)
    (c : Fiber N) : Prop :=
  ∃ J : ℝ, c.TiltBound d p χ κ J ∧ ∀ z ∈ c.sites d p,
    J - c.l * Real.log d.β - d.β * (Gen.energy d.m d.n (c.Y d p) - μ*N) +
      d.β*θ*defects d R ε (c.X z) + price c.w.val + γ*c.k ≤ U

theorem class_price (hF : Dominated d μ R ε θ F)
    {c : Fiber N} (f : c.Facts d p) (hl : LogEstimate d p μ R ε θ γ U c) :
    (∫⁻ z in c.sites d p, F (c.X z)) ≤ ENNReal.ofReal (Real.exp (bill U γ c)) := by
  let C := bill U γ c - Real.log (c.Z d p)
  have h1 (z) (hz : z ∈ c.sites d p) : F (c.X z) ≤
      ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (c.g d z) := by
    apply (hF _ hz.1).trans
    rw [rewardWeight,Fiber.g,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have e := hl z hz
    unfold defects at e
    unfold C bill
    linarith only [e]
  refine (setLIntegral_mono' f.law.measurable h1).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← f.law.partition]
  change ENNReal.ofReal _ * ENNReal.ofReal (c.Z d p) = _
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have h2 : Real.exp C * c.Z d p = Real.exp (bill U γ c) := by
    have hz : 0 < c.Z d p := f.law.pos
    unfold C
    rw [Real.exp_sub,Real.exp_log hz,div_mul_cancel₀ _ hz.ne']
  rw [h2]

theorem slices_of_log (h : Regime d) (p : Geometry) (hs : Supported d F)
    (hf : Dominated d μ R ε θ F)
    (hc : ∀ c : Fiber N, c.Facts d p → LogEstimate d p μ R ε θ γ U c) :
    Comparison.Slices F d.L γ U :=
  slices_on h p hs fun c hv =>
    let f := c.facts h hv
    class_price hf f (hc c f)

theorem KYEstimate.log_estimate {c : Fiber N} (hv : KYEstimate d p χ κ μ R ε θ γ U c)
    (h : Regime d) (f : c.Facts d p) (hχ : IsCutoff χ) (hk : 0 < κ)
    (hr : p.δ/(1-p.δ) ≤ κ) : LogEstimate d p μ R ε θ γ U c := by
  obtain ⟨J,hJ,hu⟩ := hv
  intro z hz
  linarith only [f.log_le h hχ hk hr hJ,hu z hz]

theorem slices_of_ky (h : Regime d) (p : Geometry)
    (hχ : IsCutoff χ) (hk : 0 < κ) (hr : p.δ/(1-p.δ) ≤ κ)
    (hs : Supported d F) (hf : Dominated d μ R ε θ F)
    (hc : ∀ c : Fiber N, c.Facts d p → KYEstimate d p χ κ μ R ε θ γ U c) :
    Comparison.Slices F d.L γ U :=
  slices_of_log h p hs hf fun c f => (hc c f).log_estimate h f hχ hk hr

lemma weight_dominated (d : Box) (R ε θ : ℝ) :
    Dominated d d.μ R ε θ (d.weight R ε θ N) := by
  intro x _
  rw [Box.weight,Comparison.restrictedWeight]
  split
  · exact le_rfl
  · exact zero_le

/-- The `restrictedWeight` of `Comparison.LabelledUpper` at fixed `N`. -/
theorem restricted_of_ky (h : Regime d) (p : Geometry)
    (hχ : IsCutoff χ) (hk : 0 < κ) (hr : p.δ/(1-p.δ) ≤ κ)
    (hc : ∀ c : Fiber N, c.Facts d p → KYEstimate d p χ κ d.μ R ε θ γ U c) :
    Comparison.Slices (d.weight R ε θ N) d.L γ U :=
  slices_of_ky h p hχ hk hr (fun x _ _ hx => Or.inr (restricted_support d R ε θ x hx))
    (weight_dominated d R ε θ) hc

/-- An alternative sufficient comparison using `k` alone to pay the reward. -/
theorem ky_of_fixed (h : Regime d) (hp : Ready p d.a R ε κ) (hθ : 0 ≤ θ)
    {c : Fiber N} {J : ℝ} (hJ : c.TiltBound d p χ κ J)
    (hu : J - c.l * Real.log d.β - d.β * (Gen.energy d.m d.n (c.Y d p) - μ*N) +
      d.β*θ*c.k + price c.w.val + γ*c.k ≤ U) :
    KYEstimate d p χ κ μ R ε θ γ U c := by
  refine ⟨J,hJ,fun z hz => ?_⟩
  have he : defects d R ε (c.X z) ≤ c.k := defect_le_fixed h hp hz.1.1 hz.2
  linarith only [hu,mul_le_mul_of_nonneg_left he (mul_nonneg h.hb.le hθ)]

end LJ.Exp.Dictionary
