import LJExp.Dictionary.Reduction

/-! # The full canonical integral at a fixed comparison spacing

Here `s` is a free real parameter. Unlike the restricted route, *all*
injective configurations in the square enter the cover, including those
of arbitrarily high energy. The chemical potential is zero.
-/

open Function MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Dictionary
open LJ LJ.Local

variable {N : ℕ} {m n β s L R ε θ U γ κ : ℝ} {χ : ℝ → ℝ} {p : Geometry}

theorem canonical_sites (c : Fiber N) (p : Geometry) (m n β s L : ℝ) :
    c.sites (canonical m n β s L) p =
      {z | Injective (c.X z) ∧ (∀ i, c.X z i ∈ Local.square 0 L) ∧
        Labels.Physical (fixed c.s) (ell m n s) p.τ p.τ₀ p.r p.δ c.w.val (c.X z)} := by
  ext z
  exact ⟨fun hz => ⟨hz.1.1,hz.1.2.1,hz.2⟩,fun hz => ⟨⟨hz.1,hz.2.1,Or.inl rfl⟩,hz.2.2⟩⟩

lemma canonical_regime (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hs : 1 < s) (hL : 1 ≤ L) :
    Regime (canonical m n β s L) := ⟨hn,hm,hb,hs,hL⟩

theorem canonical_of_log (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hs : 1 < s) (hL : 1 ≤ L)
    (p : Geometry) (hc : ∀ c : Fiber N, c.Facts (canonical m n β s L) p →
      LogEstimate (canonical m n β s L) p 0 R ε θ γ U c) :
    Comparison.Slices (rewardWeight m n β 0 (ell m n s) R ε θ L N) L γ U :=
  slices_of_log (canonical_regime hn hm hb hs hL) p
    (fun _ _ _ _ => Or.inl rfl) (fun _ _ => le_rfl) hc

theorem canonical_of_ky (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hs : 1 < s) (hL : 1 ≤ L)
    (p : Geometry) (hχ : IsCutoff χ) (hk : 0 < κ) (hr : p.δ/(1-p.δ) ≤ κ)
    (hc : ∀ c : Fiber N, c.Facts (canonical m n β s L) p →
      KYEstimate (canonical m n β s L) p χ κ 0 R ε θ γ U c) :
    Comparison.Slices (rewardWeight m n β 0 (ell m n s) R ε θ L N) L γ U :=
  canonical_of_log hn hm hb hs hL p fun c f =>
    (hc c f).log_estimate (canonical_regime hn hm hb hs hL) f hχ hk hr

/-- Separate the vibrational comparison from the scalar accounting.
`J` may depend on the entire class, including its actual barycentre.
The second premise is pointwise in the *sample* for the defect reward. -/
theorem canonical_slices (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hs : 1 < s) (hL : 1 ≤ L)
    (p : Geometry) (hχ : IsCutoff χ) (hk : 0 < κ) (hr : p.δ/(1-p.δ) ≤ κ)
    (J : Fiber N → ℝ)
    (hv : ∀ c : Fiber N, c.Facts (canonical m n β s L) p →
      c.TiltBound (canonical m n β s L) p χ κ (J c))
    (hu : ∀ c : Fiber N, c.Facts (canonical m n β s L) p →
      ∀ z ∈ c.sites (canonical m n β s L) p,
      J c - c.l * Real.log β - β * Gen.energy m n (c.Y (canonical m n β s L) p) +
        β*θ*(defectCount m n (ell m n s) R ε (Local.square 0 L) (cf (c.X z))).toReal +
        Real.log 2 * c.w.val.length + γ*c.k ≤ U) :
    Comparison.Slices (rewardWeight m n β 0 (ell m n s) R ε θ L N) L γ U := by
  refine canonical_of_ky hn hm hb hs hL p hχ hk hr fun c f =>
    ⟨J c,hv c f,fun z hz => ?_⟩
  rw [zero_mul,sub_zero,price,mul_comm _ (Real.log 2)]
  exact hu c f z hz

end LJ.Exp.Dictionary
