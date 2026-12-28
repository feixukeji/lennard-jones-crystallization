import LJExp.Comparison.Kept
import LJExp.Comparison.Matched

/-! # The remaining vibrational estimate and its scalar costs -/

open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Comparison
open LJ LJ.Local Dictionary

variable {m n β s tp κ L R ε J α A H : ℝ} {χ : ℝ → ℝ}
    {N : ℕ} {p : Geometry} {c : Fiber N}

def strainCost (c : Fiber N) (d : Box) (p : Geometry) :=
  (c.k : ℝ) + Labels.strain p.q (Gen.resc d.ℓ (c.Y d p))

/-- The upper comparison of vibrational integrals needed after removing
the second set of marked failures. The pressure, reward and word length
do not enter this estimate. -/
def Vibrations (d : Box) (p : Geometry) (χ : ℝ → ℝ) (κ J D : ℝ) (c : Fiber N) : Prop :=
  ∃ (z : c.Space) (_ : z ∈ c.sites d p) (M : ℕ) (e : Fin M ≃ c.Survivors d p z),
    ∀ η : ℝ, 0 < η → ∃ B, c.keptTilt d p χ κ (Subtype.val ∘ e) B ≤
      ENNReal.ofReal (Real.exp (c.l * fBeta d.m d.n χ κ d.β d.ℓ +
        J * Real.log (2*d.L) * strainCost c d p + D + η))

private lemma cost_arithmetic {Z E k l S f z w D g : ℝ}
    (hb : 0 < β) (hk : 0 ≤ k) (hS : k ≤ S) (hE : 0 ≤ E)
    (hl : 0 ≤ Real.log (2*L)) (hf : Real.log β - f ≤ 2 * Real.log (2*L))
    (hN : k + l = N)
    (hZ : Z ≤ l*f + J * Real.log (2*L) * S + D +
      β * (E/4 - (E + N*g)) - l * Real.log β)
    (hw : Real.log 2 * w + 3*α*β*k + α*β*z + (J+2) * Real.log (2*L) * S ≤ β*E/2) :
    Z + β*α*z + w*Real.log 2 + 3*α*β*k ≤ N*(f - Real.log β - β*g) + D := by
  have h₁ := mul_le_mul_of_nonneg_left hf hk
  have h₂ := mul_le_mul_of_nonneg_left hS hl
  linarith only [hZ,hw,h₁,h₂,mul_nonneg hb.le hE,congrArg (fun a => a*(f-Real.log β)) hN]

def Charges (d : Box) (p : Geometry) (R ε H : ℝ) (c : Fiber N) : Prop :=
  ∀ z ∈ c.sites d p, strainCost c d p + defects d R ε (c.X z) ≤
    H * cost d.m d.n d.t d.L (c.Y d p)

lemma class_price {D : ℝ} (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (hs : s ∈ Ioo 1 tp) (hL : 1 ≤ L) (hN : rT m n s = densityBox m n L N)
    (hχ : IsCutoff χ) (hk : 0 < κ) (hr : p.δ/(1-p.δ) ≤ κ)
    (hf : Real.log β - fBeta m n χ κ β (ell m n s) ≤ 2 * Real.log (2*L))
    (ha : 0 < α) (hl : L ≤ Real.exp (α * β)) (hlog : Real.log 2 ≤ α * β)
    (hJ : 0 < J) (hH : 0 < H)
    (hsmall : (2 * coefficient m n tp p.δ * Real.log 2 + 3 + 2*(J+2) + 1) * α * H ≤ 1/2)
    (f : c.Facts (canonical m n β s L) p)
    (hcost : Charges (canonical m n β s L) p R ε H c)
    (hrem : c.Budget (canonical m n β s L) p)
    (hv : Vibrations (canonical m n β s L) p χ κ J D c) :
    LogEstimate (canonical m n β s L) p 0 R ε α (3*α*β)
      (N * siteFree m n χ κ β s + D) c := by
  let d := canonical m n β s L
  have h := canonical_regime hn hm hb hs.1 hL
  obtain ⟨z₀,hz₀,M,e,he⟩ := hv
  have hZ := f.kept_log h hχ hk hr hrem hz₀ e he
  have hE := static_nonneg hn hm hs.1 (zero_le_one.trans hL) f.injective f.square
  have heq : Gen.energy m n (c.Y d p) = cost m n s L (c.Y d p) + N*eT m n s := by
    rw [matched_energy (zero_le_one.trans hL) hN, sub_add_cancel]
  have hcount : (c.k : ℝ) + c.l = N := by exact_mod_cast c.counts
  have hlen := f.uniform_length h hs.2.le
  intro z hz
  have hz₀' : 0 ≤ defects d R ε (c.X z) := ENNReal.toReal_nonneg
  have hS := Labels.strain_nonneg p.q (Gen.resc d.ℓ (c.Y d p))
  have hu := absorb_code (Nat.cast_nonneg c.k) hS hz₀' hH (coefficient_pos m n tp p.δ)
    (show 0 ≤ J+2 by positivity) ha hb hl hL hlog hsmall hlen (hcost z hz)
  simp only [canonical, Box.ℓ, zero_mul, mul_zero, add_zero, price, siteFree] at hZ ⊢
  simp only [d, canonical] at heq
  rw [heq] at hZ
  exact cost_arithmetic hb (Nat.cast_nonneg c.k) (le_add_of_nonneg_right hS)
    hE (Real.log_nonneg (by linarith)) hf hcount hZ hu

lemma cost_control (hn : 2 < n) (hm : n < m) (hR : 0 < R) (he : 0 < ε) :
    ∃ τmax : ℝ, 0 < τmax ∧ ∀ p : Geometry, p.τ ≤ τmax →
    ∃ H : ℝ, 0 < H ∧ ∀ {β s L : ℝ}, 1 < s → 1 ≤ L →
      ∀ {N : ℕ} {c : Fiber N}, c.Facts (canonical m n β s L) p →
        Charges (canonical m n β s L) p R ε H c := by
  obtain ⟨τ,hτ,hu⟩ := mean_cost hn hm hR he
  refine ⟨τ,hτ,?_⟩
  intro p hp
  obtain ⟨C,hC,h⟩ := hu p.τ p.r p.positive hp p.ok.tau
  refine ⟨C,hC,?_⟩
  intro β s L hs hL N c f z hz
  have h₁ := h (zero_le_one.trans hL) hs hz.1.1 f.injective f.square p.ok.test (f.atMean hz)
  rw [k_eq] at h₁
  exact h₁

lemma trim_control (hn : 2 < n) (hm : n < m) (htp : 1 < tp)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/50) :
    ∃ r : ℝ, 10 ≤ r ∧ ∀ p : Geometry, p.τ₀ = b → r ≤ p.r →
    ∀ {β s L : ℝ}, s ∈ Ioo 1 tp → 1 ≤ L → ∀ {N : ℕ} {c : Fiber N},
      c.Facts (canonical m n β s L) p → c.Budget (canonical m n β s L) p := by
  obtain ⟨r,hr,h⟩ := removal_charge hn hm (ell_pos hn hm (zero_lt_one.trans htp)) hb hb'
  refine ⟨r,hr,?_⟩
  rintro p rfl hp β s L hs hL N c f z hz
  have hl := Vibration.ell_lower hn hm (zero_lt_one.trans hs.1) hs.2.le
  exact h hs.1 hl hp (zero_le_one.trans hL) p.ok f.injective f.square
    (Labels.Labelled.border_eq hz.2) (f.atMean hz)

end LJ.Exp.Comparison
