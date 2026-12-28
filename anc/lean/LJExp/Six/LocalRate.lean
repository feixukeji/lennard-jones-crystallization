import LJExp.Six.Probability
import LJExp.TestRate

/-! # A polynomial tail uniform in the small tolerance -/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local

variable {m n μ₁ μ₂ t β q : ℝ} {P : Measure Config}

lemma failure_real {D : ℝ} {L M : ℕ} {ℓ : ℝ} (ha : 0 < Gen.spacing m n)
    (hl : 0 < ℓ) (hD : 2 ≤ D) (hq : q ≤ 1 / 100)
    (hL : 2 * (L + 1 : ℝ) ≤ D * ℓ) (hM : 3 * ℓ ≤ M) (hML : L ≤ M)
    (hs : Stationary P) (hd : density P ≠ ⊤) (z : Plane) :
    P.real (bad ℓ q z) ≤ P.real (void L) +
      (defectDensity m n ℓ (D * Gen.spacing m n) (q/3 * Gen.spacing m n) P).toReal *
        (2 * M + 1 : ℝ)^2 := by
  have := hs.prob
  have h := failure_le ha hl hD hq hL hM hML hs hd
  rw [volume_box] at h
  have h1 : defectDensity m n ℓ (D * Gen.spacing m n) (q/3 * Gen.spacing m n) P ≠ ⊤ :=
    ne_top_of_le_ne_top hd (defect_le_density _ _ _ _ _ _)
  have h2 := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _)] at h2
  rw [Measure.real, bad_shift hs]
  exact h2

lemma void_real {L : ℕ} {A d : ℝ} (hA : 0 < A) (hd : 0 < d) (hb : 0 < β)
    (h : P (void L) ≤ ENNReal.ofReal (A * Real.exp (-d*β))) :
    β * P.real (void L) ≤ A / d := by
  have h1 : P.real (void L) ≤ A * Real.exp (-d*β) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) h
  apply (mul_le_mul_of_nonneg_left h1 hb.le).trans
  rw [neg_mul, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hd]
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d*β)) hA.le]

theorem bad_tail (hn : 2 < n) (hm : n < m)
    (hμ : Gen.e m n < μ₁) (h12 : μ₁ ≤ μ₂) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ β : ℝ in atTop,
      ∀ t : ℝ, 1 < t → muT m n t ∈ Icc μ₁ μ₂ →
      ∀ P : Measure Config, IsGibbs m n β (muT m n t) P →
      ∀ q : ℝ, 0 < q → q ≤ 1 / 100 → ∀ z,
        P.real (bad (ell m n t) q z) * q^2 ≤ B / β := by
  have hu := hμ.trans_le h12
  obtain ⟨L, A, d, hA, hd, hv⟩ := void_bound hn hm hμ
  obtain ⟨l, hl, hf⟩ := spacing_floor hn hm hu
  let D := max 2 (2 * (L + 1 : ℝ) / l)
  have hD : 2 ≤ D := le_max_left _ _
  let a := Gen.spacing m n
  have ha : 0 < a := Gen.spacing_pos hn hm
  let M := max L ⌈3 * a⌉₊
  obtain ⟨C, b, hC, hb, hr⟩ := defect_power hn hm hμ h12 (by positivity : 0 < D * a)
  let V := (2 * M + 1 : ℝ)^2
  have hV : 0 ≤ V := sq_nonneg _
  let W := (a/3)^2
  have hW : 0 < W := by unfold W; positivity
  refine ⟨A / d + C / W * V, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop b] with β hβ t ht hμt P hP q hq hq' z
  have β0 := hb.trans_le hβ
  have hs := gibbsStationary _ _ _ _ hn hm β0 P hP
  have hρ := Low.GB.density_ne_top hn hm (toLowGibbs hn hm β0 hP) hs β0
  have hℓ := ell_pos hn hm (show 0 < t by linarith)
  have hL := (div_le_iff₀ hl).mp (show 2 * (L + 1 : ℝ) / l ≤ D from le_max_right _ _)
  have hM : 3 * a ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right L ⌈3 * a⌉₊))
  have h1 := failure_real ha hℓ hD hq' (hL.trans (mul_le_mul_of_nonneg_left
    (hf t ht hμt.2) (by linarith))) ((mul_le_mul_of_nonneg_left (ell_le hn hm ht.le)
      (by norm_num : (0 : ℝ) ≤ 3)).trans hM) (le_max_left _ _) hs hρ z
  have h2 := void_real hA hd β0 (hv β _ β0.le hμt.1 P hP)
  let E := (defectDensity m n (ell m n t) (D*a) (q/3*a) P).toReal
  have h3 := hr β hβ t ht hμt P hP (q/3*a) (by positivity) (by
    change q/3*a ≤ a/4; nlinarith)
  have h4 : E ≤ C / (β * (q/3*a)^2) := ENNReal.toReal_le_of_le_ofReal (by positivity) h3
  have h5 : β * E * q^2 ≤ C / W := by
    rw [le_div_iff₀ (by positivity)] at h4
    rw [le_div_iff₀ hW]
    unfold W; linarith only [h4]
  have h6 := mul_le_mul_of_nonneg_right h2 (sq_nonneg q)
  have h7 : (A/d) * q^2 ≤ A/d :=
    mul_le_of_le_one_right (by positivity) (by nlinarith)
  change P.real _ ≤ P.real (void L) + E * V at h1
  rw [le_div_iff₀ β0]
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ β*q^2 by positivity), h6, h7,
    mul_le_mul_of_nonneg_right h5 hV]

end LJ.Exp.Six
