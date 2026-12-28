import LJExp.Pinned.Dirichlet
import LJExp.Pinned.Midpoint

/-! # A signed perturbation bound on a pinned lattice

Compare on the full torus before integrating over the complement. The
first variation is a signed expectation in the original torus ensemble.
The remainder is quadratic in the bondwise coefficients `σ`. The
calculation uses no interpolation of covariances between two ensembles.
-/

open MeasureTheory Finset
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration

variable {M : ℕ} [NeZero M] {m n κ β ℓ c A B : ℝ} {χ : ℝ → ℝ}

def squareCost (n : ℝ) (σ : NZ → Tor M → ℝ) :=
  ∑ v ∈ cut M, ∑ i, Vibration.wt n v * σ v i ^ 2

def penalty (n : ℝ) (σ : NZ → Tor M → ℝ) (u : Tor M → Plane) :=
  ∑ v ∈ cut M, ∑ i, Vibration.wt n v * σ v i ^ 2 *
    (‖u (i+offset M v.1)‖^2 + ‖u i‖^2)

def pairTerm (n : ℝ) (σ : NZ → Tor M → ℝ) (u w : Tor M → Plane) :=
  ∑ v ∈ cut M, ∑ i, Vibration.wt n v * (σ v i * ‖diff u v.1 i‖ * ‖diff w v.1 i‖)

def stepSize (n c : ℝ) := c / (8 * (weightSum n + 1))

lemma stepSize_pos (n : ℝ) (hc : 0 < c) : 0 < stepSize n c := by
  have := weightSum_nonneg n
  unfold stepSize; positivity

lemma penalty_mean {T : (Tor M → Plane) → ℝ} (h : Moments T B) (n : ℝ) (σ : NZ → Tor M → ℝ) :
    Mean (density T) (penalty n σ) (squareCost n σ * (2*B) * part T) := by
  refine (Mean.sum (cut M) fun v => Mean.sum univ fun i =>
    ((h.site (i+offset M v.1)).add (h.site i)).mul
      (mul_nonneg (wt_pos n v).le (sq_nonneg (σ v i)))).mono (le_of_eq ?_)
  simp only [squareCost,sum_mul]
  exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => by ring

lemma young (hn : 2 < n) (hc : 0 < c) (σ : NZ → Tor M → ℝ) (u w : Tor M → Plane) :
    pairTerm n σ u w ≤ c/8 * gradSq w + (stepSize n c)⁻¹ * penalty n σ u := by
  let a := stepSize n c
  have ha := stepSize_pos n hc
  have h₁ : a * weightSum n ≤ c/8 := by
    have h : 0 < weightSum n+1 := by linarith [weightSum_nonneg n]
    unfold a stepSize; field_simp; linarith
  have h₂ : a * (∑ v ∈ cut M, ∑ i, Vibration.wt n v * ‖diff w v.1 i‖^2) ≤ c/8 * gradSq w :=
    (mul_le_mul_of_nonneg_left (weighted_le hn _ w) ha.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₁ (gradSq_nonneg w))
  refine le_trans ?_ (add_le_add h₂ le_rfl)
  simp only [pairTerm,penalty,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun v _ => sum_le_sum fun i _ => ?_
  have h₃ : σ v i * ‖diff u v.1 i‖ * ‖diff w v.1 i‖ ≤ a * ‖diff w v.1 i‖^2 +
      a⁻¹ * (σ v i ^ 2 * (‖u (i+offset M v.1)‖^2 + ‖u i‖^2)) := by
    have h₄ := mul_le_mul_of_nonneg_left (norm_sq_sub_le (u (i+offset M v.1)) (u i))
      (sq_nonneg (σ v i))
    have h₅ := sq_nonneg (a * ‖diff w v.1 i‖ - σ v i * ‖diff u v.1 i‖)
    have ha' : 0 < a := ha
    field_simp
    unfold diff at *
    linarith only [h₄,h₅,sq_nonneg (a * ‖w (i+offset M v.1) - w i‖)]
  exact (mul_le_mul_of_nonneg_left h₃ (wt_pos n v).le).trans_eq (by unfold a; ring)

lemma torus_midpoint (hs : ∀ u v : Tor M → Plane, c * gradSq v ≤
    Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u)
    (x y : Tor M → Plane) :
    let T := Vibration.energy m n χ κ β ℓ M
    c/4 * gradSq (x-y) ≤ T x + T y - 2 * T ((2:ℝ)⁻¹ • (x+y)) := by
  let u := (2:ℝ)⁻¹ • (x+y)
  let v := (2:ℝ)⁻¹ • (x-y)
  have ex : u + v = x := by unfold u v; module
  have ey : u - v = y := by unfold u v; module
  have h₁ := hs u v
  have h₂ := congrArg (mass M * ·) (mass_second u v)
  rw [ex,ey] at h₁ h₂
  have e (p i) : ‖diff (x-y) p i‖^2 = 4 * ‖diff v p i‖^2 := by
    rw [show diff (x-y) p i = (2:ℝ) • diff v p i by
      simp only [diff,v,Pi.smul_apply]; module, norm_smul,Real.norm_of_nonneg (by norm_num),mul_pow]
    ring
  have he : gradSq (x-y) = 4*gradSq v := by simp only [gradSq,e,← mul_sum,mul_add]
  intro T
  change _ ≤ T x + T y - 2*T u
  rw [he]
  unfold T Vibration.energy
  linarith only [h₁,h₂,mul_nonneg (mass_pos M).le (massSq_nonneg v)]

def average (T f : (Tor M → Plane) → ℝ) := (∫ u, f u ∂density T) / part T

theorem torus_perturb (hn : 2 < n) (hc : 0 < c)
    (hs : ∀ u v : Tor M → Plane, c * gradSq v ≤
      Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u)
    (h : Moments (Vibration.energy m n χ κ β ℓ M) B)
    (σ : NZ → Tor M → ℝ) {Δ : (Tor M → Plane) → ℝ}
    (hd : Continuous Δ) (hi : Integrable Δ (density (Vibration.energy m n χ κ β ℓ M)))
    (hosc : ∀ x y, Δ y - Δ x ≤ c/8 * gradSq (x-y) + pairTerm n σ y (x-y)) :
    let T := Vibration.energy m n χ κ β ℓ M
    (∫⁻ x, ee (-(T x + Δ x))) ≤ ee (Real.log (part T) +
      (-average T Δ + (stepSize n c)⁻¹ * (squareCost n σ * (2*B)))) := by
  intro T
  have h₁ : Mean (density T) (fun x => -Δ x) (-average T Δ * part T) := by
    refine ⟨hi.neg,?_⟩
    rw [integral_neg, average, neg_mul, div_mul_cancel₀ _ h.pos.ne']
  have h₂ := (penalty_mean h n σ).mul (inv_pos.mpr (stepSize_pos n hc)).le
  have h₃ : Continuous (penalty n σ) := by unfold penalty; fun_prop
  refine midpoint_upper h (h.cont.add hd) (hd.neg.add (h₃.const_mul _))
    ((h₁.add h₂).mono (le_of_eq (by unfold T; ring))) ?_
  intro x y
  change 2 * T _ ≤ (T x + Δ x) + T y + (-Δ y + (stepSize n c)⁻¹ * penalty n σ y)
  have ht : c/4 * gradSq (x-y) ≤ T x + T y - 2*T ((2:ℝ)⁻¹ • (x+y)) := torus_midpoint hs x y
  linarith only [ht,hosc x y,young hn hc σ y (x-y)]

/-- An upper estimate allowing a bulk perturbation supported on the free set.
The first-order correction is computed in the full torus law. -/
theorem perturbed_cut (P : Tor M → Prop) [DecidablePred P] [Nonempty (Subtype (outside P))]
    (hn : 2 < n) (hc : 0 < c) (hA : 0 ≤ A) (hw : BondBound m n χ κ β ℓ A)
    (hs : ∀ u v : Tor M → Plane, c * gradSq v ≤
      Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u)
    (hT : Moments (Vibration.energy m n χ κ β ℓ M) (momentConst (coeff c M)))
    {J δ : Field P → ℝ} (hj : Continuous J) (hδ : Continuous δ)
    (h₀ : ∀ x, c * gradSq (extend P x) ≤ J x)
    (h₁ : ∀ x y, c * gradSq (extend P y) ≤ J (x+y) + J (x-y) - 2 * J x)
    (herr : ∀ x, Kper m n χ κ β ℓ M (extend P x) + δ x ≤ J x + face P n A x)
    (σ : NZ → Tor M → ℝ)
    (hi : Integrable (δ ∘ take P 0) (density (Vibration.energy m n χ κ β ℓ M)))
    (hosc : ∀ x y, δ (take P 0 y) - δ (take P 0 x) ≤
      c/8 * gradSq (x-y) + pairTerm n σ y (x-y)) :
    ∃ L : Field P →L[ℝ] ℝ,
      (∫⁻ x, ee (-(J x + L x))) ≤ ee (count P * free m n χ κ β ℓ M -
        average (Vibration.energy m n χ κ β ℓ M) (δ ∘ take P 0) +
        (10*A*crossing P n + 5000*count P/(M:ℝ)^2 +
          2*(stepSize n c)⁻¹ * squareCost n σ) * (factor c * H M)) := by
  have ht : Continuous (take P 0) := continuous_pi fun _ => continuous_apply _
  have hz := torus_perturb hn hc hs hT σ (hδ.comp ht) hi hosc
  obtain ⟨L,hL⟩ := dirichlet_shift P hc hA hw hT hδ.measurable hz hj h₀ h₁ herr
  refine ⟨L,hL.trans_eq (congrArg ee ?_)⟩
  rw [moment_eq]
  ring

end LJ.Exp.Pinned
