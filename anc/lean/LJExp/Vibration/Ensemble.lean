import LJExp.Vibration.Point
import LJExp.Transport.Concentration

/-! # The massive reference ensemble: symmetry, integrability and pointwise curvature -/

open MeasureTheory Set Filter Topology

namespace LJ.Exp.Vibration
open LJ LJ.Low

noncomputable section

variable {M : ℕ} [NeZero M] {m n κ β ℓ c : ℝ} {χ : ℝ → ℝ}

/-- The period is `100 B`, hence the square of the mass is `10000/M²`. -/
def mass (M : ℕ) : ℝ := 10000 / (M : ℝ) ^ 2

lemma mass_pos (M : ℕ) [NeZero M] : 0 < mass M := by
  have : 0 < M := NeZero.pos M
  unfold mass; positivity

def energy (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (M : ℕ) [NeZero M] (u : Tor M → Plane) :=
  Kper m n χ κ β ℓ M u + mass M * massSq u / 2

def weight (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (M : ℕ) [NeZero M] (u : Tor M → Plane) :=
  Real.exp (-energy m n χ κ β ℓ M u)

def Z (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (M : ℕ) [NeZero M] :=
  ∫ u, weight m n χ κ β ℓ M u

def free (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (M : ℕ) [NeZero M] :=
  Real.log (Z m n χ κ β ℓ M) / (M : ℝ) ^ 2

lemma weight_eq (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (M : ℕ) [NeZero M] :
    weight m n χ κ β ℓ M = integrand m n χ κ β ℓ (mass M) M := by
  ext u
  rw [weight, energy, integrand, neg_add', sub_eq_add_neg]; rfl

lemma fB_eq (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (k : ℕ) :
    fB m n χ κ β k ℓ = free m n χ κ β ℓ (100 * (k + 1)) := by
  have e : mass (100 * (k+1)) = ((k : ℝ) + 1)⁻¹ ^ 2 := by
    unfold mass; push_cast; field_simp; ring
  rw [free, Z, weight_eq, e, div_eq_inv_mul, ← inv_pow]
  rfl

/-- Central inversion in a specified site also negates its displacement. -/
def reflect (a : Tor M) (u : Tor M → Plane) (j : Tor M) := -u (a + a - j)

lemma integral_reflect (a : Tor M) (f : (Tor M → Plane) → ℝ) :
    ∫ u, f (reflect a u) = ∫ u, f u := by
  let e := Equiv.subLeft (a + a)
  let T := MeasurableEquiv.piCongrLeft (fun _ : Tor M => Plane) e
  have hT (u : Tor M → Plane) : T (-u) = reflect a u := by
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    have h : T (-u) (e j) = (-u) j := Equiv.piCongrLeft_apply_apply
      (P := fun _ : Tor M => Plane) e (-u) j
    rw [h]
    simp [reflect, e]
  simp_rw [← hT]
  have hn : MeasurePreserving (fun u : Tor M → Plane => -u) :=
    volume_preserving_pi fun _ => Measure.measurePreserving_neg (volume : Measure Plane)
  have : (volume : Measure (Tor M → Plane)).IsNegInvariant := ⟨hn.map_eq⟩
  rw [integral_neg_eq_self (fun u => f (T u))]
  exact (volume_measurePreserving_piCongrLeft (fun _ => Plane) e).integral_comp' f

lemma energy_reflect (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (a : Tor M) (u : Tor M → Plane) :
    energy m n χ κ β ℓ M (reflect a u) = energy m n χ κ β ℓ M u := by
  have hm : massSq (reflect a u) = massSq u := by
    exact Fintype.sum_equiv (Equiv.subLeft (a+a)) _ _ fun i => by simp [reflect]
  rw [energy, energy, hm, Kper_eq, Kper_eq]
  congr 2
  refine Finset.sum_congr rfl fun v _ =>
    Fintype.sum_equiv (Equiv.subLeft (a + a - offset M v.1)) _ _ fun i => ?_
  have h : diff (reflect a u) v.1 i = diff u v.1 (a + a - offset M v.1 - i) := by
    unfold diff reflect
    rw [neg_sub_neg, show a + a - offset M v.1 - i + offset M v.1 = a + a - i by abel,
      show a + a - (i + offset M v.1) = a + a - offset M v.1 - i by abel]
  rw [h]; rfl

lemma mass_second (u v : Tor M → Plane) :
    massSq (u+v) + massSq (u-v) - 2 * massSq u = 2 * massSq v := by
  unfold massSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.add_apply, Pi.sub_apply]
    linarith [parallelogram_law_with_norm ℝ (u i) (v i)]

def pen (c : ℝ) (M : ℕ) := min c 1 / (32 * (M : ℝ) ^ (2 / 3 : ℝ))

lemma pen_pos (hc : 0 < c) (M : ℕ) [NeZero M] : 0 < pen c M := by
  have : 0 < M := NeZero.pos M
  unfold pen; positivity

lemma energy_mid (hc : 0 < c)
    (h : ∀ u v : Tor M → Plane, c * gradSq v ≤
      Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u)
    (i : Tor M) (j : Fin 2) (x y : Tor M → Plane) :
    pen c M * (x i j - y i j) ^ 2 ≤ energy m n χ κ β ℓ M x + energy m n χ κ β ℓ M y -
      2 * energy m n χ κ β ℓ M ((2 : ℝ)⁻¹ • (x+y)) := by
  let u := (2 : ℝ)⁻¹ • (x+y)
  let v := (2 : ℝ)⁻¹ • (x-y)
  have ex : u + v = x := by unfold u v; module
  have ey : u - v = y := by unfold u v; module
  have ej : x i j - y i j = 2 * v i j := by
    simp only [v, Pi.smul_apply, Pi.sub_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have h₁ : (v i j) ^ 2 ≤ ‖v i‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (v i) j) 2
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (point_dual v i)) (pen_pos hc M).le
  have hM : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have he : pen c M * (32 * (M : ℝ) ^ (2 / 3 : ℝ)) = min c 1 :=
    div_mul_cancel₀ _ (by positivity)
  have h₃ : pen c M * (2 * v i j) ^ 2 ≤ min c 1 *
      (gradSq v + massSq v / (M : ℝ) ^ 2) := by
    rw [← he]
    linarith only [h₂]
  have h₄ := mul_le_mul_of_nonneg_right (min_le_left c 1) (gradSq_nonneg v)
  have h₅ := mul_le_mul_of_nonneg_right ((min_le_right c 1).trans (by norm_num : (1:ℝ) ≤ 10000))
    (div_nonneg (massSq_nonneg v) (sq_nonneg (M : ℝ)))
  have h₆ := congrArg (mass M * ·) (mass_second u v)
  have h₇ := h u v
  rw [ex, ey] at h₆ h₇
  rw [ej]
  refine h₃.trans ?_
  change _ ≤ energy _ _ _ _ _ _ _ x + energy _ _ _ _ _ _ _ y - 2 * energy _ _ _ _ _ _ _ u
  unfold energy
  unfold mass at h₆ ⊢
  simp only [div_eq_mul_inv] at h₆ h₅ ⊢
  linarith only [h₄, h₅, h₆, h₇]

end
end LJ.Exp.Vibration
