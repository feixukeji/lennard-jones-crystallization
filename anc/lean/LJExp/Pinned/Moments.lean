import LJExp.Pinned.Ray
import LJExp.Pinned.Point

/-! # Logarithmic second moments on a slice and on the full torus -/

open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration

variable {I : Type} [Fintype I] {K : (I → Plane) → ℝ} {b c : ℝ}
variable {M : ℕ} [NeZero M] {m n κ β ℓ : ℝ} {χ : ℝ → ℝ}

def density (J : (I → Plane) → ℝ) := volume.withDensity fun x => ENNReal.ofReal (Real.exp (-J x))

def part (J : (I → Plane) → ℝ) := ∫ x, Real.exp (-J x)

structure Moments (J : (I → Plane) → ℝ) (B : ℝ) : Prop where
  cont : Continuous J
  int : Integrable fun x => Real.exp (-J x)
  pos : 0 < part J
  site : ∀ i, Mean (density J) (fun x => ‖x i‖ ^ 2) (B * part J)

def momentConst (c : ℝ) := 32 * Real.exp 1 ^ 2 / c

private def eval (i : I) (j : Fin 2) : (I → Plane) →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (ContinuousLinearMap.proj i)

private lemma from_scalar (hK : Continuous K)
    (hi : Integrable fun x => Real.exp (-K x)) (hc : 0 < c)
    (hmid : ∀ (i : I) (j : Fin 2) (x y : I → Plane), c * (x i j - y i j)^2 ≤
      K x + K y - 2*K ((2:ℝ)⁻¹ • (x+y)))
    (ht : ∀ (i : I) (j : Fin 2) (t : ℝ), Integrable fun x : I → Plane => Real.exp (t * x i j - K x))
    (hbal : ∀ (i : I) (j : Fin 2) (t : ℝ),
      (∫ x, Real.exp (-K x)) ≤ 2 * ∫ x : I → Plane, Real.exp (t * x i j - K x)) :
    Moments K (momentConst c) := by
  have hp : 0 < part K := integral_pos_of_integrable_nonneg_nonzero hK.neg.rexp hi
    (fun _ => (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
  refine ⟨hK,hi,hp,fun i => ?_⟩
  have h (j : Fin 2) := scalar_moment hK (eval i j).continuous hi hc
    (hmid i j) (ht i j) (hbal i j)
  obtain ⟨i₀,h₀⟩ := h 0
  obtain ⟨i₁,h₁⟩ := h 1
  have e (x : I → Plane) : (ENNReal.ofReal (Real.exp (-K x))).toReal • ‖x i‖ ^ 2 =
      Real.exp (-K x) * (eval i 0 x) ^ 2 + Real.exp (-K x) * (eval i 1 x) ^ 2 := by
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, Low.norm_two, mul_add]; rfl
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (-K x)) :=
    hK.neg.rexp.measurable.ennreal_ofReal
  have hn : ∀ᵐ x ∂volume, ENNReal.ofReal (Real.exp (-K x)) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  constructor
  · rw [density, integrable_withDensity_iff_integrable_smul' hm hn]
    simp only [e]
    exact i₀.fun_add i₁
  · rw [density, integral_withDensity_eq_integral_toReal_smul hm hn]
    simp only [e]
    rw [integral_add i₀ i₁]
    exact (add_le_add h₀ h₁).trans_eq (by unfold momentConst part; ring)

theorem tilted_moments (hK : Continuous K) (hb : 0 < b)
    (h : ∀ x, b * (∑ i, ‖x i‖ ^ 2) ≤ K x) (hc : 0 < c)
    (hg : ∀ (i : I) (x y : I → Plane), c * ‖x i - y i‖ ^ 2 ≤
      K x + K y - 2*K ((2:ℝ)⁻¹ • (x+y))) :
    ∃ B : (I → Plane) →L[ℝ] ℝ, Moments (fun x => K x + B x) (momentConst c) ∧
      Mean (density (fun x => K x + B x)) (fun x => -B x) 0 := by
  obtain ⟨B,hB,hi,hz⟩ := ray_min hK hb h
  have e (i j) (t : ℝ) : (fun x : I → Plane => Real.exp (t * x i j - (K x + B x))) =
      tilt K (B - t • eval i j) := by
    funext x
    change Real.exp (t * eval i j x - _) = _
    rw [tilt, sub_apply, smul_apply, smul_eq_mul]
    congr 1; ring
  refine ⟨B, from_scalar (hK.add B.continuous) (tilt_int hK hb h B) hc ?_
    (fun i j t => by rw [e]; exact tilt_int hK hb h _) (fun i j t => by rw [e]; exact hB _), ?_⟩
  · intro i j x y
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (x i-y i) j) 2
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply] at h₁
    rw [map_smul, map_add, smul_eq_mul]
    linarith only [hg i x y,mul_le_mul_of_nonneg_left h₁ hc.le]
  · have hm : Measurable fun x => ENNReal.ofReal (tilt K B x) :=
      (tilt_cont hK B).measurable.ennreal_ofReal
    have hn : ∀ᵐ x ∂volume, ENNReal.ofReal (tilt K B x) < ⊤ :=
      Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    change Mean (volume.withDensity (fun x => ENNReal.ofReal (tilt K B x))) _ _
    have hp (x) : 0 ≤ tilt K B x := (Real.exp_pos _).le
    constructor
    · rw [integrable_withDensity_iff_integrable_smul' hm hn]
      simpa only [ENNReal.toReal_ofReal (hp _), smul_eq_mul, mul_neg] using
        (show Integrable (fun x => -(tilt K B x * B x)) from hi.neg)
    · rw [integral_withDensity_eq_integral_toReal_smul hm hn]
      simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul,mul_neg,integral_neg,neg_nonpos]
      exact hz

def coeff (c : ℝ) (M : ℕ) := min c 1 / (128 * H M)

lemma coeff_pos (hc : 0 < c) (M : ℕ) [NeZero M] : 0 < coeff c M := by
  have := zero_lt_one.trans_le (H_one M)
  unfold coeff; positivity

lemma torus_gap (hc : 0 < c)
    (hs : ∀ u v : Tor M → Plane, c * gradSq v ≤
      Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u)
    (i : Tor M) (x y : Tor M → Plane) :
    coeff c M * ‖x i - y i‖ ^ 2 ≤ Vibration.energy m n χ κ β ℓ M x +
      Vibration.energy m n χ κ β ℓ M y -
      2 * Vibration.energy m n χ κ β ℓ M ((2:ℝ)⁻¹ • (x+y)) := by
  let u := (2:ℝ)⁻¹ • (x+y)
  let v := (2:ℝ)⁻¹ • (x-y)
  have ex : u + v = x := by unfold u v; module
  have ey : u - v = y := by unfold u v; module
  have h₁ := hs u v
  have h₂ := congrArg (mass M * ·) (mass_second u v)
  rw [ex,ey] at h₁ h₂
  have h₃ : x i - y i = (2:ℝ) • v i := by simp only [v, Pi.smul_apply, Pi.sub_apply]; module
  have h₄ := zero_lt_one.trans_le (H_one M)
  rw [h₃, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, coeff, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have h₅ := (mul_le_mul_of_nonneg_left (massive_point v i) (lt_min hc one_pos).le)
  have h₆ := mul_le_mul_of_nonneg_right (min_le_left c 1) (gradSq_nonneg v)
  have h₇ := mul_le_mul_of_nonneg_right ((min_le_right c 1).trans
    (by norm_num : (1:ℝ) ≤ 10000)) (div_nonneg (massSq_nonneg v) (sq_nonneg (M:ℝ)))
  change _ ≤ (Vibration.energy _ _ _ _ _ _ _ x + Vibration.energy _ _ _ _ _ _ _ y -
    2 * Vibration.energy _ _ _ _ _ _ _ u) * _
  unfold Vibration.energy mass
  unfold mass at h₂
  simp only [div_eq_mul_inv] at h₂ h₅ h₇ ⊢
  linear_combination 4 * h₅ + 128 * H M * h₆ + 128 * H M * h₇ +
    128 * H M * h₁ - 64 * H M * h₂

theorem torus_moments (hc : 0 < c)
    (hs : ∀ u v : Tor M → Plane, c * gradSq v ≤
      Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u)
    (hK : Continuous (Kper m n χ κ β ℓ M)) (h₀ : ∀ x, 0 ≤ Kper m n χ κ β ℓ M x) :
    Moments (Vibration.energy m n χ κ β ℓ M) (momentConst (coeff c M)) := by
  let J := Vibration.energy m n χ κ β ℓ M
  have hj : Continuous J := by unfold J Vibration.energy massSq; fun_prop
  have hp (x) : mass M / 2 * (∑ i, ‖x i‖ ^ 2) ≤ J x := by
    unfold J Vibration.energy massSq; linarith [h₀ x]
  have hi := tilt_int hj (half_pos (mass_pos M)) hp
  have ht (i : Tor M) (j : Fin 2) (t : ℝ) :
      Integrable fun x : Tor M → Plane => Real.exp (t * x i j - J x) := by
    refine (hi ((-t) • eval i j)).congr (ae_of_all _ fun x => ?_)
    rw [tilt, smul_apply, smul_eq_mul]
    change Real.exp (-(J x + -t * x i j)) = _
    congr 1; ring
  have hi₀ : Integrable fun x => Real.exp (-J x) := by
    refine (hi 0).congr (ae_of_all _ fun x => ?_)
    simp [tilt]
  refine from_scalar hj hi₀ (coeff_pos hc M) ?_ ht ?_
  · intro i j x y
    have h := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (x i-y i) j) 2
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply] at h
    exact (mul_le_mul_of_nonneg_left h (coeff_pos hc M).le).trans (torus_gap hc hs i x y)
  · intro i j t
    let f := fun t : ℝ => fun x : Tor M → Plane => Real.exp (t * x i j - J x)
    have e : ∫ x, f (-t) x = ∫ x, f t x := by
      rw [← integral_reflect i (f t)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [f,J,energy_reflect,reflect]
    have h := integral_mono hi₀ ((ht i j (-t)).fun_add (ht i j t)) (fun x => by
      change Real.exp _ ≤ f (-t) x + f t x
      unfold f
      rcases le_total (t * x i j) 0 with h | h
      · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)))
    rw [integral_add (ht i j (-t)) (ht i j t)] at h
    change _ ≤ (∫ x, f (-t) x) + ∫ x, f t x at h
    rwa [e, ← two_mul] at h

end LJ.Exp.Pinned
