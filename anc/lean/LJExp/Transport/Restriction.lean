import LJExp.Transport.Physical
import LJExp.Vibration.Ensemble

/-! # Restriction of the nonlinear torus law at fixed temperature -/

open MeasureTheory Filter Set
noncomputable section
namespace LJ.Exp.Transport
open LJ Vibration

variable {M : ℕ} [NeZero M] {m n κ β ℓ h c r tp : ℝ} {χ : ℝ → ℝ}

lemma edge_le (v : Tor M → Plane) (i : Tor M) (b : Bool) :
    ‖v (i + axis b) - v i‖ ^ 2 ≤ gradSq v := by
  have h (a : Low.Site) : ‖diff v a i‖ ^ 2 ≤ ∑ j, ‖diff v a j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖diff v a j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  unfold gradSq
  cases b
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    simpa [diff, offset, axis] using h (0, 1)
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    simpa [diff, offset, axis] using h (1, 0)

lemma edge_bound (hc : 0 < c) (hs : ∀ u v : Tor M → Plane, c * gradSq v ≤
    Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u) :
    EdgeBound (torusK m n χ κ β ℓ h (M := M)) (c / 4) := by
  intro i b x y
  let u := (2 : ℝ)⁻¹ • (x+y)
  let v := (2 : ℝ)⁻¹ • (x-y)
  have ex : u + v = x := by unfold u v; module
  have ey : u - v = y := by unfold u v; module
  have he : (x (i + axis b) - x i) - (y (i + axis b) - y i) =
      (2 : ℝ) • (v (i + axis b) - v i) := by
    simp only [v, Pi.smul_apply, Pi.sub_apply]; module
  have h₁ := (mul_le_mul_of_nonneg_left (edge_le v i b) hc.le).trans (hs u v)
  have h₂ := congrArg (h ^ 2 * ·) (mass_second u v)
  have h₃ := mul_nonneg (sq_nonneg h) (massSq_nonneg v)
  rw [ex, ey] at h₁ h₂
  rw [he, norm_smul, Real.norm_of_nonneg (by norm_num)]
  change _ ≤ torusK _ _ _ _ _ _ _ x + torusK _ _ _ _ _ _ _ y - 2 * torusK _ _ _ _ _ _ _ u
  unfold torusK
  unfold massSq at h₂ h₃
  linarith only [h₁, h₂, h₃]

lemma mass_eq (M : ℕ) : mass M = (100 / (M : ℝ)) ^ 2 := by
  rw [mass, div_pow]; norm_num

/-- The logarithmic error per site is uniform up to periods exponential in `β`. -/
theorem restricted_free (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1 / 8)
    (hb : 0 < β) (hl : 0 < ℓ) (hr : 0 < r) (hr' : r ≤ κ)
    (h₀ : ∀ u, 0 ≤ Kper m n χ κ β ℓ M u)
    (hc : 0 < c) (hs : ∀ u v : Tor M → Plane, c * gradSq v ≤
      Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u)
    (hsize : 8 * (M : ℝ) ^ 2 * Real.exp (-(c * (r * ℓ) ^ 2 / 64) * β) ≤ 1 / 2) :
    |free m n χ κ β ℓ M - physicalFree m n β ℓ r M| ≤
      16 * Real.exp (-(c * (r * ℓ) ^ 2 / 64) * β) := by
  let a : ℝ := 100 / (M : ℝ)
  have hE : Vibration.energy m n χ κ β ℓ M = torusK m n χ κ β ℓ a (M := M) := by
    funext u
    rw [Vibration.energy, mass_eq]; rfl
  have hK : Continuous (Kper m n χ κ β ℓ M) := continuous_iff_continuousAt.mpr fun _ =>
    cont_Kper m n hχ hk hk' hb continuousAt_const continuousAt_id hl
  have hT : Continuous (torusK m n χ κ β ℓ a (M := M)) := by unfold torusK; fun_prop
  have hi := (integral_finite m n hχ hk hk' hb hl (Vibration.mass_pos M) M h₀).1
  rw [← weight_eq] at hi
  unfold Vibration.weight at hi
  rw [hE] at hi
  have eq : -(c / 4) * (r * √β * ℓ / 2 / 2) ^ 2 = -(c * (r * ℓ) ^ 2 / 64) * β := by
    linear_combination -(c * r ^ 2 * ℓ ^ 2 / 64) * Real.sq_sqrt hb.le
  have h₁ := log_restriction hT hi (show 0 < c / 4 by positivity)
    (show 0 ≤ r * √β * ℓ / 2 by positivity) (edge_bound hc hs) (by rw [eq]; exact hsize)
  dsimp only at h₁
  rw [eq] at h₁
  have hM : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  unfold free Z Vibration.weight
  rw [hE, physical_eq hχ hk hb hl m n hr', ← sub_div, abs_div,
    abs_of_nonneg h₁.1, abs_of_nonneg (sq_nonneg (M : ℝ)), div_le_iff₀ (by positivity)]
  exact h₁.2.trans_eq (by ring)

theorem uniform_restriction (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η₀ c : ℝ, 0 < κ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ 0 < c ∧
    ∀ᶠ k : ℕ in atTop, ∀ {κ β r t : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < β → 0 < r → r ≤ κ →
      t ∈ Icc (1 - η₀) tp → 8 * ((100 * (k+1) : ℕ) : ℝ) ^ 2 *
        Real.exp (-(c * r ^ 2) * β) ≤ 1 / 2 →
      |fB m n χ κ β k (ell m n t) - physicalFree m n β (ell m n t) r (100 * (k+1))| ≤
        16 * Real.exp (-(c * r ^ 2) * β) := by
  obtain ⟨k₁, e₁, c₁, _, hk₁, hk', he₁, he', hc₁, -, h₁⟩ := torus_coercive hn hm hχ htp
  obtain ⟨k₂, e₂, c, _, hk₂, -, he₂, -, hc, -, h₂⟩ := torus_strong hn hm hχ htp
  have ha := ell_pos hn hm (show 0 < tp by linarith)
  refine ⟨min k₁ k₂, min e₁ e₂, c * (ell m n tp) ^ 2 / 64, lt_min hk₁ hk₂, lt_min he₁ he₂,
    (min_le_left _ _).trans he', by positivity, ?_⟩
  filter_upwards [period_tendsto.eventually (h₁.and h₂)] with k h
  intro κ β r t hk hk₀ hb hr hr' ht hs
  obtain ⟨hk₁', hk₂'⟩ := le_min_iff.mp hk₀
  have ht₁ : t ∈ Icc (1 - e₁) tp := ⟨(sub_le_sub_left (min_le_left _ _) 1).trans ht.1, ht.2⟩
  have ht₂ : t ∈ Icc (1 - e₂) tp := ⟨(sub_le_sub_left (min_le_right _ _) 1).trans ht.1, ht.2⟩
  have hl := ell_lower hn hm (by linarith [ht₁.1]) ht.2
  have he : Real.exp (-(c * (r * ell m n t) ^ 2 / 64) * β) ≤
      Real.exp (-(c * ell m n tp ^ 2 / 64 * r ^ 2) * β) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ hb.le
    rw [neg_le_neg_iff, mul_pow]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hl 2)
      (show 0 ≤ c * r ^ 2 by positivity)]
  rw [fB_eq]
  exact (restricted_free hχ hk (hk₁'.trans hk') hb (ha.trans_le hl) hr hr'
    (fun u => (mul_nonneg hc₁.le (gradSq_nonneg u)).trans (h.1 hk hk₁' hb ht₁ u).1)
    hc (fun u v => (h.2 hk hk₂' hb ht₂ u v).1)
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans hs)).trans
      (mul_le_mul_of_nonneg_left he (by norm_num))

end LJ.Exp.Transport
